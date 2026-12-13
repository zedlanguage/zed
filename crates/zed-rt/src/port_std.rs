//! Operating-system capability-enforcing [`StdPortHost`] implementing
//! [`crate::RtPortHost`] across `stdio`, `fs`, `clock`, `log`, `net`, and `proc`.

#![forbid(unsafe_code)]

use std::io::{BufRead, Read, Write};
use std::path::PathBuf;
#[cfg(not(target_os = "linux"))]
use std::time::Instant;
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(target_os = "linux")]
use crate::port_cap::read_linux_boottime_ns;
use crate::port_cap::{
    ClockReading, DurableWrite, PortCaps, PortError, drain_to_newline, grants_contain_canonical,
    map_os_io, pre_canonicalize_grants, resolve_write_target, strip_crlf, write_all_to_dyn,
    write_durable_to_dyn,
};
use crate::port_host_ext::{
    StdNetTable, std_file_exists, std_file_list, std_log_write, std_proc_run, std_stdin_read_bytes,
};
use crate::port_log::StructuredLogger;
use crate::ports::RtPortHost;

/// Real operating-system port host enforcing [`PortCaps`] over `std::io`, `std::fs`,
/// clocks, structured `log`, sandboxed TCP/UDP `net`, and direct `proc` spawning.
///
/// # Threat Model (`S5-15`)
/// Path grants are validated by canonicalizing target paths against pre-canonicalized
/// grant roots before opening files. This defends against lexical traversal (`..`) and
/// static symlink escapes, but assumes local directories are not raced concurrently by
/// an adversarial filesystem mutator between canonicalization and `open` (TOCTOU).
#[derive(Debug)]
pub struct StdPortHost {
    caps: PortCaps,
    canon_read_grants: Vec<PathBuf>,
    canon_write_grants: Vec<PathBuf>,
    #[cfg(target_os = "linux")]
    started_boot_ns: u64,
    #[cfg(not(target_os = "linux"))]
    started: Instant,
    net: Option<Box<StdNetTable>>,
    logger: Option<Box<StructuredLogger>>,
}

impl Clone for StdPortHost {
    fn clone(&self) -> Self {
        Self {
            caps: self.caps.clone(),
            canon_read_grants: self.canon_read_grants.clone(),
            canon_write_grants: self.canon_write_grants.clone(),
            #[cfg(target_os = "linux")]
            started_boot_ns: self.started_boot_ns,
            #[cfg(not(target_os = "linux"))]
            started: self.started,
            net: None,
            logger: None,
        }
    }
}

impl StdPortHost {
    /// Creates an OS-backed host enforcing `caps` (pre-canonicalizing granted path roots).
    #[must_use]
    pub fn new(caps: PortCaps) -> Self {
        let canon_read_grants = pre_canonicalize_grants(&caps.read_paths);
        let canon_write_grants = pre_canonicalize_grants(&caps.write_paths);
        Self {
            caps,
            canon_read_grants,
            canon_write_grants,
            #[cfg(target_os = "linux")]
            started_boot_ns: read_linux_boottime_ns().unwrap_or(0),
            #[cfg(not(target_os = "linux"))]
            started: Instant::now(),
            net: None,
            logger: None,
        }
    }

    fn net_mut(&mut self) -> &mut StdNetTable {
        self.net.get_or_insert_with(Box::default)
    }

    /// Reads one line from any [`BufRead`] stream, stripping trailing `\n` or `\r\n`.
    pub fn read_line_from(reader: &mut impl BufRead) -> Result<Option<String>, PortError> {
        Self::read_line_from_bounded(reader, None)
    }

    /// Reads one line from any [`BufRead`] stream bounded to `max_bytes` before allocation.
    pub fn read_line_from_bounded(
        reader: &mut impl BufRead,
        max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        read_line_from_bounded_dyn(reader, max_bytes)
    }

    /// Writes `bytes` to any [`Write`] sink, mapping OS errors into [`PortError`].
    pub fn write_all_to(
        writer: &mut impl Write,
        op: &'static str,
        target: &str,
        bytes: &[u8],
    ) -> Result<(), PortError> {
        write_all_to_dyn(writer, op, target, bytes)
    }

    /// Writes `bytes` durably to `sink` (`write_all`, `flush`, and `sync_durable`).
    pub fn write_durable_to(
        sink: &mut impl DurableWrite,
        target: &str,
        bytes: &[u8],
    ) -> Result<(), PortError> {
        write_durable_to_dyn(sink, target, bytes)
    }

    /// Reads all bytes from any [`Read`] source, rejecting streams exceeding `max_bytes`.
    pub fn read_bounded_from(
        reader: &mut impl Read,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        read_bounded_from_dyn(reader, path, max_bytes)
    }
}

impl RtPortHost for StdPortHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.stdin_read_line_bounded(None)
    }

    fn stdin_read_line_bounded(
        &mut self,
        max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.caps.check_stdin()?;
        read_line_from_bounded_dyn(&mut std::io::stdin().lock(), max_bytes)
    }

    fn stdin_read_bytes_bounded(&mut self, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        std_stdin_read_bytes(&self.caps, max_bytes)
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stdout()?;
        write_all_to_dyn(&mut std::io::stdout(), "stdout.write", "stdout", bytes)
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stderr()?;
        write_all_to_dyn(&mut std::io::stderr(), "stderr.write", "stderr", bytes)
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        self.file_read_bounded(path, None)
    }

    fn file_read_bounded(
        &mut self,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        let norm = self.caps.check_read_path(path)?;
        let canon =
            std::fs::canonicalize(&norm).map_err(|err| map_os_io("fs.read", &norm, &err))?;
        if !grants_contain_canonical(&self.canon_read_grants, &canon) {
            return Err(PortError::PermissionDenied {
                capability: "fs.read",
                target: norm,
            });
        }
        let mut file =
            std::fs::File::open(&canon).map_err(|err| map_os_io("fs.read", &norm, &err))?;
        if let Some(limit) = max_bytes
            && let Ok(meta) = file.metadata()
            && meta.len() > limit as u64
        {
            return Err(PortError::BudgetExceeded {
                bytes: usize::try_from(meta.len()).unwrap_or(usize::MAX),
                limit,
            });
        }
        Self::read_bounded_from(&mut file, &norm, max_bytes)
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        let target = resolve_write_target(&norm, &self.canon_write_grants)?;
        let mut file =
            std::fs::File::create(&target).map_err(|err| map_os_io("fs.write", &norm, &err))?;
        write_durable_to_dyn(&mut file, &norm, bytes)
    }

    fn file_exists(&mut self, path: &str) -> Result<bool, PortError> {
        std_file_exists(&self.caps, &self.canon_read_grants, path)
    }

    fn file_list(&mut self, path: &str) -> Result<Vec<String>, PortError> {
        std_file_list(&self.caps, &self.canon_read_grants, path)
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps.check_clock()?;
        let wall = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
        Ok(ClockReading {
            wall_ns: wall,
            monotonic_ns: self.monotonic_ns_unchecked(),
        })
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        #[cfg(target_os = "linux")]
        {
            read_linux_boottime_ns()
                .unwrap_or(self.started_boot_ns)
                .saturating_sub(self.started_boot_ns)
        }
        #[cfg(not(target_os = "linux"))]
        {
            u64::try_from(self.started.elapsed().as_nanos()).unwrap_or(u64::MAX)
        }
    }

    fn log_write(&mut self, message: &str) -> Result<(), PortError> {
        std_log_write(&self.caps, &mut self.logger, message)
    }

    fn net_tcp_listen(&mut self, addr: &str) -> Result<u64, PortError> {
        let caps = self.caps.clone();
        self.net_mut().tcp_listen(&caps, addr)
    }

    fn net_tcp_connect(&mut self, addr: &str) -> Result<u64, PortError> {
        let caps = self.caps.clone();
        self.net_mut().tcp_connect(&caps, addr)
    }

    fn net_tcp_accept(&mut self, listener: u64) -> Result<u64, PortError> {
        self.net_mut().tcp_accept(listener)
    }

    fn net_tcp_send(&mut self, handle: u64, bytes: &[u8]) -> Result<usize, PortError> {
        self.net_mut().tcp_send(handle, bytes)
    }

    fn net_tcp_recv(&mut self, handle: u64, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        self.net_mut().tcp_recv(handle, max_bytes)
    }

    fn net_local_addr(&mut self, handle: u64) -> Result<String, PortError> {
        self.net_mut().local_addr(handle)
    }

    fn net_udp_bind(&mut self, addr: &str) -> Result<u64, PortError> {
        let caps = self.caps.clone();
        self.net_mut().udp_bind(&caps, addr)
    }

    fn net_udp_send_to(
        &mut self,
        handle: u64,
        addr: &str,
        bytes: &[u8],
    ) -> Result<usize, PortError> {
        let caps = self.caps.clone();
        self.net_mut().udp_send_to(&caps, handle, addr, bytes)
    }

    fn net_udp_recv_from(
        &mut self,
        handle: u64,
        max_bytes: usize,
    ) -> Result<(String, Vec<u8>), PortError> {
        self.net_mut().udp_recv_from(handle, max_bytes)
    }

    fn net_close(&mut self, handle: u64) -> Result<(), PortError> {
        self.net_mut().close(handle)
    }

    fn proc_run(
        &mut self,
        exe: &str,
        args: &[String],
        max_output_bytes: Option<usize>,
    ) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
        std_proc_run(&self.caps, exe, args, max_output_bytes)
    }
}

fn read_line_from_bounded_dyn(
    reader: &mut dyn BufRead,
    max_bytes: Option<usize>,
) -> Result<Option<String>, PortError> {
    let mut raw = Vec::new();
    let read_res = match max_bytes {
        Some(limit) => reader
            .take(limit.saturating_add(1) as u64)
            .read_until(b'\n', &mut raw),
        None => reader.read_until(b'\n', &mut raw),
    };
    let n = read_res.map_err(|err| map_os_io("stdin.read_line", "stdin", &err))?;
    if let Some(limit) = max_bytes
        && n > limit
    {
        if !raw.ends_with(b"\n") {
            drain_to_newline(reader).map_err(|err| map_os_io("stdin.read_line", "stdin", &err))?;
        }
        return Err(PortError::BudgetExceeded { bytes: n, limit });
    }
    if n == 0 {
        return Ok(None);
    }
    let text = String::from_utf8(raw).map_err(|err| PortError::Io {
        op: "stdin.read_line",
        detail: err.to_string(),
    })?;
    Ok(Some(strip_crlf(&text).to_owned()))
}

fn read_bounded_from_dyn(
    reader: &mut dyn Read,
    path: &str,
    max_bytes: Option<usize>,
) -> Result<Vec<u8>, PortError> {
    let mut buf = Vec::new();
    let read_res = match max_bytes {
        Some(limit) => reader
            .take((limit as u64).saturating_add(1))
            .read_to_end(&mut buf),
        None => reader.read_to_end(&mut buf),
    };
    read_res.map_err(|err| map_os_io("fs.read", path, &err))?;
    if let Some(limit) = max_bytes
        && buf.len() > limit
    {
        return Err(PortError::BudgetExceeded {
            bytes: buf.len(),
            limit,
        });
    }
    Ok(buf)
}

/// Minimal stdio + clock-only OS port host for scalar-grant standalone AOT ELFs.
///
/// Leaves `fs`, `log`, `proc`, and `net` at [`RtPortHost`]'s default fail-closed
/// `#permissionDenied` implementations so LLD `--gc-sections` drops `port_fs`,
/// `port_log`, `port_proc`, and `port_net` from binaries that hold no extended grants.
#[derive(Debug)]
pub struct ScalarStdPortHost {
    caps: PortCaps,
    #[cfg(target_os = "linux")]
    started_boot_ns: u64,
    #[cfg(not(target_os = "linux"))]
    started: Instant,
}

impl ScalarStdPortHost {
    /// Creates a minimal scalar-grant OS port host.
    #[must_use]
    pub fn new(caps: PortCaps) -> Self {
        Self {
            caps,
            #[cfg(target_os = "linux")]
            started_boot_ns: read_linux_boottime_ns().unwrap_or(0),
            #[cfg(not(target_os = "linux"))]
            started: Instant::now(),
        }
    }
}

impl RtPortHost for ScalarStdPortHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.stdin_read_line_bounded(None)
    }
    fn stdin_read_line_bounded(
        &mut self,
        max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.caps.check_stdin()?;
        let stdin = std::io::stdin();
        let mut locked = stdin.lock();
        read_line_from_bounded_dyn(&mut locked, max_bytes)
    }
    fn stdin_read_bytes_bounded(&mut self, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        std_stdin_read_bytes(&self.caps, max_bytes)
    }
    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stdout()?;
        let stdout = std::io::stdout();
        let mut locked = stdout.lock();
        write_all_to_dyn(&mut locked, "stdout.write", "stdout", bytes)
    }
    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stderr()?;
        let stderr = std::io::stderr();
        let mut locked = stderr.lock();
        write_all_to_dyn(&mut locked, "stderr.write", "stderr", bytes)
    }
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        let norm = self.caps.check_read_path(path)?;
        Err(PortError::PermissionDenied {
            capability: "fs.read",
            target: norm,
        })
    }
    fn file_write(&mut self, path: &str, _bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        Err(PortError::PermissionDenied {
            capability: "fs.write",
            target: norm,
        })
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps.check_clock()?;
        let wall_ns = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
        Ok(ClockReading {
            wall_ns,
            monotonic_ns: self.monotonic_ns_unchecked(),
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        #[cfg(target_os = "linux")]
        {
            read_linux_boottime_ns()
                .unwrap_or(self.started_boot_ns)
                .saturating_sub(self.started_boot_ns)
        }
        #[cfg(not(target_os = "linux"))]
        {
            u64::try_from(self.started.elapsed().as_nanos()).unwrap_or(u64::MAX)
        }
    }
}
