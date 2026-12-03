//! Capability-based R1 runtime port hosts (`RtPortHost`, `MemoryPortHost`, `StdPortHost`).
//!
//! All port operations require explicit grants in [`PortCaps`]. Ungranted calls fail
//! deterministically with [`PortError::PermissionDenied`] (`#permissionDenied`).

use std::collections::BTreeMap;
use std::io::{BufRead, Read, Write};
use std::path::PathBuf;
#[cfg(not(target_os = "linux"))]
use std::time::Instant;
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(target_os = "linux")]
use crate::port_cap::read_linux_boottime_ns;
pub use crate::port_cap::{ClockReading, DurableWrite, PortCaps, PortError, normalize_port_path};
use crate::port_cap::{
    drain_to_newline, grants_contain_canonical, map_os_io, pre_canonicalize_grants,
    resolve_write_target, strip_crlf, write_all_to_dyn, write_durable_to_dyn,
};

/// Capability-checked R1 runtime port host interface (`stdio`, `fs`, `clock`).
pub trait RtPortHost {
    /// Returns the active capability set.
    fn caps(&self) -> &PortCaps;

    /// Reads one line from `stdin` (without trailing `\n` or `\r\n`), or `None` at EOF.
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError>;

    /// Reads one line from `stdin` rejecting inputs larger than `max_bytes` before
    /// allocating an unbounded host buffer.
    fn stdin_read_line_bounded(
        &mut self,
        _max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.stdin_read_line()
    }

    /// Appends raw bytes to `stdout`.
    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError>;

    /// Appends raw bytes to `stderr`.
    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError>;

    /// Reads the entire contents of `path`.
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError>;

    /// Reads `path` rejecting files larger than `max_bytes` before allocating a host buffer.
    fn file_read_bounded(
        &mut self,
        path: &str,
        _max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        self.file_read(path)
    }

    /// Writes `bytes` to `path` (creating or replacing it).
    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError>;

    /// Reads wall-clock and monotonic timestamps.
    fn clock_now(&mut self) -> Result<ClockReading, PortError>;

    /// Returns monotonic elapsed nanoseconds for internal [`crate::MainLimits`]
    /// wall-clock enforcement without exposing user-visible clock reads.
    fn monotonic_ns_unchecked(&self) -> u64;
}

/// 100% deterministic in-memory virtual host for tests, staging, and replay verification.
///
/// Contains zero global or thread-local state.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemoryPortHost {
    caps: PortCaps,
    stdin: Vec<u8>,
    stdin_pos: usize,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    files: BTreeMap<String, Vec<u8>>,
    wall_ns: u64,
    monotonic_ns: u64,
    clock_step_ns: u64,
    clock_ticked: bool,
}

impl MemoryPortHost {
    /// Creates an empty in-memory host enforcing `caps`.
    #[must_use]
    pub fn new(caps: PortCaps) -> Self {
        Self {
            caps,
            stdin: Vec::new(),
            stdin_pos: 0,
            stdout: Vec::new(),
            stderr: Vec::new(),
            files: BTreeMap::new(),
            wall_ns: 0,
            monotonic_ns: 0,
            clock_step_ns: 0,
            clock_ticked: false,
        }
    }

    /// Pre-loads `stdin` bytes.
    #[must_use]
    pub fn with_stdin(mut self, input: impl Into<Vec<u8>>) -> Self {
        self.stdin = input.into();
        self.stdin_pos = 0;
        self
    }

    /// Pre-loads a virtual file at normalized `path`.
    pub fn with_file(mut self, path: &str, content: impl Into<Vec<u8>>) -> Result<Self, PortError> {
        self.insert_file(path, content.into())?;
        Ok(self)
    }

    fn insert_file(&mut self, path: &str, content: Vec<u8>) -> Result<(), PortError> {
        let norm = normalize_port_path(path)?;
        self.files.insert(norm, content);
        Ok(())
    }

    /// Configures initial wall-clock, monotonic time, and per-call tick step (in nanoseconds).
    #[must_use]
    pub const fn with_clock(mut self, wall_ns: u64, monotonic_ns: u64, clock_step_ns: u64) -> Self {
        self.wall_ns = wall_ns;
        self.monotonic_ns = monotonic_ns;
        self.clock_step_ns = clock_step_ns;
        self.clock_ticked = false;
        self
    }

    /// Deterministically advances both virtual wall-clock and monotonic clocks by `delta_ns`.
    pub fn advance_clock(&mut self, delta_ns: u64) {
        self.wall_ns = self.wall_ns.saturating_add(delta_ns);
        self.monotonic_ns = self.monotonic_ns.saturating_add(delta_ns);
    }

    /// Captured `stdout` bytes.
    #[must_use]
    pub fn stdout_bytes(&self) -> &[u8] {
        &self.stdout
    }

    /// Captured `stdout` interpreted as UTF-8.
    pub fn stdout_str(&self) -> Result<&str, std::str::Utf8Error> {
        std::str::from_utf8(&self.stdout)
    }

    /// Captured `stderr` bytes.
    #[must_use]
    pub fn stderr_bytes(&self) -> &[u8] {
        &self.stderr
    }

    /// Captured `stderr` interpreted as UTF-8.
    pub fn stderr_str(&self) -> Result<&str, std::str::Utf8Error> {
        std::str::from_utf8(&self.stderr)
    }

    /// Inspects a virtual file without mutating host state.
    #[must_use]
    pub fn file_bytes(&self, path: &str) -> Option<&[u8]> {
        let norm = normalize_port_path(path).ok()?;
        self.files.get(&norm).map(Vec::as_slice)
    }
}

impl RtPortHost for MemoryPortHost {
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
        if self.stdin_pos >= self.stdin.len() {
            return Ok(None);
        }
        let rest = &self.stdin[self.stdin_pos..];
        let (line_bytes, advance) = match rest.iter().position(|&b| b == b'\n') {
            Some(idx) => (&rest[..=idx], idx + 1),
            None => (rest, rest.len()),
        };
        // Consume the entire line through `\n`/EOF before budget or UTF-8 validation
        // so subsequent reads always start cleanly on the next line.
        self.stdin_pos += advance;
        if let Some(limit) = max_bytes
            && line_bytes.len() > limit
        {
            return Err(PortError::BudgetExceeded {
                bytes: line_bytes.len(),
                limit,
            });
        }
        let text = std::str::from_utf8(line_bytes).map_err(|err| PortError::Io {
            op: "stdin.read_line",
            detail: err.to_string(),
        })?;
        Ok(Some(strip_crlf(text).to_owned()))
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stdout()?;
        self.stdout.extend_from_slice(bytes);
        Ok(())
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stderr()?;
        self.stderr.extend_from_slice(bytes);
        Ok(())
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
        let Some(data) = self.files.get(&norm) else {
            return Err(PortError::NotFound { path: norm });
        };
        if let Some(limit) = max_bytes
            && data.len() > limit
        {
            return Err(PortError::BudgetExceeded {
                bytes: data.len(),
                limit,
            });
        }
        Ok(data.clone())
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        self.files.insert(norm, bytes.to_vec());
        Ok(())
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps.check_clock()?;
        if self.clock_ticked {
            self.advance_clock(self.clock_step_ns);
        } else {
            self.clock_ticked = true;
        }
        Ok(ClockReading {
            wall_ns: self.wall_ns,
            monotonic_ns: self.monotonic_ns,
        })
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.monotonic_ns
    }
}

/// Real operating-system port host enforcing [`PortCaps`] over `std::io`, `std::fs`, and clocks.
///
/// # Threat Model (`S5-15`)
/// Path grants are validated by canonicalizing target paths against pre-canonicalized
/// grant roots before opening files. This defends against lexical traversal (`..`) and
/// static symlink escapes, but assumes local directories are not raced concurrently by
/// an adversarial filesystem mutator between canonicalization and `open` (TOCTOU).
#[derive(Clone, Debug)]
pub struct StdPortHost {
    caps: PortCaps,
    canon_read_grants: Vec<PathBuf>,
    canon_write_grants: Vec<PathBuf>,
    #[cfg(target_os = "linux")]
    started_boot_ns: u64,
    #[cfg(not(target_os = "linux"))]
    started: Instant,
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
        }
    }

    /// Reads one line from any [`BufRead`] stream, stripping trailing `\n` or `\r\n`.
    pub fn read_line_from(reader: &mut impl BufRead) -> Result<Option<String>, PortError> {
        Self::read_line_from_bounded(reader, None)
    }

    /// Reads one line from any [`BufRead`] stream bounded to `max_bytes` before allocation.
    ///
    /// When a line exceeds `max_bytes`, drains the remainder through `\n` (or EOF)
    /// using zero-allocation buffer consumption so subsequent reads start cleanly on
    /// the next line, matching [`MemoryPortHost`].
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

    /// Writes `bytes` durably to `sink` (`write_all`, `flush`, and `sync_durable`),
    /// mapping any OS error into [`PortError::Io`] (`op = "fs.write"`).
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
