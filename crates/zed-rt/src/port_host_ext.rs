//! Extended Phase-2 host helpers (`fs`, `net`, `proc`, `log`, `stdin` bytes)
//! backing [`crate::StdPortHost`], [`crate::MemoryPortHost`], and [`crate::MockPortHost`]
//! (`R5-01a/wire-ports-cabi`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::io::Read;
use std::net::SocketAddr;

pub(crate) use crate::port_net_mock::MockNetTable;

use crate::port_cap::{PortCaps, PortError};
use crate::port_fs::{FsError, SandboxedFs};
use crate::port_log::{LogClock, LogError, LogMode, StructuredLogger};
use crate::port_net::{NetError, NetHost, TcpListenerHandle, TcpSocketHandle, UdpSocketHandle};
use crate::port_proc::{ProcError, ProcHost, ProcStatus, SpawnSpec};
use crate::port_types::IoReason;

#[derive(Debug)]
enum StdNetSlot {
    TcpListener(TcpListenerHandle),
    TcpStream(TcpSocketHandle),
    Udp(UdpSocketHandle),
}

/// Per-host table of live OS TCP/UDP socket handles owned by [`crate::StdPortHost`].
#[derive(Debug, Default)]
pub(crate) struct StdNetTable {
    next_id: u64,
    slots: BTreeMap<u64, StdNetSlot>,
}

impl StdNetTable {
    fn alloc(&mut self, slot: StdNetSlot) -> u64 {
        self.next_id = self.next_id.saturating_add(1);
        let id = self.next_id;
        self.slots.insert(id, slot);
        id
    }

    pub(crate) fn tcp_listen(&mut self, caps: &PortCaps, addr: &str) -> Result<u64, PortError> {
        let sock_addr = parse_sock_addr(addr, "net.tcp.listen")?;
        let listener = NetHost::new(caps.clone())
            .listen(sock_addr)
            .map_err(map_net_err)?;
        Ok(self.alloc(StdNetSlot::TcpListener(listener)))
    }

    pub(crate) fn tcp_connect(&mut self, caps: &PortCaps, addr: &str) -> Result<u64, PortError> {
        let sock_addr = parse_sock_addr(addr, "net.tcp.connect")?;
        let stream = NetHost::new(caps.clone())
            .connect(sock_addr, None)
            .map_err(map_net_err)?;
        Ok(self.alloc(StdNetSlot::TcpStream(stream)))
    }

    pub(crate) fn tcp_accept(&mut self, listener: u64) -> Result<u64, PortError> {
        let stream = match self.slots.get(&listener) {
            Some(StdNetSlot::TcpListener(l)) => l.accept().map_err(map_net_err)?.0,
            Some(_) => return Err(io_err("net.tcp.accept", "handle is not a TCP listener")),
            None => return Err(not_found_handle(listener)),
        };
        Ok(self.alloc(StdNetSlot::TcpStream(stream)))
    }

    pub(crate) fn tcp_send(&mut self, handle: u64, bytes: &[u8]) -> Result<usize, PortError> {
        match self.slots.get_mut(&handle) {
            Some(StdNetSlot::TcpStream(s)) => {
                s.write_all(bytes).map_err(map_net_err)?;
                Ok(bytes.len())
            }
            Some(_) => Err(io_err("net.tcp.send", "handle is not a TCP stream")),
            None => Err(not_found_handle(handle)),
        }
    }

    pub(crate) fn tcp_recv(&mut self, handle: u64, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        match self.slots.get_mut(&handle) {
            Some(StdNetSlot::TcpStream(s)) => {
                s.read_chunk_bounded(max_bytes, None).map_err(map_net_err)
            }
            Some(_) => Err(io_err("net.tcp.recv", "handle is not a TCP stream")),
            None => Err(not_found_handle(handle)),
        }
    }

    pub(crate) fn local_addr(&self, handle: u64) -> Result<String, PortError> {
        let addr = match self.slots.get(&handle) {
            Some(StdNetSlot::TcpListener(l)) => l.local_addr().map_err(map_net_err)?,
            Some(StdNetSlot::TcpStream(s)) => s.local_addr().map_err(map_net_err)?,
            Some(StdNetSlot::Udp(u)) => u.local_addr().map_err(map_net_err)?,
            None => return Err(not_found_handle(handle)),
        };
        Ok(addr.to_string())
    }

    pub(crate) fn udp_bind(&mut self, caps: &PortCaps, addr: &str) -> Result<u64, PortError> {
        let sock_addr = parse_sock_addr(addr, "net.udp.bind")?;
        let sock = NetHost::new(caps.clone())
            .bind_udp(sock_addr)
            .map_err(map_net_err)?;
        Ok(self.alloc(StdNetSlot::Udp(sock)))
    }

    pub(crate) fn udp_send_to(
        &self,
        caps: &PortCaps,
        handle: u64,
        addr: &str,
        bytes: &[u8],
    ) -> Result<usize, PortError> {
        let target = parse_sock_addr(addr, "net.udp.send_to")?;
        match self.slots.get(&handle) {
            Some(StdNetSlot::Udp(u)) => u.send_to(caps, bytes, target).map_err(map_net_err),
            Some(_) => Err(io_err("net.udp.send_to", "handle is not a UDP socket")),
            None => Err(not_found_handle(handle)),
        }
    }

    pub(crate) fn udp_recv_from(
        &self,
        handle: u64,
        max_bytes: usize,
    ) -> Result<(String, Vec<u8>), PortError> {
        match self.slots.get(&handle) {
            Some(StdNetSlot::Udp(u)) => {
                let (buf, peer) = u.recv_from_bounded(max_bytes, None).map_err(map_net_err)?;
                Ok((peer.to_string(), buf))
            }
            Some(_) => Err(io_err("net.udp.recv_from", "handle is not a UDP socket")),
            None => Err(not_found_handle(handle)),
        }
    }

    pub(crate) fn close(&mut self, handle: u64) -> Result<(), PortError> {
        self.slots
            .remove(&handle)
            .map(|_| ())
            .ok_or_else(|| not_found_handle(handle))
    }
}

pub(crate) fn std_stdin_read_bytes(
    caps: &PortCaps,
    max_bytes: usize,
) -> Result<Vec<u8>, PortError> {
    caps.check_stdin()?;
    let mut buf = vec![0u8; max_bytes];
    let n = std::io::stdin()
        .lock()
        .read(&mut buf)
        .map_err(|err| io_err("stdin.read_bytes", &err.to_string()))?;
    buf.truncate(n);
    Ok(buf)
}

pub(crate) fn mem_stdin_read_bytes(
    caps: &PortCaps,
    stdin: &[u8],
    stdin_pos: &mut usize,
    max_bytes: usize,
) -> Result<Vec<u8>, PortError> {
    caps.check_stdin()?;
    if *stdin_pos >= stdin.len() {
        return Ok(Vec::new());
    }
    let end = (*stdin_pos).saturating_add(max_bytes).min(stdin.len());
    let out = stdin[*stdin_pos..end].to_vec();
    *stdin_pos = end;
    Ok(out)
}

pub(crate) fn std_file_exists(
    caps: &PortCaps,
    canon_read_grants: &[std::path::PathBuf],
    path: &str,
) -> Result<bool, PortError> {
    let norm = caps.check_read_path(path)?;
    match std::fs::canonicalize(&norm) {
        Ok(canon) => Ok(crate::port_cap::grants_contain_canonical(
            canon_read_grants,
            &canon,
        )),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(err) => Err(io_err("fs.exists", &err.to_string())),
    }
}

pub(crate) fn std_file_list(
    caps: &PortCaps,
    canon_read_grants: &[std::path::PathBuf],
    path: &str,
) -> Result<Vec<String>, PortError> {
    let norm = caps.check_read_path(path)?;
    let canon = std::fs::canonicalize(&norm).map_err(|err| {
        if err.kind() == std::io::ErrorKind::NotFound {
            PortError::NotFound { path: norm.clone() }
        } else {
            io_err("fs.list", &err.to_string())
        }
    })?;
    if !crate::port_cap::grants_contain_canonical(canon_read_grants, &canon) {
        return Err(PortError::PermissionDenied {
            capability: "fs.read",
            target: norm,
        });
    }
    let entries = SandboxedFs::new(caps.clone())
        .list_dir(path)
        .map_err(map_fs_err)?;
    Ok(entries.into_iter().map(|e| e.name).collect())
}

pub(crate) fn mem_file_exists(
    caps: &PortCaps,
    files: &BTreeMap<String, Vec<u8>>,
    path: &str,
) -> Result<bool, PortError> {
    let norm = caps.check_read_path(path)?;
    Ok(files.contains_key(&norm))
}

pub(crate) fn mem_file_list(
    caps: &PortCaps,
    files: &BTreeMap<String, Vec<u8>>,
    path: &str,
) -> Result<Vec<String>, PortError> {
    let norm = caps.check_read_path(path)?;
    let mut names = Vec::new();
    for key in files.keys() {
        let rest = if norm == "/" {
            key.strip_prefix('/')
        } else if norm == "." {
            (!key.starts_with('/')).then_some(key.as_str())
        } else {
            key.strip_prefix(&norm).and_then(|r| r.strip_prefix('/'))
        };
        if let Some(child) = rest.and_then(|r| r.split('/').next())
            && !child.is_empty()
        {
            names.push(child.to_owned());
        }
    }
    names.sort();
    names.dedup();
    Ok(names)
}

pub(crate) fn std_log_write(
    caps: &PortCaps,
    logger: &mut Option<Box<StructuredLogger>>,
    message: &str,
) -> Result<(), PortError> {
    caps.check_log()?;
    let log = logger.get_or_insert_with(|| {
        Box::new(StructuredLogger::new(
            caps.clone(),
            LogMode::Precise,
            LogClock::injected(
                crate::port_cap::ClockReading {
                    wall_ns: 0,
                    monotonic_ns: 0,
                },
                1,
            ),
        ))
    });
    log.log(crate::port_log::LogKeypath::new(Vec::new()), message)
        .map_err(map_log_err)
}

pub(crate) fn std_proc_run(
    caps: &PortCaps,
    exe: &str,
    args: &[String],
    max_output_bytes: Option<usize>,
) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
    let mut spec = SpawnSpec::new(exe);
    spec.args = args.to_vec();
    spec.max_output_bytes = max_output_bytes;
    let out = ProcHost::new(caps.clone())
        .run(&spec, None, None)
        .map_err(map_proc_err)?;
    Ok((proc_status_code(out.status), out.stdout, out.stderr))
}

pub(crate) const fn proc_status_code(status: ProcStatus) -> i32 {
    match status {
        ProcStatus::Ok => 0,
        ProcStatus::Exit(code) => code.code() as i32,
        ProcStatus::Signal(sig) => 128 + sig,
        ProcStatus::Timeout => 124,
        ProcStatus::OutOfMemory(_) => 137,
    }
}

pub(crate) fn parse_sock_addr(raw: &str, op: &'static str) -> Result<SocketAddr, PortError> {
    raw.parse::<SocketAddr>()
        .map_err(|_| io_err(op, &format!("invalid socket address `{raw}`")))
}

pub(crate) fn map_fs_err(err: FsError) -> PortError {
    match err {
        FsError::PermissionDenied { capability, target } => {
            PortError::PermissionDenied { capability, target }
        }
        FsError::BudgetExceeded { bytes, limit } => PortError::BudgetExceeded { bytes, limit },
        FsError::Io {
            path,
            reason: IoReason::NotFound,
            ..
        } => PortError::NotFound { path },
        FsError::Io { op, text, .. } => PortError::Io { op, detail: text },
    }
}

pub(crate) fn map_net_err(err: NetError) -> PortError {
    match err {
        NetError::PermissionDenied { capability, target } => {
            PortError::PermissionDenied { capability, target }
        }
        NetError::BudgetExceeded { bytes, limit } => PortError::BudgetExceeded { bytes, limit },
        NetError::Timeout { op, addr } => PortError::Io {
            op,
            detail: format!("timeout on {addr}"),
        },
        NetError::Io { op, text, .. } => PortError::Io { op, detail: text },
        NetError::ClosedHandle { slot } => PortError::NotFound {
            path: format!("net#{slot}"),
        },
        NetError::Resource(e) => PortError::Io {
            op: "net.registry",
            detail: e.to_string(),
        },
    }
}

pub(crate) fn map_proc_err(err: ProcError) -> PortError {
    match err {
        ProcError::PermissionDenied { capability, target } => {
            PortError::PermissionDenied { capability, target }
        }
        ProcError::BudgetExceeded { bytes, limit } => PortError::BudgetExceeded { bytes, limit },
        ProcError::Io {
            target,
            reason: IoReason::NotFound,
            ..
        } => PortError::NotFound { path: target },
        ProcError::Io { op, text, .. } => PortError::Io { op, detail: text },
        ProcError::InvalidGrace => PortError::Io {
            op: "proc.run",
            detail: "invalid stop grace".to_owned(),
        },
        ProcError::ClosedHandle { slot } => PortError::NotFound {
            path: format!("proc#{slot}"),
        },
        ProcError::Resource(e) => PortError::Io {
            op: "proc.registry",
            detail: e.to_string(),
        },
    }
}

pub(crate) fn map_log_err(err: LogError) -> PortError {
    match err {
        LogError::PermissionDenied => PortError::PermissionDenied {
            capability: "log",
            target: "log".to_owned(),
        },
        LogError::BudgetExceeded { bytes, limit } => PortError::BudgetExceeded { bytes, limit },
        LogError::Io { op, text, .. } => PortError::Io { op, detail: text },
    }
}

pub(crate) fn io_err(op: &'static str, detail: &str) -> PortError {
    PortError::Io {
        op,
        detail: detail.to_owned(),
    }
}

pub(crate) fn not_found_handle(handle: u64) -> PortError {
    PortError::NotFound {
        path: format!("net#{handle}"),
    }
}
