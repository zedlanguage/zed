//! Capability-based R1 runtime port hosts (`RtPortHost`, `MemoryPortHost`, `StdPortHost`).
//!
//! All port operations require explicit grants in [`PortCaps`]. Ungranted calls fail
//! deterministically with [`PortError::PermissionDenied`] (`#permissionDenied`).

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

pub use crate::port_cap::{ClockReading, PortCaps, PortError, normalize_port_path};

/// Capability-checked R1 runtime port host interface (`stdio`, `fs`, `clock`).
pub trait RtPortHost {
    /// Returns the active capability set.
    fn caps(&self) -> &PortCaps;

    /// Reads one line from `stdin` (without trailing `\n` or `\r\n`), or `None` at EOF.
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError>;

    /// Appends raw bytes to `stdout`.
    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError>;

    /// Appends raw bytes to `stderr`.
    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError>;

    /// Reads the entire contents of `path`.
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError>;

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
        self.caps.check_stdin()?;
        if self.stdin_pos >= self.stdin.len() {
            return Ok(None);
        }
        let rest = &self.stdin[self.stdin_pos..];
        let (line_bytes, advance) = match rest.iter().position(|&b| b == b'\n') {
            Some(idx) => (&rest[..=idx], idx + 1),
            None => (rest, rest.len()),
        };
        let text = std::str::from_utf8(line_bytes).map_err(|err| PortError::Io {
            op: "stdin.read_line",
            detail: err.to_string(),
        })?;
        self.stdin_pos += advance;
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
        let norm = self.caps.check_read_path(path)?;
        self.files
            .get(&norm)
            .cloned()
            .ok_or(PortError::NotFound { path: norm })
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        self.files.insert(norm, bytes.to_vec());
        Ok(())
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps.check_clock()?;
        let reading = ClockReading {
            wall_ns: self.wall_ns,
            monotonic_ns: self.monotonic_ns,
        };
        self.advance_clock(self.clock_step_ns);
        Ok(reading)
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.monotonic_ns
    }
}

/// Real operating-system port host enforcing [`PortCaps`] over `std::io`, `std::fs`, and clocks.
#[derive(Clone, Debug)]
pub struct StdPortHost {
    caps: PortCaps,
    started: Instant,
}

impl StdPortHost {
    /// Creates an OS-backed host enforcing `caps`.
    #[must_use]
    pub fn new(caps: PortCaps) -> Self {
        Self {
            caps,
            started: Instant::now(),
        }
    }

    /// Reads one line from any [`BufRead`] stream, stripping trailing `\n` or `\r\n`.
    pub fn read_line_from(reader: &mut impl BufRead) -> Result<Option<String>, PortError> {
        let mut line = String::new();
        let n = reader
            .read_line(&mut line)
            .map_err(|err| map_os_io("stdin.read_line", "stdin", &err))?;
        Ok((n > 0).then(|| strip_crlf(&line).to_owned()))
    }
}

fn parent_or_dot(p: &Path) -> &Path {
    p.parent()
        .filter(|par| !par.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
}

fn canonicalize_grant(grant: &str) -> Option<PathBuf> {
    if let Ok(canon) = std::fs::canonicalize(grant) {
        return Some(canon);
    }
    let p = Path::new(grant);
    let name = p.file_name()?;
    Some(std::fs::canonicalize(parent_or_dot(p)).ok()?.join(name))
}

fn grants_contain_canonical(grants: &BTreeSet<String>, resolved: &Path) -> bool {
    grants
        .iter()
        .filter_map(|g| canonicalize_grant(g))
        .any(|canon_grant| resolved.starts_with(&canon_grant))
}

fn resolve_write_target(norm: &str, write_grants: &BTreeSet<String>) -> Result<PathBuf, PortError> {
    let denied = || PortError::PermissionDenied {
        capability: "fs.write",
        target: norm.to_owned(),
    };
    match std::fs::symlink_metadata(norm) {
        Ok(meta) => {
            let canon = std::fs::canonicalize(norm).map_err(|err| {
                if meta.file_type().is_symlink() {
                    denied()
                } else {
                    map_os_io("fs.write", norm, &err)
                }
            })?;
            if !grants_contain_canonical(write_grants, &canon) {
                return Err(denied());
            }
            Ok(canon)
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            let path = Path::new(norm);
            let name = path.file_name().ok_or_else(denied)?;
            let canon_parent = std::fs::canonicalize(parent_or_dot(path))
                .map_err(|e| map_os_io("fs.write", norm, &e))?;
            let candidate = canon_parent.join(name);
            if !grants_contain_canonical(write_grants, &candidate) {
                return Err(denied());
            }
            Ok(candidate)
        }
        Err(err) => Err(map_os_io("fs.write", norm, &err)),
    }
}

fn strip_crlf(s: &str) -> &str {
    s.strip_suffix('\n')
        .map_or(s, |t| t.strip_suffix('\r').unwrap_or(t))
}

fn map_os_io(op: &'static str, path: &str, err: &std::io::Error) -> PortError {
    match err.kind() {
        std::io::ErrorKind::NotFound => PortError::NotFound {
            path: path.to_owned(),
        },
        std::io::ErrorKind::PermissionDenied => PortError::PermissionDenied {
            capability: op,
            target: path.to_owned(),
        },
        _ => PortError::Io {
            op,
            detail: err.to_string(),
        },
    }
}

impl RtPortHost for StdPortHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.caps.check_stdin()?;
        Self::read_line_from(&mut std::io::stdin().lock())
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stdout()?;
        std::io::stdout()
            .write_all(bytes)
            .map_err(|err| map_os_io("stdout.write", "stdout", &err))
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stderr()?;
        std::io::stderr()
            .write_all(bytes)
            .map_err(|err| map_os_io("stderr.write", "stderr", &err))
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        let norm = self.caps.check_read_path(path)?;
        let canon =
            std::fs::canonicalize(&norm).map_err(|err| map_os_io("fs.read", &norm, &err))?;
        if !grants_contain_canonical(&self.caps.read_paths, &canon) {
            return Err(PortError::PermissionDenied {
                capability: "fs.read",
                target: norm,
            });
        }
        std::fs::read(&canon).map_err(|err| map_os_io("fs.read", &norm, &err))
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        let target = resolve_write_target(&norm, &self.caps.write_paths)?;
        std::fs::write(&target, bytes).map_err(|err| map_os_io("fs.write", &norm, &err))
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
        u64::try_from(self.started.elapsed().as_nanos()).unwrap_or(u64::MAX)
    }
}
