//! Ultra-slim `stdout`/`stderr`-only OS port host for standalone AOT ELFs.
//!
//! Avoids pulling `std::io::stdin()` (`BufReader`), `std::io::stdout()` (`BufWriter`),
//! `read_line_from_bounded_dyn`, and `SystemTime` into binaries whose granted
//! [`PortCaps`] only enable `stdout` and/or `stderr` with unbounded wall time.

use crate::port_cap::{ClockReading, PortCaps, PortError};
use crate::ports::RtPortHost;

const STDOUT_FD: i32 = 1;
const STDERR_FD: i32 = 2;

/// Minimal OS port host implementing only `stdout` and `stderr` writes via direct
/// unbuffered OS writes, failing closed on all other capabilities.
#[derive(Clone, Debug)]
pub struct StdoutOnlyPortHost {
    caps: PortCaps,
}

impl StdoutOnlyPortHost {
    /// Creates a `stdout`/`stderr`-only OS port host enforcing `caps`.
    #[must_use]
    pub const fn new(caps: PortCaps) -> Self {
        Self { caps }
    }
}

#[cfg(unix)]
#[expect(
    unsafe_code,
    reason = "direct POSIX write(fd) avoids pulling std::io::stdio BufWriter/BufReader"
)]
fn write_fd_all(fd: i32, op: &'static str, mut bytes: &[u8]) -> Result<(), PortError> {
    unsafe extern "C" {
        fn write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
    }
    while !bytes.is_empty() {
        // SAFETY: `bytes.as_ptr()` is valid for `bytes.len()` readable bytes.
        let n = unsafe { write(fd, bytes.as_ptr().cast(), bytes.len()) };
        if n > 0 {
            bytes = &bytes[n as usize..];
            continue;
        }
        if n < 0 && std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted {
            continue;
        }
        return Err(PortError::Io {
            op,
            detail: String::from("write failed"),
        });
    }
    Ok(())
}

#[cfg(not(unix))]
fn write_fd_all(fd: i32, op: &'static str, bytes: &[u8]) -> Result<(), PortError> {
    use std::io::Write as _;
    let res = if fd == STDOUT_FD {
        std::io::stdout().write_all(bytes)
    } else {
        std::io::stderr().write_all(bytes)
    };
    res.map_err(|_| PortError::Io {
        op,
        detail: String::from("write failed"),
    })
}

fn denied(capability: &'static str, target: &str) -> PortError {
    PortError::PermissionDenied {
        capability,
        target: target.to_owned(),
    }
}

impl RtPortHost for StdoutOnlyPortHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        Err(denied("stdin", "stdin"))
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stdout()?;
        write_fd_all(STDOUT_FD, "stdout.write", bytes)
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stderr()?;
        write_fd_all(STDERR_FD, "stderr.write", bytes)
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        Err(denied("fs.read", path))
    }

    fn file_write(&mut self, path: &str, _bytes: &[u8]) -> Result<(), PortError> {
        Err(denied("fs.write", path))
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        Err(denied("clock", "clock"))
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stdout_only_host_enforces_caps_and_writes_empty_and_nonempty() {
        let mut denied_host = StdoutOnlyPortHost::new(PortCaps::default());
        assert!(!denied_host.caps().stdout);
        assert!(matches!(
            denied_host.stdout_write(b"x"),
            Err(PortError::PermissionDenied {
                capability: "stdout",
                ..
            })
        ));
        assert!(matches!(
            denied_host.stderr_write(b"x"),
            Err(PortError::PermissionDenied {
                capability: "stderr",
                ..
            })
        ));
        assert!(matches!(
            denied_host.stdin_read_line(),
            Err(PortError::PermissionDenied {
                capability: "stdin",
                ..
            })
        ));
        assert!(matches!(
            denied_host.file_read("a"),
            Err(PortError::PermissionDenied {
                capability: "fs.read",
                ..
            })
        ));
        assert!(matches!(
            denied_host.file_write("a", b"b"),
            Err(PortError::PermissionDenied {
                capability: "fs.write",
                ..
            })
        ));
        assert!(matches!(
            denied_host.clock_now(),
            Err(PortError::PermissionDenied {
                capability: "clock",
                ..
            })
        ));
        assert_eq!(denied_host.monotonic_ns_unchecked(), 0);

        let caps = PortCaps {
            stdout: true,
            stderr: true,
            ..PortCaps::default()
        };
        let mut host = StdoutOnlyPortHost::new(caps);
        assert!(host.caps().stdout && host.caps().stderr);
        assert!(host.stdout_write(b"").is_ok());
        assert!(host.stderr_write(b"").is_ok());
        #[cfg(unix)]
        {
            assert!(write_fd_all(-1, "bad.write", b"x").is_err());
        }
    }
}
