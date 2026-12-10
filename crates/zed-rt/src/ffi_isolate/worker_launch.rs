//! Launcher command builder, environment validation, and monotonic timeout helpers
//! for [`super::worker`] (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::io;
use std::os::fd::{AsRawFd, OwnedFd};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use crate::ffi_handle::FailureAtom;
use crate::port_cap::read_linux_monotonic_ns;

use super::config::{IsolateConfig, LauncherMode, SandboxEnforcement, SandboxReport};
use super::error::IsolateFailure;
use super::ipc::{IsolateFrame, IsolateFrameKind};
use super::sys_linux::{WaitTermination, create_sealed_memfd};

/// Builds the child launcher [`Command`] using sealed RAM `memfd_create` when
/// requested and available, cleanly falling back to `/proc/self/exe` otherwise.
pub(super) fn build_launcher_command(
    config: &IsolateConfig,
    embedded_launcher_elf: Option<&[u8]>,
    extra_child_args: &[String],
    child_env: &BTreeMap<String, String>,
) -> Result<(Command, Option<OwnedFd>, LauncherMode), IsolateFailure> {
    let memfd_opt = match (config.launcher, embedded_launcher_elf) {
        (LauncherMode::MemfdExecveat, Some(elf_bytes)) if !elf_bytes.is_empty() => {
            create_sealed_memfd(elf_bytes).ok()
        }
        _ => None,
    };
    let (exe_path, memfd_guard, used) = match memfd_opt {
        Some(mfd) => (
            PathBuf::from(format!("/proc/self/fd/{}", mfd.as_raw_fd())),
            Some(mfd),
            LauncherMode::MemfdExecveat,
        ),
        None => {
            let exe = match std::env::var_os("ZED_FFI_ISOLATE_WORKER_EXE") {
                Some(v) if !v.is_empty() => PathBuf::from(v),
                _ => try_io("isolate.current_exe", std::env::current_exe())?,
            };
            (exe, None, LauncherMode::SelfExeFallback)
        }
    };
    let mut cmd = Command::new(&exe_path);
    cmd.env_clear();
    for (k, v) in child_env {
        cmd.env(k, v);
    }
    if extra_child_args.is_empty() {
        cmd.arg(&config.worker_dispatch_arg);
    } else {
        cmd.args(extra_child_args);
    }
    cmd.stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    Ok((cmd, memfd_guard, used))
}

pub(super) fn validate_child_args(args: &[String]) -> Result<(), IsolateFailure> {
    for arg in args {
        if arg.contains('\0') {
            return Err(IsolateFailure::InvalidConfig {
                field: "extra_child_args",
                reason: "child argument contains NUL byte",
            });
        }
    }
    Ok(())
}

pub(super) fn validate_child_env(env: &BTreeMap<String, String>) -> Result<(), IsolateFailure> {
    for (k, v) in env {
        if k.is_empty() || k.contains('=') || k.contains('\0') || v.contains('\0') {
            return Err(IsolateFailure::InvalidConfig {
                field: "child_env",
                reason: "environment key/value contains NUL or invalid `=`",
            });
        }
    }
    Ok(())
}

pub(super) fn call_deadline_ns(timeout_ms: u64) -> u64 {
    read_linux_monotonic_ns()
        .unwrap_or(0)
        .saturating_add(timeout_ms.saturating_mul(1_000_000))
}

pub(super) fn map_timeout_or_lost(err: io::Error, timeout_ms: u64) -> IsolateFailure {
    if err.kind() == io::ErrorKind::TimedOut {
        IsolateFailure::Timeout {
            timeout_ms,
            atom: FailureAtom::Lost,
        }
    } else {
        IsolateFailure::Lost {
            reason: err.to_string(),
            atom: FailureAtom::Lost,
        }
    }
}

pub(super) fn try_io<T>(op: &'static str, res: io::Result<T>) -> Result<T, IsolateFailure> {
    match res {
        Ok(v) => Ok(v),
        Err(err) => Err(IsolateFailure::Io {
            op,
            detail: err.to_string(),
        }),
    }
}

pub(super) fn try_timeout<T>(res: io::Result<T>, timeout_ms: u64) -> Result<T, IsolateFailure> {
    match res {
        Ok(v) => Ok(v),
        Err(err) => Err(map_timeout_or_lost(err, timeout_ms)),
    }
}

pub(super) fn parse_handshake_reply(
    resp: &IsolateFrame,
    expected_launcher: LauncherMode,
    enforcement: SandboxEnforcement,
) -> Result<SandboxReport, IsolateFailure> {
    if resp.seq != 0 {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("expected Handshake seq 0, got {}", resp.seq),
        });
    }
    match resp.kind {
        IsolateFrameKind::Handshake => {
            let report = SandboxReport::from_wire_bytes(&resp.payload)?;
            if report.launcher_used != expected_launcher {
                return Err(IsolateFailure::ProtocolError {
                    detail: format!(
                        "handshake launcher mismatch: expected {:?}, got {:?}",
                        expected_launcher, report.launcher_used
                    ),
                });
            }
            if enforcement == SandboxEnforcement::Strict
                && !(report.dumpable_disabled
                    && report.rlimits_applied
                    && report.no_new_privs_applied
                    && report.landlock_enforced
                    && report.seccomp_enforced)
            {
                return Err(IsolateFailure::SandboxViolation {
                    mechanism: "handshake",
                    detail: "child handshake report missing mandatory Strict sandbox protections"
                        .to_owned(),
                    atom: FailureAtom::Lost,
                });
            }
            Ok(report)
        }
        IsolateFrameKind::ResponseFault => Err(IsolateFailure::SandboxViolation {
            mechanism: "handshake",
            detail: String::from_utf8_lossy(&resp.payload).into_owned(),
            atom: FailureAtom::Lost,
        }),
        other => Err(IsolateFailure::ProtocolError {
            detail: format!("expected Handshake frame, got {other:?}"),
        }),
    }
}

pub(super) fn classify_call_reply(
    expected_seq: u64,
    resp: IsolateFrame,
) -> Result<Vec<u8>, (IsolateFailure, bool)> {
    if resp.seq != expected_seq {
        return Err((
            IsolateFailure::ProtocolError {
                detail: format!(
                    "IPC sequence mismatch: expected {expected_seq}, got {}",
                    resp.seq
                ),
            },
            true,
        ));
    }
    match resp.kind {
        IsolateFrameKind::ResponseOk => Ok(resp.payload),
        IsolateFrameKind::ResponseFault => Err((
            IsolateFailure::Lost {
                reason: String::from_utf8_lossy(&resp.payload).into_owned(),
                atom: FailureAtom::Lost,
            },
            false,
        )),
        other => Err((
            IsolateFailure::ProtocolError {
                detail: format!("unexpected IPC reply frame kind {other:?}"),
            },
            true,
        )),
    }
}

pub(super) fn classify_termination(
    term: WaitTermination,
    transport_err: IsolateFailure,
) -> IsolateFailure {
    match term {
        WaitTermination::Signaled(sig) => IsolateFailure::Signal {
            sig,
            atom: FailureAtom::Signal,
        },
        WaitTermination::Exited(code) if code != 0 => IsolateFailure::Exit {
            code,
            atom: FailureAtom::Exit,
        },
        WaitTermination::Exited(_) => match transport_err {
            IsolateFailure::ResourceLimit { .. } | IsolateFailure::ProtocolError { .. } => {
                transport_err
            }
            _ => IsolateFailure::Lost {
                reason: "isolated worker exited before replying".to_owned(),
                atom: FailureAtom::Lost,
            },
        },
    }
}
