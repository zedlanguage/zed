//! Capability-checked sandboxed process spawn, bounded pipe capture, deterministic
//! stop protocol (`SIGTERM` + `SIGCONT` -> `CLOCK_MONOTONIC` grace -> `SIGKILL` + `waitpid`),
//! and [`crate::ResourceFinalizerRegistry`] integration (`R5-01a/net-proc`, `design/03-06 §§6.4–6.5`).

mod registry;
mod types;
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
mod unix_pipes;
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
mod unix_proc;

use std::io::Write;
use std::path::PathBuf;
use std::process::{ChildStderr, ChildStdin, ChildStdout, Command, Stdio};

use crate::heap::RtHeap;
use crate::iter_drop::{ResourceFinalizerRegistry, ResourceId};
use crate::port_cap::{PortCaps, PortError, grants_contain_canonical, pre_canonicalize_grants};
use crate::port_types::retry_on_eintr;

pub use crate::port_cap::ProcGrant;
pub use registry::{ProcResourceTable, RegisteredProcHandle};
use types::map_proc_res;
pub use types::{
    DEFAULT_STOP_GRACE_NS, DEFAULT_WARN_AFTER_NS, ExitCode, KillPolicy, OomCause, ProcError,
    ProcStatus, RunOutput, SpawnSpec,
};

/// Owned live child process handle isolated in its own process group (`pgid == pid`).
///
/// Dropping a live [`ChildHandle`] automatically runs the deterministic stop protocol
/// and reaps the child via `waitpid` so zombies and pipe FDs never leak.
#[derive(Debug)]
pub struct ChildHandle {
    pid: i32,
    kill_policy: KillPolicy,
    stdin: Option<ChildStdin>,
    stdout: Option<ChildStdout>,
    stderr: Option<ChildStderr>,
    reaped: bool,
    status: Option<ProcStatus>,
}

impl ChildHandle {
    /// Returns the child's OS process ID (which also equals its isolated process group ID).
    #[must_use]
    pub const fn pid(&self) -> i32 {
        self.pid
    }

    /// Returns `true` iff the child has already been reaped via `waitpid`.
    #[must_use]
    pub const fn is_reaped(&self) -> bool {
        self.reaped
    }

    /// Returns `true` iff any process in the child's isolated process group is still alive.
    #[must_use]
    pub fn pgroup_alive(&self) -> bool {
        unix_proc::pgroup_alive(self.pid)
    }

    /// Writes `bytes` to the child's `stdin` pipe and closes `stdin` so the child observes EOF.
    pub fn write_and_close_stdin(&mut self, bytes: &[u8]) -> Result<(), ProcError> {
        if let Some(mut stdin) = self.stdin.take() {
            let res = retry_on_eintr(|| stdin.write_all(bytes))
                .and_then(|()| retry_on_eintr(|| stdin.flush()));
            map_proc_res(res, "proc.stdin", "stdin")?;
        }
        Ok(())
    }

    /// Performs a non-blocking `waitpid(WNOHANG)` check.
    pub fn try_wait(&mut self) -> Result<Option<ProcStatus>, ProcError> {
        if let Some(st) = self.status {
            return Ok(Some(st));
        }
        let maybe = map_proc_res(unix_proc::try_wait_pid(self.pid), "proc.try_wait", "child")?;
        if let Some(st) = maybe {
            self.reaped = true;
            self.status = Some(st);
        }
        Ok(maybe)
    }

    /// Waits for the child to exit cleanly, reaping it without zombies.
    pub fn wait(&mut self) -> Result<ProcStatus, ProcError> {
        if let Some(st) = self.status {
            return Ok(st);
        }
        self.stdin.take();
        let st = map_proc_res(unix_proc::wait_pid_opts(self.pid, 0), "proc.wait", "child")?
            .unwrap_or(ProcStatus::Signal(9));
        self.reaped = true;
        self.status = Some(st);
        Ok(st)
    }

    /// Executes the deterministic stop protocol (`SIGTERM` + `SIGCONT` -> `CLOCK_MONOTONIC`
    /// grace -> `SIGKILL` + `waitpid`) and closes all pipes with **zero heap allocation**.
    pub fn stop(&mut self) -> ProcStatus {
        self.stdin.take();
        self.stdout.take();
        self.stderr.take();
        if let Some(st) = self.status {
            return st;
        }
        let st = unix_proc::stop_pgroup_and_reap(self.pid, self.kill_policy);
        self.reaped = true;
        self.status = Some(st);
        st
    }
}

impl Drop for ChildHandle {
    fn drop(&mut self) {
        if !self.reaped {
            let _ = self.stop();
        }
    }
}

/// Capability-checked sandboxed process host enforcing [`PortCaps::proc_spawn`].
#[derive(Clone, Debug)]
pub struct ProcHost {
    caps: PortCaps,
    canon_read_grants: Vec<PathBuf>,
}

impl ProcHost {
    /// Creates a process host enforcing `caps` and pinning canonical read grants for `cwd`.
    #[must_use]
    pub fn new(caps: PortCaps) -> Self {
        let canon_read_grants = pre_canonicalize_grants(&caps.read_paths);
        Self {
            caps,
            canon_read_grants,
        }
    }

    /// Returns the active capability descriptor.
    #[must_use]
    pub const fn caps(&self) -> &PortCaps {
        &self.caps
    }

    /// Spawns a capability-checked child process directly (without a shell) inside its
    /// own isolated Unix process group (`setpgid(0, 0)`).
    pub fn spawn(&self, spec: &SpawnSpec) -> Result<ChildHandle, ProcError> {
        if matches!(spec.kill_policy, KillPolicy::Term { grace_ns: 0, .. }) {
            return Err(ProcError::InvalidGrace);
        }
        let env_keys: Vec<&str> = spec.env.keys().map(String::as_str).collect();
        let norm_exec = match self.caps.check_proc_spawn(&spec.executable, &env_keys) {
            Ok(exec) => exec,
            Err(err) => return Err(map_spawn_cap_err(&spec.executable, err)),
        };
        let mut cmd = Command::new(&norm_exec);
        cmd.args(&spec.args)
            .env_clear()
            .envs(&spec.env)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if let Some(cwd) = &spec.cwd {
            cmd.current_dir(self.validate_cwd(cwd)?);
        }
        unix_proc::configure_isolated_pgroup(&mut cmd);
        let mut child = map_proc_res(cmd.spawn(), "proc.spawn", &norm_exec)?;
        let pid = child.id() as i32;
        Ok(ChildHandle {
            pid,
            kill_policy: spec.kill_policy,
            stdin: child.stdin.take(),
            stdout: child.stdout.take(),
            stderr: child.stderr.take(),
            reaped: false,
            status: None,
        })
    }

    fn validate_cwd(&self, cwd: &str) -> Result<PathBuf, ProcError> {
        let Ok(norm_cwd) = self.caps.check_read_path(cwd) else {
            return Err(ProcError::PermissionDenied {
                capability: "fs.read",
                target: cwd.to_owned(),
            });
        };
        let canon_cwd = map_proc_res(std::fs::canonicalize(&norm_cwd), "proc.cwd", &norm_cwd)?;
        if !grants_contain_canonical(&self.canon_read_grants, &canon_cwd) {
            return Err(ProcError::PermissionDenied {
                capability: "fs.read",
                target: norm_cwd,
            });
        }
        Ok(canon_cwd)
    }

    /// Spawns a child and immediately registers it in `table` + `registry` with DAG `deps`.
    pub fn spawn_registered(
        &self,
        spec: &SpawnSpec,
        deps: &[ResourceId],
        table: &mut ProcResourceTable,
        registry: &mut ResourceFinalizerRegistry<ProcResourceTable>,
    ) -> Result<RegisteredProcHandle, ProcError> {
        let child = self.spawn(spec)?;
        table.register_child(child, deps, registry)
    }

    /// Runs a child to completion with optional `stdin_bytes`, capturing bounded `stdout` and
    /// `stderr` concurrently without pipe deadlock and enforcing `RtHeap::remaining_budget()`.
    pub fn run(
        &self,
        spec: &SpawnSpec,
        stdin_bytes: Option<&[u8]>,
        heap: Option<&RtHeap>,
    ) -> Result<RunOutput, ProcError> {
        let budget = match (
            spec.max_output_bytes,
            heap.and_then(RtHeap::remaining_budget),
        ) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        let mut child = self.spawn(spec)?;
        let start_ns = crate::port_cap::read_linux_monotonic_ns().unwrap_or(0);
        let stdin_slice = stdin_bytes.unwrap_or(&[]);
        let stdin_pipe = if stdin_slice.is_empty() {
            child.stdin.take();
            None
        } else {
            child.stdin.take()
        };
        let stdout_pipe = child.stdout.take();
        let stderr_pipe = child.stderr.take();
        match unix_pipes::capture_pipes_bounded(unix_pipes::CapturePipes {
            stdin: stdin_pipe,
            stdin_bytes: stdin_slice,
            stdout: stdout_pipe,
            stderr: stderr_pipe,
            budget,
            start_ns,
            timeout_ns: spec.timeout_ns,
            target: &spec.executable,
        })? {
            unix_pipes::CaptureOutcome::Done { stdout, stderr } => {
                let status = if let Some(limit) = spec.timeout_ns {
                    match map_proc_res(
                        unix_proc::wait_pid_with_deadline(child.pid, start_ns, limit),
                        "proc.wait",
                        "child",
                    )? {
                        Some(st) => {
                            child.reaped = true;
                            child.status = Some(st);
                            st
                        }
                        None => {
                            let _ = child.stop();
                            ProcStatus::Timeout
                        }
                    }
                } else {
                    child.wait()?
                };
                Ok(RunOutput {
                    stdout,
                    stderr,
                    status,
                })
            }
            unix_pipes::CaptureOutcome::TimedOut { stdout, stderr } => {
                let _ = child.stop();
                Ok(RunOutput {
                    stdout,
                    stderr,
                    status: ProcStatus::Timeout,
                })
            }
            unix_pipes::CaptureOutcome::BudgetExceeded { bytes, limit } => {
                let _ = child.stop();
                Err(ProcError::BudgetExceeded { bytes, limit })
            }
        }
    }
}

fn map_spawn_cap_err(executable: &str, err: PortError) -> ProcError {
    match err {
        PortError::PermissionDenied { capability, target } => {
            ProcError::PermissionDenied { capability, target }
        }
        _ => ProcError::PermissionDenied {
            capability: "proc.spawn",
            target: executable.to_owned(),
        },
    }
}
