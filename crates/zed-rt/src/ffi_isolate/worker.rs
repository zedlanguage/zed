//! Host-side [`IsolatedWorker`] process controller and child-side iterative framed
//! RPC worker loop (`design/05-06 §7.1–§7.2`, `design/05-04 §1.4(6)`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::os::fd::{AsRawFd, OwnedFd};

use crate::ffi_arena::{
    FfiArenaBuf, FfiArenaError, FfiArenaLimits, decode_dag_arena, encode_dag_arena,
};
use crate::ffi_handle::{FailureAtom, FfiHandleRegistry, HandleId};
use crate::heap::RtHeap;
use crate::owned::OwnedWord;

use super::config::{IsolateConfig, LauncherMode, SandboxReport};
use super::error::IsolateFailure;
use super::ipc::{
    HandleLossTracker, IPC_FRAME_HEADER_BYTES, IsolateFrame, IsolateFrameKind, decode_frame_header,
    decode_verified_body, encode_frame_into,
};
use super::sandbox::{CompiledSandboxPolicy, compile_sandbox_policy, encode_sandbox_policy_bytes};
pub use super::server::{WorkerDispatchResult, run_child_worker_ipc_fds, serve_worker_io};
use super::sys_linux::{
    self, WaitTermination, configure_child_pre_exec, create_worker_ipc_pipes, pgroup_alive,
    read_exact_timeout, reap_or_kill_pgroup, write_all_timeout,
};
use super::sys_sandbox;
use super::worker_launch::{
    build_launcher_command, call_deadline_ns, classify_call_reply, classify_termination,
    parse_handshake_reply, try_io, try_timeout, validate_child_args, validate_child_env,
};

/// Child-side dedicated IPC read descriptor (`dup2` target in `pre_exec`).
pub const ISOLATE_IPC_RX_FD: i32 = sys_linux::ISOLATE_IPC_RX_FD;
/// Child-side dedicated IPC write descriptor (`dup2` target in `pre_exec`).
pub const ISOLATE_IPC_TX_FD: i32 = sys_linux::ISOLATE_IPC_TX_FD;

const REAP_GRACE_MS: u64 = 250;

/// Probes the running Linux kernel's Landlock ABI version (`0` if unsupported, `1..=6` otherwise).
#[must_use]
pub fn probe_kernel_landlock_abi() -> u32 {
    sys_sandbox::probe_landlock_abi()
}

/// Probes whether Linux `memfd_create` + `F_ADD_SEALS` is available on the running kernel.
#[must_use]
pub fn probe_kernel_memfd_support() -> bool {
    sys_linux::probe_memfd_support()
}

pub use super::sys_linux::trigger_fault_signal as trigger_child_fault_signal;

/// Owned host-side handle to a running process-isolated foreign worker.
///
/// Dropping a live [`IsolatedWorker`] closes IPC pipes, terminates its isolated
/// process group (`-pid`), and reaps it synchronously via `waitpid` so zombie
/// children and file descriptors never leak.
#[derive(Debug)]
pub struct IsolatedWorker {
    pid: i32,
    config: IsolateConfig,
    compiled_policy: CompiledSandboxPolicy,
    sandbox_report: SandboxReport,
    req_tx: Option<OwnedFd>,
    resp_rx: Option<OwnedFd>,
    next_seq: u64,
    alive: bool,
    reaped: bool,
    owned_handles: HandleLossTracker,
    frame_buf: Vec<u8>,
}

impl IsolatedWorker {
    /// Spawns a new isolated child worker process, performs the `Init` / `Handshake`
    /// sandbox setup exchange within `config.limits.call_timeout_ms`, and verifies
    /// the child's [`SandboxReport`].
    ///
    /// When `config.launcher == LauncherMode::MemfdExecveat` and `embedded_launcher_elf`
    /// is `Some(bytes)`, the sealed RAM `memfd_create` launcher is used (automatically
    /// falling back to `/proc/self/exe` if `memfd_create` is blocked).
    pub fn spawn(
        config: IsolateConfig,
        embedded_launcher_elf: Option<&[u8]>,
        extra_child_args: &[String],
        child_env: &BTreeMap<String, String>,
    ) -> Result<Self, IsolateFailure> {
        config.validate()?;
        validate_child_args(extra_child_args)?;
        validate_child_env(child_env)?;
        let abi = probe_kernel_landlock_abi();
        let compiled_policy = compile_sandbox_policy(&config, abi)?;

        let (req_r, req_w, resp_r, resp_w) = try_io("ipc.pipes", create_worker_ipc_pipes())?;

        let (mut cmd, _memfd_guard, launcher_used) =
            build_launcher_command(&config, embedded_launcher_elf, extra_child_args, child_env)?;
        configure_child_pre_exec(&mut cmd, req_r.as_raw_fd(), resp_w.as_raw_fd());
        let child = try_io("isolate.spawn", cmd.spawn())?;
        let pid = child.id() as i32;
        // Drop child-side pipe ends in parent immediately so EOF reflects child death accurately.
        drop(req_r);
        drop(resp_w);

        let mut worker = Self {
            pid,
            config,
            compiled_policy,
            sandbox_report: SandboxReport {
                dumpable_disabled: false,
                rlimits_applied: false,
                no_new_privs_applied: false,
                landlock_abi_detected: abi,
                landlock_enforced: false,
                seccomp_enforced: false,
                launcher_used,
            },
            req_tx: Some(req_w),
            resp_rx: Some(resp_r),
            next_seq: 1,
            alive: true,
            reaped: false,
            owned_handles: HandleLossTracker::new(),
            frame_buf: Vec::new(),
        };
        if let Err(err) = worker.perform_init_handshake(launcher_used) {
            let _ = worker.kill_and_reap();
            return Err(err);
        }
        Ok(worker)
    }

    /// Returns the isolated child OS process ID (equal to its process group ID).
    #[must_use]
    pub const fn pid(&self) -> i32 {
        self.pid
    }

    /// Returns `true` iff the isolated child worker is still alive and accepting calls.
    #[must_use]
    pub const fn is_alive(&self) -> bool {
        self.alive
    }

    /// Returns `true` iff the child process has been reaped via `waitpid`.
    #[must_use]
    pub const fn is_reaped(&self) -> bool {
        self.reaped
    }

    /// Returns `true` iff any process in the child's isolated process group still exists.
    #[must_use]
    pub fn pgroup_alive(&self) -> bool {
        pgroup_alive(self.pid)
    }

    /// Returns the validated [`IsolateConfig`] governing this worker.
    #[must_use]
    pub const fn config(&self) -> &IsolateConfig {
        &self.config
    }

    /// Returns the compiled Landlock + seccomp sandbox policy sent to the child.
    #[must_use]
    pub const fn compiled_policy(&self) -> &CompiledSandboxPolicy {
        &self.compiled_policy
    }

    /// Returns live kernel sandbox enforcement telemetry confirmed by the child handshake.
    #[must_use]
    pub const fn sandbox_report(&self) -> SandboxReport {
        self.sandbox_report
    }

    /// Registers `id` as owned by this worker so crash recovery marks it `#lost`.
    pub fn track_handle(&mut self, id: HandleId) {
        self.owned_handles.track(id);
    }

    /// Removes `id` from worker tracking after normal consumption.
    pub fn untrack_handle(&mut self, id: HandleId) -> bool {
        self.owned_handles.untrack(id)
    }

    /// Returns the number of handles currently tracked for this worker.
    #[must_use]
    pub fn tracked_handle_count(&self) -> usize {
        self.owned_handles.len()
    }

    /// Marks every handle tracked for this worker as `#lost` in `reg` and releases
    /// their pinned `RtHeap` `OwnedWord`s (`live_objects() == 0`).
    pub fn mark_tracked_handles_lost(
        &mut self,
        reg: &mut FfiHandleRegistry,
        heap: Option<&mut RtHeap>,
    ) -> Result<usize, IsolateFailure> {
        self.owned_handles.mark_all_lost(reg, heap)
    }

    /// Invokes a remote foreign operation carrying raw bounded payload bytes (`FfiArenaBuf`),
    /// surfacing child faults cleanly as `#signal`, `#exit`, or `#lost` and marking tracked
    /// handles `#lost` on worker death.
    pub fn call_raw(
        &mut self,
        opcode: u32,
        handles: &[HandleId],
        payload: &[u8],
        reg: Option<&mut FfiHandleRegistry>,
        heap: Option<&mut RtHeap>,
    ) -> Result<Vec<u8>, IsolateFailure> {
        if !self.alive {
            if let Some(r) = reg {
                self.owned_handles.mark_all_lost(r, heap)?;
            }
            return Err(IsolateFailure::Lost {
                reason: "isolated worker already terminated".to_owned(),
                atom: FailureAtom::Lost,
            });
        }
        let seq = self.next_seq;
        let req = IsolateFrame::new(
            IsolateFrameKind::Request,
            seq,
            opcode,
            handles.to_vec(),
            payload.to_vec(),
        );
        // Validate and encode outbound frame locally BEFORE touching the IPC pipe so pre-send
        // `ResourceLimit` errors fail cleanly without killing a healthy worker or its handles.
        encode_frame_into(
            &req,
            self.config.limits.max_payload_bytes,
            &mut self.frame_buf,
        )?;
        self.next_seq = self.next_seq.saturating_add(1);
        let deadline_ns = call_deadline_ns(self.config.limits.call_timeout_ms);
        let exchange_res = self.send_encoded_and_recv(deadline_ns);
        match exchange_res {
            Ok(resp) => self.handle_call_response(seq, resp, reg, heap),
            Err(err) => {
                let classified = self.reap_and_classify_failure(err, reg, heap);
                Err(classified)
            }
        }
    }

    /// End-to-end `O(N)` DAG-preserving isolated call: encodes `arg_word` via `encode_dag_arena`,
    /// exchanges bounded IPC frames with the isolated child, and decodes the response arena onto `heap`.
    pub fn call_word(
        &mut self,
        opcode: u32,
        handles: &[HandleId],
        heap: &mut RtHeap,
        arg_word: &OwnedWord,
        arena_limits: &FfiArenaLimits,
        reg: Option<&mut FfiHandleRegistry>,
    ) -> Result<OwnedWord, IsolateFailure> {
        let arg_ref = arg_word.as_ref(heap).map_err(FfiArenaError::Runtime)?;
        let arg_buf: FfiArenaBuf = encode_dag_arena(heap, arg_ref, arena_limits)?;
        let resp_bytes = self.call_raw(opcode, handles, arg_buf.as_bytes(), reg, Some(heap))?;
        Ok(decode_dag_arena(heap, &resp_bytes, arena_limits)?)
    }

    /// Sends an orderly `Shutdown` frame, closes IPC pipes, and reaps the child with zero zombies.
    pub fn shutdown(&mut self) -> Result<(), IsolateFailure> {
        if self.reaped {
            return Ok(());
        }
        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        let frame = IsolateFrame::new(IsolateFrameKind::Shutdown, seq, 0, Vec::new(), Vec::new());
        let deadline_ns = call_deadline_ns(self.config.limits.call_timeout_ms.min(1_000));
        let _ = encode_frame_into(
            &frame,
            self.config.limits.max_payload_bytes,
            &mut self.frame_buf,
        );
        let _ = self.write_encoded_frame_timeout(deadline_ns);
        self.alive = false;
        self.req_tx.take();
        self.resp_rx.take();
        let _ = reap_or_kill_pgroup(self.pid, REAP_GRACE_MS);
        self.reaped = true;
        Ok(())
    }

    fn perform_init_handshake(
        &mut self,
        launcher_used: LauncherMode,
    ) -> Result<(), IsolateFailure> {
        let policy_bytes = encode_sandbox_policy_bytes(&self.compiled_policy);
        let init_frame = IsolateFrame::new(
            IsolateFrameKind::Init,
            0,
            u32::from(launcher_used.tag()),
            Vec::new(),
            policy_bytes,
        );
        encode_frame_into(
            &init_frame,
            self.config.limits.max_payload_bytes,
            &mut self.frame_buf,
        )?;
        let deadline_ns = call_deadline_ns(self.config.limits.call_timeout_ms);
        let resp = match self.send_encoded_and_recv(deadline_ns) {
            Ok(f) => f,
            Err(err) => return Err(self.reap_and_classify_failure(err, None, None)),
        };
        self.sandbox_report =
            parse_handshake_reply(&resp, launcher_used, self.config.restrict.enforcement)?;
        Ok(())
    }

    fn handle_call_response(
        &mut self,
        expected_seq: u64,
        resp: IsolateFrame,
        reg: Option<&mut FfiHandleRegistry>,
        heap: Option<&mut RtHeap>,
    ) -> Result<Vec<u8>, IsolateFailure> {
        match classify_call_reply(expected_seq, resp) {
            Ok(payload) => Ok(payload),
            Err((err, fatal)) => {
                if fatal {
                    let (_, loss_res) = self.kill_reap_and_mark_lost(reg, heap);
                    loss_res?;
                }
                Err(err)
            }
        }
    }

    fn send_encoded_and_recv(&self, deadline_ns: u64) -> Result<IsolateFrame, IsolateFailure> {
        self.write_encoded_frame_timeout(deadline_ns)?;
        self.recv_frame_timeout(deadline_ns)
    }

    fn write_encoded_frame_timeout(&self, deadline_ns: u64) -> Result<(), IsolateFailure> {
        let tx = require_open_pipe(self.req_tx.as_ref(), "IPC request pipe closed")?;
        try_timeout(
            write_all_timeout(tx.as_raw_fd(), &self.frame_buf, deadline_ns),
            self.config.limits.call_timeout_ms,
        )
    }

    fn recv_frame_timeout(&self, deadline_ns: u64) -> Result<IsolateFrame, IsolateFailure> {
        let rx = require_open_pipe(self.resp_rx.as_ref(), "IPC response pipe closed")?;
        let timeout_ms = self.config.limits.call_timeout_ms;
        let mut hdr_arr = [0u8; IPC_FRAME_HEADER_BYTES];
        read_ipc_exact(
            rx,
            &mut hdr_arr,
            deadline_ns,
            timeout_ms,
            "EOF reading IPC response header",
        )?;
        let hdr = decode_frame_header(&hdr_arr, self.config.limits.max_payload_bytes)?;
        let mut body = vec![0u8; hdr.body_len()];
        if !body.is_empty() {
            read_ipc_exact(
                rx,
                &mut body,
                deadline_ns,
                timeout_ms,
                "EOF reading IPC response body",
            )?;
        }
        decode_verified_body(&hdr_arr[0..32], hdr, &body)
    }

    fn kill_and_reap(&mut self) -> WaitTermination {
        self.alive = false;
        self.req_tx.take();
        self.resp_rx.take();
        let term = reap_or_kill_pgroup(self.pid, REAP_GRACE_MS);
        self.reaped = true;
        term
    }

    fn kill_reap_and_mark_lost(
        &mut self,
        reg: Option<&mut FfiHandleRegistry>,
        heap: Option<&mut RtHeap>,
    ) -> (WaitTermination, Result<usize, IsolateFailure>) {
        let term = self.kill_and_reap();
        let loss_res = match reg {
            Some(r) => self.owned_handles.mark_all_lost(r, heap),
            None => Ok(0),
        };
        (term, loss_res)
    }

    fn reap_and_classify_failure(
        &mut self,
        transport_err: IsolateFailure,
        reg: Option<&mut FfiHandleRegistry>,
        heap: Option<&mut RtHeap>,
    ) -> IsolateFailure {
        let (term, loss_res) = self.kill_reap_and_mark_lost(reg, heap);
        if let Err(loss_err) = loss_res {
            return loss_err;
        }
        if matches!(transport_err, IsolateFailure::Timeout { .. }) {
            return transport_err;
        }
        classify_termination(term, transport_err)
    }
}

impl Drop for IsolatedWorker {
    fn drop(&mut self) {
        if !self.reaped {
            let _ = self.kill_and_reap();
        }
    }
}

fn read_ipc_exact(
    rx: &OwnedFd,
    buf: &mut [u8],
    deadline_ns: u64,
    timeout_ms: u64,
    eof_msg: &str,
) -> Result<(), IsolateFailure> {
    let got = try_timeout(
        read_exact_timeout(rx.as_raw_fd(), buf, deadline_ns),
        timeout_ms,
    )?;
    if !got {
        return Err(IsolateFailure::Lost {
            reason: eof_msg.to_owned(),
            atom: FailureAtom::Lost,
        });
    }
    Ok(())
}

pub(super) fn require_open_pipe<'a>(
    pipe: Option<&'a OwnedFd>,
    reason: &str,
) -> Result<&'a OwnedFd, IsolateFailure> {
    pipe.ok_or_else(|| IsolateFailure::Lost {
        reason: reason.to_owned(),
        atom: FailureAtom::Lost,
    })
}

#[cfg(test)]
mod fatal_reply_tests {
    use super::*;

    #[test]
    fn handle_call_response_fatal_mismatch_kills_and_returns_protocol_err() {
        let cfg = IsolateConfig::new("libtest.so");
        let policy = compile_sandbox_policy(&cfg, 0).unwrap();
        let mut w = IsolatedWorker {
            pid: 0,
            config: cfg,
            compiled_policy: policy,
            sandbox_report: SandboxReport {
                dumpable_disabled: false,
                rlimits_applied: false,
                no_new_privs_applied: false,
                landlock_abi_detected: 0,
                landlock_enforced: false,
                seccomp_enforced: false,
                launcher_used: LauncherMode::MemfdExecveat,
            },
            req_tx: None,
            resp_rx: None,
            next_seq: 1,
            alive: false,
            reaped: true,
            owned_handles: HandleLossTracker::new(),
            frame_buf: Vec::new(),
        };
        let bad = IsolateFrame {
            kind: IsolateFrameKind::ResponseOk,
            seq: 99,
            opcode: 0,
            handles: Vec::new(),
            payload: Vec::new(),
        };
        let err = w.handle_call_response(1, bad, None, None).unwrap_err();
        assert!(matches!(err, IsolateFailure::ProtocolError { .. }));
    }
}
