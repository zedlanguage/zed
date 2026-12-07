//! Process-isolated foreign library boundary (`isolate: true` / `with restrict(...)`)
//! turning foreign crashes (`SIGSEGV`, `SIGABRT`, `SIGILL`, OOM, non-zero exit,
//! broken IPC, timeouts) into typed Zed failure atoms (`#signal`, `#exit`, `#lost`)
//! without corrupting or crashing the host process (`R7-03a/proc-isolate`,
//! `design/05-06 §7.1–§7.2`, `design/05-04 §1.4(6)`).
//!
//! Architecture:
//! - [`config`]: Typed [`IsolateConfig`], [`IsolateLimits`], [`RestrictPolicy`],
//!   [`LauncherMode`], and [`IsolateFailure`] (`#![forbid(unsafe_code)]`).
//! - [`sandbox`]: Deterministic Linux **Landlock ABI 1–6** & **seccomp-bpf** policy
//!   compiler, cBPF bytecode verifier/evaluator, and framed BLAKE3 policy digests
//!   (`#![forbid(unsafe_code)]`).
//! - [`ipc`]: Bounded `O(N)` length-framed binary IPC carrying [`crate::ffi_arena::FfiArenaBuf`]
//!   shared-DAG payloads with BLAKE3 integrity and [`HandleLossTracker`] integration
//!   over [`crate::ffi_handle::FfiHandleRegistry`] (`#![forbid(unsafe_code)]`).
//! - [`worker`]: Host [`IsolatedWorker`] process controller and child RPC server loop
//!   with guaranteed zombie-free `waitpid` reaping and automatic handle loss cleanup
//!   (`#![forbid(unsafe_code)]`).
//! - `sys_linux` / `sys_sandbox`: Minimal isolated Linux syscall bridge (`prctl`,
//!   `setrlimit`, Landlock, seccomp-bpf, sealed `memfd_create`, non-blocking `poll(2)`
//!   pipes, `setpgid`/`waitpid`), governed by crate-level `unsafe_code = "deny"`.

/// Typed isolation configuration, resource limits, capability policies, and telemetry.
pub mod config;
/// Fail-closed fault and error types for process-isolated FFI boundaries.
pub mod error;
/// Bounded `O(N)` framed binary IPC over `ffi_arena`.
pub mod ipc;
mod loss;
/// Deterministic Linux Landlock ABI 1–6 and seccomp-bpf policy compiler and verifier.
pub mod sandbox;
mod sandbox_wire;
mod seccomp;
mod server;
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
mod sys_fd_hygiene;
#[cfg(all(test, target_os = "linux", target_pointer_width = "64"))]
mod sys_fd_hygiene_tests;
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
mod sys_linux;
#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
mod sys_sandbox;
#[cfg(all(test, target_os = "linux", target_pointer_width = "64"))]
mod whitebox_tests;
/// Isolated child-process host controller and worker RPC server loop.
pub mod worker;
mod worker_launch;

pub use config::{
    ISOLATE_CONFIG_HASH_DOMAIN, IsolateConfig, IsolateFailure, IsolateLimits, LauncherMode,
    MAX_ISOLATE_PAYLOAD_BYTES, MIN_ISOLATE_MEMORY_BYTES, RestrictPolicy, SandboxEnforcement,
    SandboxReport, compute_isolate_config_digest,
};
pub use ipc::{
    HandleLossTracker, IPC_FRAME_HEADER_BYTES, IPC_FRAME_MAGIC, IPC_FRAME_VERSION, IPC_HASH_DOMAIN,
    IsolateFrame, IsolateFrameKind, MAX_FRAME_HANDLES, decode_call_payload, decode_frame_slice,
    encode_call_request, encode_frame_into, read_frame, write_frame,
};
pub use sandbox::{
    AUDIT_ARCH_AARCH64, AUDIT_ARCH_X86_64, BPF_MAX_INSNS, BpfInsn, CompiledLandlockPlan,
    CompiledSandboxPolicy, CompiledSeccompFilter, LANDLOCK_HASH_DOMAIN, LANDLOCK_MAX_ABI,
    LandlockNetRule, LandlockPathRule, POLICY_HASH_DOMAIN, SECCOMP_HASH_DOMAIN, SECCOMP_RET_ALLOW,
    SECCOMP_RET_ERRNO_EACCES, SECCOMP_RET_ERRNO_EPERM, SECCOMP_RET_KILL_PROCESS, SeccompArch,
    X32_SYSCALL_BIT, compile_landlock_plan, compile_sandbox_policy, compile_seccomp_filter,
    decode_sandbox_policy_bytes, encode_sandbox_policy_bytes, verify_and_eval_seccomp_bpf,
};
pub use worker::{
    ISOLATE_IPC_RX_FD, ISOLATE_IPC_TX_FD, IsolatedWorker, WorkerDispatchResult,
    probe_kernel_landlock_abi, probe_kernel_memfd_support, run_child_worker_ipc_fds,
    serve_worker_io, trigger_child_fault_signal,
};
