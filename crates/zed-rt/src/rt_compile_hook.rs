//! Safe host hook interface for in-language `.zed` `compile(...)` runtime
//! specialization (`R7-01/rt-compile`, `design/05-02 §3.6(3)`).
//!
//! Keeps `zed-rt` completely free of compiler, kernel, and Cranelift
//! dependencies while allowing Layer-4 `zed_driver::RtJitEngine` to attach a
//! capability-gated JIT specialization backend explicitly to [`crate::RtContext`].

#![forbid(unsafe_code)]

use crate::heap::RtHeap;
use crate::owned::{OwnedWord, WordRef};
use crate::stack::RtContext;

/// Outcome returned by [`RtCompileHost::compile_target`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtCompileHookResult {
    /// Host compiled (or served from its `RtCompileCache`) a native specialized
    /// handle addressable by `handle_id` expecting `remaining_arity` dynamic arguments.
    CompiledHandle {
        /// Opaque host-owned compiled handle identifier.
        handle_id: u64,
        /// Number of surviving dynamic arguments accepted by the handle.
        remaining_arity: u16,
    },
    /// Non-security `StageLimits` budget fallback: execute via partial-application trampoline.
    Fallback,
    /// Fail-closed security, capability, taint, or limit refusal returning a runtime atom ID.
    Refused(u32),
}

/// Host-supplied runtime specialization and invocation backend attached explicitly
/// to [`RtContext`] with zero hidden global state.
pub trait RtCompileHost {
    /// Specializes `target_func_id` (non-negative `FuncId` or `-1` for dynamic
    /// closures) against `static_args` under `work_limit` and `mem_limit`.
    fn compile_target(
        &mut self,
        heap: &RtHeap,
        target_func_id: i64,
        work_limit: u64,
        mem_limit: usize,
        static_args: &[WordRef<'_>],
    ) -> RtCompileHookResult;

    /// Invokes a previously compiled handle `handle_id` with dynamic arguments
    /// borrowed in `args`, returning one freshly owned result word or a failure atom ID.
    fn invoke_handle(
        &mut self,
        ctx: &mut RtContext,
        handle_id: u64,
        args: &[OwnedWord],
    ) -> Result<OwnedWord, u32>;

    /// Converts this boxed host into `Box<dyn Any>` so callers can reclaim state cleanly.
    fn into_any(self: Box<Self>) -> Box<dyn std::any::Any>;
}
