//! C-ABI (`extern "C"`) entrypoints for active `@fuel(n)` SCC scope tracking
//! on [`crate::RtContext`] (`R4-R6-U2`).

use crate::abi::ctx_mut;
use crate::stack::RtContext;

/// Enters a fueled SCC trampoline with its 16-byte stack counter `stack_slot_ptr`.
///
/// Returns the existing active counter pointer (without pushing) when the top
/// active scope on `ctx` already matches `scc_id`; otherwise pushes a fresh scope
/// and returns `stack_slot_ptr` (or returns `stack_slot_ptr` if `ctx` is null).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
/// If `zed_rt_par_bool_run` may execute while this scope remains active,
/// `stack_slot_ptr` must be `0` or a valid pointer to a live 16-byte aligned
/// `[rem: u64, tripped: u64]` stack slot on the current thread until the
/// matching [`zed_rt_fuel_exit`].
#[expect(unsafe_code, reason = "C-ABI active fuel scope enter entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_fuel_enter(
    ctx: *mut RtContext,
    scc_id: u32,
    stack_slot_ptr: usize,
) -> usize {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return stack_slot_ptr;
    };
    c.fuel.enter_live_slot(scc_id, stack_slot_ptr)
}

/// Pops the top active fueled SCC scope on `ctx` when its SCC ID equals `scc_id`
/// (no-op if `ctx` is null).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI active fuel scope exit entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_fuel_exit(ctx: *mut RtContext, scc_id: u32) {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        c.fuel.exit(scc_id);
    }
}

/// Returns the active startup-probed CPU ISA feature bitmask in `O(1)` (`R9-04b`).
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI CPU feature bitmask read"
)]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_cpu_features_mask() -> u64 {
    crate::cpu_features::active_cpu_feature_mask()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[expect(unsafe_code, reason = "exercising C-ABI fuel enter/exit entrypoints")]
    fn abi_fuel_enter_exit_handles_null_and_reentry() {
        // SAFETY: Null pointer is explicitly handled as a fallback/no-op.
        unsafe {
            assert_eq!(zed_rt_fuel_enter(std::ptr::null_mut(), 3, 0x400), 0x400);
            zed_rt_fuel_exit(std::ptr::null_mut(), 3);
        }
        let mut ctx = RtContext::default();
        let ptr: *mut RtContext = &raw mut ctx;
        // SAFETY: `ptr` points to live, exclusively owned `ctx`.
        unsafe {
            assert_eq!(zed_rt_fuel_enter(ptr, 5, 0x1000), 0x1000);
            assert_eq!(zed_rt_fuel_enter(ptr, 5, 0x2000), 0x1000);
            zed_rt_fuel_exit(ptr, 5);
        }
        assert!(ctx.fuel.is_empty());
        assert_eq!(
            zed_rt_cpu_features_mask(),
            crate::cpu_features::active_cpu_feature_mask()
        );
    }
}
