//! Regression and branch-coverage tests for `LiveCodeTable::revoke_grant`:
//! immediate invalidation of resident native W^X slots, auto-promoted slots,
//! handles, and pinned retired pages, plus clean re-authorization & rollback.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};

use super::cap::{ExecutionTier, LivePatchCap, LiveTableConfig};
use super::table::LiveCodeTable;
use super::types::LiveEvalError;
use super::{compile_source_to_zir_named, run_native_handle};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn revoke_grant_immediately_blocks_native_slots_handles_and_retires_wx_pages() -> TestRes {
    let cap = LivePatchCap::new(77, "plugin-native");
    let art = compile_source_to_zir_named(
        cap.eval_cap(),
        "inc(x: int) -> int = x + 1;\nmain() -> int = inc(1);\n",
        "inc",
    )?;
    let mut table = LiveCodeTable::new(LiveTableConfig::default());
    let handle = table.add_native_with_handle(&cap, art)?;
    let slot = handle.slot;
    let page_id = handle.page_id;

    assert_eq!(
        table.live_invoke(slot, &[Value::Int(Int::from(41))])?,
        Value::Int(Int::from(42))
    );
    assert_eq!(
        run_native_handle(&table, &handle, &[Value::Int(Int::from(9))])?,
        Value::Int(Int::from(10))
    );
    let mut rt = RtContext::default();
    let arg_w = OwnedWord::int(19);
    assert_eq!(table.live_invoke_i64_zero_alloc(slot, &mut rt, &arg_w)?, 20);
    assert_eq!(
        table.invoke_handle_i64_zero_alloc(&handle, &mut rt, &arg_w)?,
        20
    );
    assert!(table.slot_artifact(slot).is_some());
    assert!(table.live_handle_for_slot(slot).is_some());

    // Revoke the capability grant: every native & handle entry point must immediately fail closed!
    table.revoke_grant(77);
    assert!(matches!(
        table.live_invoke(slot, &[Value::Int(Int::from(1))]),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        table.invoke_native_ref(slot, &[Value::Int(Int::from(1))]),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        table.invoke_native_owned_ref(slot, &mut rt, &[&arg_w]),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        table.live_invoke_i64_zero_alloc(slot, &mut rt, &arg_w),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        table.invoke_handle(&handle, &[Value::Int(Int::from(1))]),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        table.invoke_handle_i64_zero_alloc(&handle, &mut rt, &arg_w),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(table.slot_artifact(slot).is_none());
    assert!(table.live_handle_for_slot(slot).is_none());
    assert_eq!(table.retired_code_pages(), 1);
    assert_eq!(table.drain_epochs(), 1);
    assert!(!table.is_page_resident(page_id));
    let _ = rt.heap.release(arg_w);
    Ok(())
}

#[test]
fn revoke_grant_blocks_auto_promoted_slots_pinned_retired_pages_and_supports_reauth() -> TestRes {
    let mut table = LiveCodeTable::new(LiveTableConfig {
        jit_threshold_override: Some(2),
        ..LiveTableConfig::default()
    });

    let cap1 = LivePatchCap::new(101, "tier-auto");
    let art1 = compile_source_to_zir_named(
        cap1.eval_cap(),
        "f(x: int) -> int = x * 3;\nmain() -> int = f(2);\n",
        "f",
    )?;
    let slot = table.live_add_fn(&cap1, art1, ExecutionTier::InterpretedZir)?;
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::InterpretedZir
    );

    // Two calls promote `slot` from `InterpretedZir` to `NativeCodePage`.
    assert_eq!(
        table.live_invoke(slot, &[Value::Int(Int::from(4))])?,
        Value::Int(Int::from(12))
    );
    assert_eq!(
        table.live_invoke(slot, &[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(15))
    );
    assert_eq!(
        table.slot_snapshot(slot)?.tier,
        ExecutionTier::NativeCodePage
    );
    let old_pid = table
        .slot_page_id(slot)
        .ok_or("expected promoted page id")?;

    // Pin epoch and replace with `cap2`, keeping `old_pid` (`cap1`) pinned in `retired_pages`.
    let pin = table.pin_epoch();
    let cap2 = LivePatchCap::new(202, "tier-next");
    let art2 = compile_source_to_zir_named(
        cap2.eval_cap(),
        "f(x: int) -> int = x * 4;\nmain() -> int = f(2);\n",
        "f",
    )?;
    let _ = table.live_replace_fn(&cap2, slot, art2, Some(ExecutionTier::NativeCodePage))?;
    assert_eq!(
        table.invoke_pinned_page(old_pid, &[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(15))
    );

    // Revoking `cap1` (`101`) blocks `invoke_pinned_page(old_pid)` without affecting `cap2` (`slot`)!
    table.revoke_grant(101);
    assert!(matches!(
        table.invoke_pinned_page(old_pid, &[Value::Int(Int::from(5))]),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(table.is_page_resident(old_pid));
    assert_eq!(
        table.live_invoke(slot, &[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(20))
    );

    // Revoking `cap2`'s underlying eval grant also invalidates `slot`, and `cap3` can re-authorize it.
    table.revoke_grant(cap2.eval_cap.grant_id);
    assert!(matches!(
        table.live_invoke(slot, &[Value::Int(Int::from(5))]),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let prev_table_ep = table.stats().current_epoch;
    let prev_slot_ep = table.slot_snapshot(slot)?.epoch;
    let cap3 = LivePatchCap::new(303, "tier-reauth");
    let art3 = compile_source_to_zir_named(
        cap3.eval_cap(),
        "f(x: int) -> int = x + 100;\nmain() -> int = f(2);\n",
        "f",
    )?;
    let _ = table.live_replace_fn(&cap3, slot, art3, Some(ExecutionTier::NativeCodePage))?;
    assert_eq!(
        table.live_invoke(slot, &[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(105))
    );

    // Rolling back `cap3`'s replacement restores the revoked `cap2` state fail-closed.
    table.rollback_last_replace(slot, prev_table_ep, prev_slot_ep);
    assert!(matches!(
        table.live_invoke(slot, &[Value::Int(Int::from(5))]),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(table.unpin_epoch(pin));
    let _ = table.drain_epochs();
    Ok(())
}
