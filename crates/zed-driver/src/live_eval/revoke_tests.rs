//! Regression and branch-coverage tests for `LiveCodeTable::revoke_grant`:
//! immediate invalidation of resident native W^X slots, auto-promoted slots,
//! handles, and pinned retired pages, plus clean re-authorization & rollback.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};

use super::cap::{
    EpochPin, EvalCap, ExecutionTier, FnSlotId, LivePatchCap, LiveTableConfig, WxPageId,
};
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

#[test]
fn revoke_grant_covers_split_eval_grants_removed_rollbacks_and_edge_paths() -> TestRes {
    let mut table = LiveCodeTable::new(LiveTableConfig::default());
    assert!(matches!(
        table.slot_snapshot(FnSlotId(999)),
        Err(LiveEvalError::SlotNotFound { .. })
    ));
    assert!(
        table
            .invoke_pinned_page(WxPageId(999), &[Value::Int(Int::from(1))])
            .is_err()
    );
    assert!(!table.unpin_epoch(EpochPin(999)));
    table.rollback_last_replace(FnSlotId(0), 0, 0);

    // 1. Multiple native slots + removed slot + interpreted slot sharing grant `77`.
    let cap77 = LivePatchCap::new(77, "multi-77");
    let src = "f(x: int) -> int = x + 2;\nmain() -> int = f(1);\n";
    let s_rem = table.live_add_fn(
        &cap77,
        compile_source_to_zir_named(cap77.eval_cap(), src, "f")?,
        ExecutionTier::InterpretedZir,
    )?;
    table.live_remove_fn(&cap77, s_rem)?;
    let _h1 = table.add_native_with_handle(
        &cap77,
        compile_source_to_zir_named(cap77.eval_cap(), src, "f")?,
    )?;
    let _h2 = table.add_native_with_handle(
        &cap77,
        compile_source_to_zir_named(cap77.eval_cap(), src, "f")?,
    )?;
    let s_int = table.live_add_fn(
        &cap77,
        compile_source_to_zir_named(cap77.eval_cap(), src, "f")?,
        ExecutionTier::InterpretedZir,
    )?;
    table.revoke_grant(77);
    assert!(!table.try_promote_slot(s_int.0 as usize));

    // 2. Split `(patch_grant_id, eval_grant_id)` on both live and pinned retired pages.
    let cap_split = LivePatchCap::new(500, "p500").with_eval_cap(EvalCap::pure(501, "e501"));
    let h_sp = table.add_native_with_handle(
        &cap_split,
        compile_source_to_zir_named(cap_split.eval_cap(), src, "f")?,
    )?;
    let pin1 = table.pin_epoch();
    let pin2 = table.pin_epoch();
    let cap_other = LivePatchCap::new(700, "p700");
    let _ = table.live_replace_fn(
        &cap_other,
        h_sp.slot,
        compile_source_to_zir_named(cap_other.eval_cap(), src, "f")?,
        Some(ExecutionTier::NativeCodePage),
    )?;
    let mut rt = RtContext::default();
    let arg_w = OwnedWord::int(8);
    let out_w = table.invoke_pinned_page_owned(h_sp.page_id, &mut rt, &[&arg_w])?;
    assert_eq!(out_w.as_int(), Some(10));
    let _ = rt.heap.release(out_w);
    table.revoke_grant(501);
    assert!(matches!(
        table.invoke_pinned_page_owned(h_sp.page_id, &mut rt, &[&arg_w]),
        Err(LiveEvalError::CapDenied { .. })
    ));
    table.revoke_grant(500);
    let _ = rt.heap.release(arg_w);
    assert!(table.unpin_epoch(pin1));
    assert!(table.unpin_epoch(pin2));

    let cap_sp2 = LivePatchCap::new(502, "p502").with_eval_cap(EvalCap::pure(503, "e503"));
    let s_sp2 = table.live_add_fn(
        &cap_sp2,
        compile_source_to_zir_named(cap_sp2.eval_cap(), src, "f")?,
        ExecutionTier::InterpretedZir,
    )?;
    table.revoke_grant(503);
    table.revoke_grant(502);
    assert!(
        table
            .live_invoke(s_sp2, &[Value::Int(Int::from(1))])
            .is_err()
    );

    // 3. Remove -> revoke -> rollback_last_remove for native page + patch/eval grant promotion guards.
    let cap_rn = LivePatchCap::new(810, "rn");
    let h_rn = table.add_native_with_handle(
        &cap_rn,
        compile_source_to_zir_named(cap_rn.eval_cap(), src, "f")?,
    )?;
    let ep_t = table.stats().current_epoch;
    let ep_s = table.slot_snapshot(h_rn.slot)?.epoch;
    table.live_remove_fn(&cap_rn, h_rn.slot)?;
    table.revoke_grant(810);
    table.rollback_last_remove(h_rn.slot, ep_t, ep_s, true);
    assert!(matches!(
        table.invoke_pinned_page(h_rn.page_id, &[Value::Int(Int::from(1))]),
        Err(LiveEvalError::CapDenied { .. })
    ));

    for (pg, eg, rev) in [(820, 821, 820), (822, 823, 823)] {
        let c = LivePatchCap::new(pg, "p").with_eval_cap(EvalCap::pure(eg, "e"));
        let s = table.live_add_fn(
            &c,
            compile_source_to_zir_named(c.eval_cap(), src, "f")?,
            ExecutionTier::InterpretedZir,
        )?;
        let (et, es) = (table.stats().current_epoch, table.slot_snapshot(s)?.epoch);
        table.live_remove_fn(&c, s)?;
        table.revoke_grant(rev);
        table.rollback_last_remove(s, et, es, false);
        assert!(!table.try_promote_slot(s.0 as usize));
    }

    // 4. Unpinned retired page rejection + rollback_last_add cleanup.
    let cap_up = LivePatchCap::new(900, "up");
    let h_up = table.add_native_with_handle(
        &cap_up,
        compile_source_to_zir_named(cap_up.eval_cap(), src, "f")?,
    )?;
    let _ = table.live_replace_fn(
        &cap_up,
        h_up.slot,
        compile_source_to_zir_named(cap_up.eval_cap(), src, "f")?,
        Some(ExecutionTier::NativeCodePage),
    )?;
    assert!(
        table
            .invoke_pinned_page(h_up.page_id, &[Value::Int(Int::from(1))])
            .is_err()
    );
    let h_add = table.add_native_with_handle(
        &cap_up,
        compile_source_to_zir_named(cap_up.eval_cap(), src, "f")?,
    )?;
    table.rollback_last_add(h_add.slot);
    assert!(!table.is_page_resident(h_add.page_id));
    let _ = table.drain_epochs();
    Ok(())
}
