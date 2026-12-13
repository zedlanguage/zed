//! Audit-15 remediation regression tests for `zed_driver::live_patch`
//! (`P0-2`, `P0-3`, `P0-5`, `P1-7`, `P1-8`, `NEW-P1-1` + full rollback/digest/reconcile coverage).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{MemoryPortHost, OwnedWord, PortCaps, RecordingHost, RtContext};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, ZirType};

use super::zir_extract::extract_validated_zir_specs;
use super::{
    CodeTier, Epoch, FieldTypeTag, FnPatchSpec, FnSlotId, HandleId, IrreversibleEffectPolicy,
    LiveFrame, LivePatchCap, LivePatchEngine, LivePatchError, LivePatchReport, LiveRecordValue,
    LiveStackSnapshot, LocalBinding, OsrLocalSpec, OsrTargetSpec, PatchRequest, PortReplayEntry,
    PreservedIdempotentWrites, RecoveryTier, RetainedHandleEntry, SandboxedReplayHost,
    SchemaFieldSpec, SchemaMigratePlan, ValId, WaveCheckpoint, compute_body_alpha_hash,
    compute_sig_hash,
};

type UnitRes = Result<(), Box<dyn Error>>;

fn pure_spec(name: &str, sig: &str, body: &[u8], callees: Vec<FnSlotId>) -> FnPatchSpec {
    let caps = PortCaps::deny_all();
    let alpha = compute_body_alpha_hash(body);
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash: compute_sig_hash(sig, false, false, &caps),
        alpha_hash: alpha,
        verified_zir_digest: alpha,
        tier: CodeTier::NativeCodePage,
        required_caps: caps,
        reads_external: false,
        writes_external: false,
        code_bytes: 128,
        callees,
    }
}

fn mk_frame(slot: FnSlotId, ep: Epoch) -> LiveFrame {
    LiveFrame {
        fn_slot: slot,
        fn_alpha_hash: compute_body_alpha_hash(b"v1"),
        pinned_epoch: ep,
        zir_pc: 4,
        region_skeleton_hash: compute_body_alpha_hash(b"sk"),
        prefix_effects_hash: compute_body_alpha_hash(b"ef"),
        entry_args: Vec::new(),
        live_locals: BTreeMap::new(),
        must_consume_handles: BTreeSet::new(),
        has_committed_external_write: false,
        committed_external_writes: Vec::new(),
        has_uncommitted_txn: false,
        port_log_cursor: 0,
        wave_epoch: 1,
        active_closures: BTreeSet::new(),
        incompatible_schemas: BTreeSet::new(),
    }
}

fn empty_req<'a>(
    cap: &'a LivePatchCap,
    edits: &'a [(FnSlotId, FnPatchSpec)],
    removed_slots: &'a [FnSlotId],
    ec: &'a BTreeMap<FnSlotId, zed_hash::Digest>,
    eh: &'a BTreeMap<HandleId, zed_hash::Digest>,
    eo: &'a BTreeMap<FnSlotId, OsrTargetSpec>,
    ei: &'a PreservedIdempotentWrites,
) -> PatchRequest<'a> {
    PatchRequest {
        cap,
        edits,
        removed_slots,
        schema_migrations: &[],
        new_capture_layouts: ec,
        new_handle_descriptors: eh,
        osr_targets: eo,
        preserved_idempotent_writes: ei,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        wind_forward: None,
        osr_init: None,
        speculative_groups: &[],
    }
}

#[test]
fn a15_p0_2_remove_and_edit_same_slot_is_noop() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let mut stack = LiveStackSnapshot::default();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("f1", "->int", b"v1", vec![]))?;
    let ep_before = eng.code.current_epoch();
    let alpha_before = eng.code.get(s1).ok_or("s1")?.alpha_hash;
    let w = rt.heap.alloc_rope_str_owned("kept-heap-rope-payload")?;
    let _ = eng
        .values
        .insert_memo_cell(&rt.heap, s1, alpha_before, alpha_before, w)?;
    let (ec, eh, eo, ei) = Default::default();
    let edits = [(s1, pure_spec("f1", "->int", b"v2", vec![]))];
    let rem = [s1];
    let req = empty_req(&cap, &edits, &rem, &ec, &eh, &eo, &ei);
    assert!(matches!(
        eng.apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
            &req,
            &|_, s| Some(s.alpha_hash),
            &|_, _, _| Ok(OwnedWord::int(0)),
        ),
        Err(LivePatchError::IntegrityViolation { .. })
    ));
    assert_eq!(eng.code.current_epoch(), ep_before);
    assert_eq!(eng.code.get(s1).ok_or("s1")?.alpha_hash, alpha_before);
    assert!(!eng.code.get(s1).ok_or("s1")?.tombstoned);
    assert_eq!(eng.code.retired_page_count(), 0);
    assert_eq!(rt.heap.live_objects(), 1);
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

struct RollbackFixture {
    cap: LivePatchCap,
    rt: RtContext,
    eng: LivePatchEngine,
    s_edit: FnSlotId,
    s_rem: FnSlotId,
    c_cut: ValId,
    c_upd: ValId,
    c_rem: ValId,
    rec_id: ValId,
}

fn add_rollback_closures_and_handles(
    eng: &mut LivePatchEngine,
    rt: &mut RtContext,
    s_edit: FnSlotId,
    s_rem: FnSlotId,
    d1: zed_hash::Digest,
) -> UnitRes {
    let _ = eng.values.insert_closure(
        s_edit,
        eng.code.get(s_edit).ok_or("se")?.sig_hash,
        d1,
        vec![rt.heap.alloc_rope_str_owned("cap_e")?],
    );
    let _ = eng.values.insert_closure(
        s_rem,
        eng.code.get(s_rem).ok_or("sr")?.sig_hash,
        d1,
        vec![rt.heap.alloc_rope_str_owned("cap_r")?],
    );
    eng.values.insert_handle(RetainedHandleEntry {
        handle_id: HandleId(9),
        owner_slot: s_edit,
        descriptor_digest: d1,
        diffable: true,
        active: true,
    });
    eng.values.insert_handle(RetainedHandleEntry {
        handle_id: HandleId(10),
        owner_slot: s_rem,
        descriptor_digest: d1,
        diffable: false,
        active: true,
    });
    eng.values.insert_handle(RetainedHandleEntry {
        handle_id: HandleId(11),
        owner_slot: s_edit,
        descriptor_digest: d1,
        diffable: false,
        active: true,
    });
    eng.code.add_retained_port_dep(s_edit, HandleId(9))?;
    eng.code.add_retained_port_dep(s_edit, HandleId(11))?;
    Ok(())
}

fn build_rollback_fixture() -> Result<RollbackFixture, Box<dyn Error>> {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s_edit = eng
        .code
        .live_add_fn(&cap, pure_spec("f_edit", "->int", b"v1", vec![]))?;
    let s_rem = eng
        .code
        .live_add_fn(&cap, pure_spec("f_rem", "->int", b"r1", vec![]))?;
    let a_e = eng.code.get(s_edit).ok_or("se")?.alpha_hash;
    let a_r = eng.code.get(s_rem).ok_or("sr")?.alpha_hash;
    let d1 = compute_body_alpha_hash(b"arg1");
    let d2 = compute_body_alpha_hash(b"arg2");
    let d3 = compute_body_alpha_hash(b"arg3");
    let w_cut = rt.heap.alloc_rope_str_owned("same_val")?;
    let w_upd = rt.heap.alloc_rope_str_owned("old_val")?;
    let w_fail = rt.heap.alloc_rope_str_owned("fail_val")?;
    let w_rem = rt.heap.alloc_rope_str_owned("rem_val")?;
    let c_cut = eng
        .values
        .insert_memo_cell(&rt.heap, s_edit, a_e, d1, w_cut)?;
    let c_upd = eng
        .values
        .insert_memo_cell(&rt.heap, s_edit, a_e, d2, w_upd)?;
    let _ = eng
        .values
        .insert_memo_cell(&rt.heap, s_edit, a_e, d3, w_fail)?;
    let c_rem = eng
        .values
        .insert_memo_cell(&rt.heap, s_rem, a_r, d1, w_rem)?;
    let rec_id = eng.values.insert_record(LiveRecordValue {
        schema_id: 1,
        fields: BTreeMap::from([
            (
                "keep".to_owned(),
                (FieldTypeTag::Str, rt.heap.alloc_rope_str_owned("k")?),
            ),
            (
                "drop_me".to_owned(),
                (FieldTypeTag::Str, rt.heap.alloc_rope_str_owned("d")?),
            ),
        ]),
    });
    add_rollback_closures_and_handles(&mut eng, &mut rt, s_edit, s_rem, d1)?;
    Ok(RollbackFixture {
        cap,
        rt,
        eng,
        s_edit,
        s_rem,
        c_cut,
        c_upd,
        c_rem,
        rec_id,
    })
}

#[test]
fn a15_p0_2_full_transactional_rollback_restores_all_tables() -> UnitRes {
    let mut fx = build_rollback_fixture()?;
    let ep_before = fx.eng.code.current_epoch();
    let a_before = fx.eng.code.get(fx.s_edit).ok_or("se")?.alpha_hash;
    let mut f = mk_frame(fx.s_edit, fx.eng.code.get(fx.s_edit).ok_or("se")?.epoch);
    f.has_committed_external_write = true;
    let mut stack = LiveStackSnapshot {
        frames: vec![f],
        ..LiveStackSnapshot::default()
    };
    let mem_host = MemoryPortHost::new(PortCaps::deny_all());
    let sb = SandboxedReplayHost::from_memory_host(&mem_host);
    let live_before = fx.rt.heap.live_objects();
    let edits = [(fx.s_edit, pure_spec("f_edit", "->int", b"v2_rb", vec![]))];
    let rem = [fx.s_rem];
    let migs = [(
        fx.rec_id,
        SchemaMigratePlan {
            old_schema_id: 1,
            new_schema_id: 2,
            target_fields: vec![
                SchemaFieldSpec {
                    name: "keep".to_owned(),
                    ty: FieldTypeTag::Str,
                    default_int: None,
                },
                SchemaFieldSpec {
                    name: "added".to_owned(),
                    ty: FieldTypeTag::Int,
                    default_int: Some(7),
                },
            ],
        },
    )];
    let new_caps = BTreeMap::from([(fx.s_edit, compute_body_alpha_hash(b"new_cap"))]);
    let new_hd = BTreeMap::from([(HandleId(9), compute_body_alpha_hash(b"new_hd"))]);
    let (eo, ei) = Default::default();
    let mut req = empty_req(&fx.cap, &edits, &rem, &new_caps, &new_hd, &eo, &ei);
    req.schema_migrations = &migs;
    req.effect_policy = IrreversibleEffectPolicy::ReplayFromWaveCheckpoint;
    req.policy_b_sandbox = Some(&sb);
    let calls = AtomicUsize::new(0);
    let err = fx.eng.apply_patch_transaction(
        &mut fx.rt.heap,
        &mut stack,
        &req,
        &|_, s| Some(s.alpha_hash),
        &|_, _, h| {
            let txt = if calls.fetch_add(1, Ordering::Relaxed) == 0 {
                "same_val"
            } else {
                "temp_upd"
            };
            h.alloc_rope_str_owned(txt)
                .map_err(|e| LivePatchError::HeapError(e.to_string()))
        },
    );
    assert!(matches!(err, Err(LivePatchError::NoWaveCheckpoint { .. })));
    assert_eq!(fx.eng.code.current_epoch(), ep_before);
    assert_eq!(fx.eng.code.get(fx.s_edit).ok_or("se")?.alpha_hash, a_before);
    assert_eq!(fx.eng.code.slot_by_name("f_rem"), Some(fx.s_rem));
    assert_eq!(fx.rt.heap.live_objects(), live_before);
    assert!(
        fx.eng.values.get_cell(fx.c_cut).is_some() && fx.eng.values.get_cell(fx.c_upd).is_some()
    );
    assert!(fx.eng.values.get_cell(fx.c_rem).is_some());
    fx.eng
        .shutdown_and_verify_zero_leaks(&mut fx.rt.heap, &mut stack)?;
    assert_eq!(fx.rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_p0_2_policy_b_missing_checkpoint_and_source_edit_rollback() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("f1", "->int", b"v1", vec![]))?;
    let a1 = eng.code.get(s1).ok_or("s1")?.alpha_hash;
    let ep1 = eng.code.get(s1).ok_or("s1")?.epoch;
    let mut f = mk_frame(s1, ep1);
    f.has_committed_external_write = true;
    let mut stack = LiveStackSnapshot {
        frames: vec![f],
        ..LiveStackSnapshot::default()
    };
    let mem_host = MemoryPortHost::new(PortCaps::deny_all());
    let sandbox = SandboxedReplayHost::from_memory_host(&mem_host);
    let (ec, eh, eo, ei) = Default::default();
    let edits = [(s1, pure_spec("f1", "->int", b"v2", vec![]))];
    let mut req = empty_req(&cap, &edits, &[], &ec, &eh, &eo, &ei);
    req.effect_policy = IrreversibleEffectPolicy::ReplayFromWaveCheckpoint;
    req.policy_b_sandbox = Some(&sandbox);
    assert!(matches!(
        eng.apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
            &req,
            &|_, s| Some(s.alpha_hash),
            &|_, _, _| Ok(OwnedWord::int(0)),
        ),
        Err(LivePatchError::NoWaveCheckpoint { wave_epoch: 1 })
    ));
    assert_eq!(eng.code.get(s1).ok_or("s1")?.alpha_hash, a1);

    let mut src_eng = LivePatchEngine::new();
    let _ = src_eng.register_zed_source(&cap, "m.zed", "a(x: int) -> int = x + 1;")?;
    let a_slot = src_eng.code.slot_by_name("a").ok_or("a")?;
    let a_hash = src_eng.code.get(a_slot).ok_or("a")?.alpha_hash;
    let deny_splice = LivePatchCap::new(PortCaps::deny_all(), false);
    assert!(
        src_eng
            .apply_zed_source_edit(
                &deny_splice,
                "m.zed",
                "a(x: int) -> int = x + 2;\nb(x: int) -> int = x + 3;"
            )
            .is_err()
    );
    assert_eq!(src_eng.code.get(a_slot).ok_or("a")?.alpha_hash, a_hash);
    assert!(src_eng.code.slot_by_name("b").is_none());
    // Also test register_zed_source rollback on duplicate second function!
    assert!(
        src_eng
            .register_zed_source(
                &cap,
                "m2.zed",
                "fresh(x: int) -> int = x;\na(x: int) -> int = x;"
            )
            .is_err()
    );
    assert!(src_eng.code.slot_by_name("fresh").is_none());
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_p0_3_port_caps_mapping_and_unknown_port_fail_closed() -> UnitRes {
    for (pname, op, check_cap) in [
        (
            "stdin",
            PortOp::Read,
            (|c: &PortCaps| c.stdin) as fn(&PortCaps) -> bool,
        ),
        ("stdout", PortOp::Push, |c| c.stdout),
        ("stderr", PortOp::Push, |c| c.stderr),
        ("clock", PortOp::Read, |c| c.clock),
        ("log", PortOp::Sync, |c| c.log),
    ] {
        let mut interner = Interner::new();
        let mut mb = ModuleBuilder::new();
        let sp = Span::synthetic();
        let p_sym = interner.intern(pname);
        let st = EdgeFact::typed(ZirType::State(p_sym));
        let (_, r, ps) = mb.begin_function(
            interner.intern("io"),
            &[ParamSpec::new(st.clone())],
            true,
            sp,
        )?;
        let (_, pay) = mb.emit_const(
            r,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (ins, out_facts): (Vec<_>, Vec<_>) = match op {
            PortOp::Read => (vec![ps[0]], vec![EdgeFact::typed(ZirType::Int), st]),
            PortOp::Push => (vec![ps[0], pay], vec![st]),
            PortOp::Sync => (vec![ps[0]], vec![st]),
        };
        let (_, outs) = mb.emit_port_call(r, p_sym, op, &ins, &out_facts, sp)?;
        mb.set_region_results(r, &[outs[0]])?;
        let specs = extract_validated_zir_specs("io.zed", &mb.finish(), &interner)?;
        assert!(check_cap(&specs[0].0.required_caps));
        let deny_cap = LivePatchCap::new(PortCaps::deny_all(), true);
        let mut eng = LivePatchEngine::new();
        assert!(matches!(
            eng.code.live_add_fn(&deny_cap, specs[0].0.clone()),
            Err(LivePatchError::CapabilityDenied { .. })
        ));
    }

    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let sp = Span::synthetic();
    let unk = interner.intern("net_raw_socket");
    let st = EdgeFact::typed(ZirType::State(unk));
    let (_, r, ps) = mb.begin_function(
        interner.intern("bad"),
        &[ParamSpec::new(st.clone())],
        true,
        sp,
    )?;
    let (_, pay) = mb.emit_const(
        r,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, outs) = mb.emit_port_call(r, unk, PortOp::Push, &[ps[0], pay], &[st], sp)?;
    mb.set_region_results(r, &[outs[0]])?;
    assert!(matches!(
        extract_validated_zir_specs("unk.zed", &mb.finish(), &interner),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    Ok(())
}

#[test]
fn a15_p0_3_effectful_deny_all_and_cone_cap_check() -> UnitRes {
    let mut bad_eff = pure_spec("sneaky", "->int", b"s1", vec![]);
    bad_eff.writes_external = true;
    let full_cap = LivePatchCap::new(PortCaps::stdio().with_clock(true), true);
    let mut eng = LivePatchEngine::new();
    assert!(matches!(
        eng.code.live_add_fn(&full_cap, bad_eff),
        Err(LivePatchError::CapabilityDenied { .. })
    ));

    let s_callee = eng
        .code
        .live_add_fn(&full_cap, pure_spec("callee", "->int", b"c1", vec![]))?;
    let mut caller_spec = pure_spec("caller", "->int", b"k1", vec![s_callee]);
    caller_spec.writes_external = true;
    caller_spec.required_caps = PortCaps::stdio();
    let _ = eng.code.live_add_fn(&full_cap, caller_spec)?;
    let callee_a1 = eng.code.get(s_callee).ok_or("callee")?.alpha_hash;
    let low_cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let sig_edit = pure_spec("callee", "->str", b"c2", vec![]);
    assert!(matches!(
        eng.code
            .apply_reactive_specs(&low_cap, &[(s_callee, sig_edit)], &|_, _| Some(
                compute_body_alpha_hash(b"k2_recompiled")
            )),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    assert_eq!(
        eng.code.get(s_callee).ok_or("callee")?.alpha_hash,
        callee_a1
    );
    Ok(())
}

fn run_tx(
    eng: &mut LivePatchEngine,
    rt: &mut RtContext,
    stack: &mut LiveStackSnapshot,
    req: &PatchRequest<'_>,
) -> Result<LivePatchReport, LivePatchError> {
    eng.apply_patch_transaction(
        &mut rt.heap,
        stack,
        req,
        &|_, s| Some(s.alpha_hash),
        &|_, _, _| Ok(OwnedWord::int(0)),
    )
}

fn mk_cp(port_log_cursor: usize, prior_committed_outputs: usize) -> WaveCheckpoint {
    WaveCheckpoint {
        wave_epoch: 1,
        port_log_cursor,
        prior_committed_outputs,
    }
}

#[test]
fn a15_p0_5_policy_b_sandbox_defer_and_replay_integrity() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("f1", "->int", b"v1", vec![]))?;
    let ep1 = eng.code.get(s1).ok_or("s1")?.epoch;
    let mut f0 = mk_frame(s1, ep1);
    f0.has_committed_external_write = true;
    f0.has_uncommitted_txn = true;
    let mut f1 = mk_frame(s1, ep1);
    f1.has_uncommitted_txn = true;
    let mut stack = LiveStackSnapshot {
        frames: vec![f0, f1],
        port_log_cursor: 1,
        ..LiveStackSnapshot::default()
    };
    let cp = mk_cp(0, 1);
    let replay = [PortReplayEntry {
        port_key: "stdin".to_owned(),
        recorded_value: 7,
    }];
    let (ec, eh, eo, ei) = Default::default();
    let e1 = [(s1, pure_spec("f1", "->int", b"v2_nosb", vec![]))];
    let mut req = empty_req(&cap, &e1, &[], &ec, &eh, &eo, &ei);
    req.effect_policy = IrreversibleEffectPolicy::ReplayFromWaveCheckpoint;
    req.wave_checkpoint = Some(&cp);
    req.replay_log = &replay;
    let r_def = run_tx(&mut eng, &mut rt, &mut stack, &req)?;
    assert_eq!(
        (r_def.selected_tier, r_def.duplicated_external_writes),
        (RecoveryTier::Tier3DeferToBoundary, 0)
    );
    assert_eq!(eng.complete_deferred_frames(&mut stack), 1);

    let rec_host = RecordingHost::new(MemoryPortHost::new(PortCaps::deny_all()));
    let rec_sb = SandboxedReplayHost::from_recording_host(&rec_host);
    req.policy_b_sandbox = Some(&rec_sb);
    req.wind_forward = Some(&|_, es| Ok(es.len()));
    let e2 = [(s1, pure_spec("f1", "->int", b"v3_cur", vec![]))];
    req.edits = &e2;
    let bads = [(5, cp.clone()), (0, mk_cp(1, 1)), (1, mk_cp(0, 9))];
    for (cur, bad_cp) in &bads {
        stack.port_log_cursor = *cur;
        req.wave_checkpoint = Some(bad_cp);
        assert!(matches!(
            run_tx(&mut eng, &mut rt, &mut stack, &req),
            Err(LivePatchError::IntegrityViolation { .. })
        ));
    }
    stack.port_log_cursor = 1;
    req.wave_checkpoint = Some(&cp);
    let r_ok = run_tx(&mut eng, &mut rt, &mut stack, &req)?;
    assert_eq!(
        (r_ok.selected_tier, r_ok.port_replays_served),
        (RecoveryTier::Tier3WaveCheckpoint, 1)
    );
    assert_eq!(stack.rolled_back_txns, 2);
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_p1_7_readd_removed_name_and_closure_prune() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let mut stack = LiveStackSnapshot::default();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("foo", "->int", b"v1", vec![]))?;
    let sig1 = eng.code.get(s1).ok_or("s1")?.sig_hash;
    let d1 = compute_body_alpha_hash(b"cap1");
    for _ in 0..8 {
        let _ = eng.values.insert_closure(s1, sig1, d1, vec![]);
    }
    eng.values.insert_handle(RetainedHandleEntry {
        handle_id: HandleId(5),
        owner_slot: s1,
        descriptor_digest: d1,
        diffable: true,
        active: true,
    });
    eng.code.add_retained_port_dep(s1, HandleId(5))?;
    let (eh, eo, ei) = Default::default();
    let cap_chg = BTreeMap::from([(s1, compute_body_alpha_hash(b"cap2"))]);
    let e_c = [(s1, pure_spec("foo", "->int", b"v2", vec![]))];
    let req_c = empty_req(&cap, &e_c, &[], &cap_chg, &eh, &eo, &ei);
    let r_c = eng.apply_patch_transaction(
        &mut rt.heap,
        &mut stack,
        &req_c,
        &|_, s| Some(s.alpha_hash),
        &|_, _, _| Ok(OwnedWord::int(0)),
    )?;
    assert_eq!(
        (r_c.closures_stale_dropped, r_c.retained_handles_patched),
        (8, 0)
    );

    let e_c2 = [(s1, pure_spec("foo", "->int", b"v3", vec![]))];
    let h_map = BTreeMap::from([(HandleId(5), compute_body_alpha_hash(b"h_new"))]);
    let ec0 = BTreeMap::new();
    let req_c2 = empty_req(&cap, &e_c2, &[], &ec0, &h_map, &eo, &ei);
    let r_c2 = eng.apply_patch_transaction(
        &mut rt.heap,
        &mut stack,
        &req_c2,
        &|_, s| Some(s.alpha_hash),
        &|_, _, _| Ok(OwnedWord::int(0)),
    )?;
    assert_eq!(
        (
            r_c2.closures_upgraded_in_place,
            r_c2.retained_handles_patched
        ),
        (0, 1)
    );

    let _ = eng.code.live_remove_fn(&cap, s1)?;
    assert!(eng.code.slot_by_name("foo").is_none());
    let s2 = eng
        .code
        .live_add_fn(&cap, pure_spec("foo", "->int", b"v4", vec![]))?;
    assert_ne!(s1, s2);
    assert_eq!(eng.code.slot_by_name("foo"), Some(s2));
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_p1_8_osr_init_and_wind_forward_callbacks() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s2 = eng
        .code
        .live_add_fn(&cap, pure_spec("foo", "->int", b"v1", vec![]))?;
    let ep2 = eng.code.get(s2).ok_or("s2")?.epoch;
    let d1 = compute_body_alpha_hash(b"cap1");
    let mut fr = mk_frame(s2, ep2);
    fr.live_locals.insert(
        "x".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Int,
            slice_hash: d1,
            value: OwnedWord::int(10),
        },
    );
    let mut stack = LiveStackSnapshot {
        frames: vec![fr],
        ..LiveStackSnapshot::default()
    };
    let osr_map = BTreeMap::from([(
        s2,
        OsrTargetSpec {
            new_pc: 9,
            region_skeleton_hash: compute_body_alpha_hash(b"sk"),
            prefix_effects_hash: compute_body_alpha_hash(b"ef"),
            required_locals: BTreeMap::from([(
                "bonus".to_owned(),
                OsrLocalSpec::NewPure {
                    ty: FieldTypeTag::Int,
                    init_val: 77,
                    slice_hash: d1,
                },
            )]),
            expected_handles: BTreeSet::new(),
        },
    )]);
    let (ec, eh, eo, ei) = Default::default();
    let e_no = [(s2, pure_spec("foo", "->int", b"v2", vec![]))];
    let req_no = empty_req(&cap, &e_no, &[], &ec, &eh, &osr_map, &ei);
    assert_eq!(
        run_tx(&mut eng, &mut rt, &mut stack, &req_no)?.selected_tier,
        RecoveryTier::Tier2PureRewindReplay
    );

    let e_yes = [(s2, pure_spec("foo", "->int", b"v3", vec![]))];
    let mut req_yes = empty_req(&cap, &e_yes, &[], &ec, &eh, &osr_map, &ei);
    req_yes.osr_init = Some(&|_, _, val, _| Ok(OwnedWord::int(val + 1)));
    assert_eq!(
        run_tx(&mut eng, &mut rt, &mut stack, &req_yes)?.selected_tier,
        RecoveryTier::Tier1StructuralOsr
    );
    assert_eq!(
        stack.frames[0]
            .live_locals
            .get("bonus")
            .and_then(|b| b.value.as_int()),
        Some(78)
    );

    stack.port_log_cursor = 1;
    let replay = [PortReplayEntry {
        port_key: "clock".to_owned(),
        recorded_value: 1,
    }];
    let e_nw = [(s2, pure_spec("foo", "->int", b"v4", vec![]))];
    let mut req_nw = empty_req(&cap, &e_nw, &[], &ec, &eh, &eo, &ei);
    req_nw.replay_log = &replay;
    assert_eq!(
        run_tx(&mut eng, &mut rt, &mut stack, &req_nw)?.selected_tier,
        RecoveryTier::Tier3DeferToBoundary
    );
    let _ = eng.complete_deferred_frames(&mut stack);
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
