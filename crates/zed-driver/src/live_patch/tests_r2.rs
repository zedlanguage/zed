//! Round-2 regression suite covering all P0 soundness, QSBR lifecycle, Chapter 5.9
//! multi-frame idempotency, replay-log, schema migration, and capability-digest invariants.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::port_proc::ProcGrant;
use zed_rt::{OwnedWord, PortCaps, RtContext};
use zed_zir::{FuncId, IdSpan, Node, NodeKind, PortOp, Region, RegionId, RegionKind, ZirModule};

use super::zir_extract::{extract_validated_zir_specs, scan_func_effects_and_callees};
use super::{
    ChangeCheckpoint, CodeTier, Epoch, ExternalWriteRecord, FieldTypeTag, FnPatchSpec, FnSlotId,
    HandleId, IrreversibleEffectPolicy, LiveFrame, LivePatchCap, LivePatchEngine, LivePatchError,
    LivePatchReport, LiveRecordValue, LiveStackSnapshot, MigrateOutcome, OsrLocalSpec,
    OsrTargetSpec, PatchRequest, PortReplayEntry, RecoveryContext, RecoveryTier,
    RetainedHandleEntry, SchemaFieldSpec, SchemaMigratePlan, WaveCheckpoint,
    compute_body_alpha_hash, compute_sig_hash, compute_word_digest, extract_zed_module_fn_specs,
    recover_paused_stack,
};

type UnitRes = Result<(), Box<dyn Error>>;

fn mk_spec(name: &str, sig: &str, body: &[u8], callees: Vec<FnSlotId>) -> FnPatchSpec {
    let caps = PortCaps::deny_all();
    let a = compute_body_alpha_hash(body);
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash: compute_sig_hash(sig, false, false, &caps),
        alpha_hash: a,
        verified_zir_digest: a,
        tier: CodeTier::NativeCodePage,
        required_caps: caps,
        reads_external: false,
        writes_external: false,
        code_bytes: 128,
        callees,
    }
}

fn mk_frame(slot: FnSlotId, ep: Epoch, writes: Vec<ExternalWriteRecord>) -> LiveFrame {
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
        committed_external_writes: writes,
        has_uncommitted_txn: false,
        port_log_cursor: 0,
        wave_epoch: 1,
        active_closures: BTreeSet::new(),
        incompatible_schemas: BTreeSet::new(),
    }
}

#[test]
fn r2_p0_1_sig_hash_caps_zir_record_alpha_and_word_content_digests() -> UnitRes {
    // 1. `compute_sig_hash` distinguishes `net_connect`, `net_listen`, `proc_spawn`, and `env_vars`.
    let base_caps = PortCaps::deny_all();
    let base_h = compute_sig_hash("f()", false, false, &base_caps);
    let mut c_net_c = PortCaps::deny_all();
    c_net_c
        .net_connect
        .insert(NetGrant::loopback_v4(PortRange::single(443)));
    let mut c_net_l = PortCaps::deny_all();
    c_net_l
        .net_listen
        .insert(NetGrant::loopback_v4(PortRange::any()));
    let mut c_proc = PortCaps::deny_all();
    c_proc
        .proc_spawn
        .insert(ProcGrant::new("/bin/echo")?.allow_env("LANG")?);
    let mut c_env = PortCaps::deny_all();
    c_env.env_vars.insert("HOME".to_owned());
    for c in [&c_net_c, &c_net_l, &c_proc, &c_env] {
        assert_ne!(compute_sig_hash("f()", false, false, c), base_h);
    }

    // 2. Real Zed source with record-typed signature + α-renamed earlier local hits AlphaCutoff & wires callees.
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let rec_v1 = "first(a: int) -> int = a + 1;\n\
                  read_r(r: { x: int, y: int }) -> int = r.x + r.y;\n\
                  main() -> int = first(1) + read_r({ x: 10, y: 20 });\n";
    let rec_alpha = "first(shifted_name_one: int) -> int = shifted_name_one + 1;\n\
                     read_r(rec_param: { x: int, y: int }) -> int = rec_param.x + rec_param.y;\n\
                     main() -> int = first(1) + read_r({ x: 10, y: 20 });\n";
    let _ = eng.register_zed_source(&cap, "rec.zed", rec_v1)?;
    let s_first = eng.code.slot_by_name("first").ok_or("first")?;
    let s_read = eng.code.slot_by_name("read_r").ok_or("read_r")?;
    let s_main = eng.code.slot_by_name("main").ok_or("main")?;
    let main_slot = eng.code.get(s_main).ok_or("main slot")?;
    assert!(main_slot.callees.contains(&s_first) && main_slot.callees.contains(&s_read));
    assert!(
        eng.code
            .get(s_read)
            .ok_or("read")?
            .callers
            .contains(&s_main)
    );
    let plan = eng.apply_zed_source_edit(&cap, "rec.zed", rec_alpha)?;
    assert_eq!(plan.checkpoint, ChangeCheckpoint::AlphaCutoff);
    assert!(plan.changed_slots.is_empty());

    // 3. `scan_func_effects_and_callees` detects Read/Push/Sync + `extract_validated_zir_specs` rejects invalid ZIR.
    let mut interner = Interner::new();
    let p_in = interner.intern("stdin");
    let p_out = interner.intern("stdout");
    let mut zm = ZirModule::new();
    let empty_r = zm.regions.try_push(Region {
        kind: RegionKind::GammaBranch,
        params: vec![],
        nodes: vec![],
        results: vec![],
    })?;
    zm.region_pool.push(empty_r);
    zm.else_arm_pool.push(zed_zir::ElseArm {
        atom: p_out,
        handler: empty_r,
    });
    let root = zm.regions.try_push(Region {
        kind: RegionKind::Function,
        params: vec![],
        nodes: vec![],
        results: vec![],
    })?;
    let mut nids = Vec::new();
    for k in [
        NodeKind::Apply {
            target: zed_zir::ApplyTarget::Direct(FuncId(0)),
        },
        NodeKind::PortCall {
            port: p_in,
            op: PortOp::Read,
        },
        NodeKind::PortCall {
            port: p_out,
            op: PortOp::Push,
        },
        NodeKind::PortCall {
            port: p_out,
            op: PortOp::Sync,
        },
        NodeKind::Lambda {
            body: empty_r,
            param_count: 0,
            result_count: 0,
        },
        NodeKind::Gamma {
            branches: IdSpan::new(0, 1),
        },
        NodeKind::ElseHandle {
            body: empty_r,
            arms: IdSpan::new(0, 1),
            default_arm: Some(empty_r),
        },
        NodeKind::Return,
    ] {
        nids.push(zm.nodes.try_push(Node {
            region: root,
            kind: k,
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
        })?);
    }
    if let Some(reg) = zm.regions.get_mut(root) {
        reg.nodes = nids;
    }
    let (rd, wr, caps, cal) =
        scan_func_effects_and_callees(&zm, root, &["callee_fn".to_owned()], &interner)?;
    assert!(rd && wr && caps.stdin && caps.stdout && cal == vec!["callee_fn".to_owned()]);
    let mut bad_zm = ZirModule::new();
    bad_zm.entry = Some(FuncId(99));
    assert!(matches!(
        extract_validated_zir_specs("bad.zed", &bad_zm, &interner),
        Err(LivePatchError::InvalidZir { .. })
    ));
    let _ = RegionId(0);
    Ok(())
}

#[test]
fn r2_p0_1c_word_digest_content_equality_across_all_heap_tags() -> UnitRes {
    let mut rt = RtContext::default();
    let k1 = OwnedWord::int(11);
    let k2 = OwnedWord::int(22);

    // Allocate TWO distinct instances of every value tag and assert identical content digests!
    let pairs = [
        (
            rt.heap.alloc_bigint_owned(1, &[0xDEAD, 0xBEEF])?,
            rt.heap.alloc_bigint_owned(1, &[0xDEAD, 0xBEEF])?,
        ),
        (
            rt.heap.alloc_range_owned(1, 10, 2, true)?,
            rt.heap.alloc_range_owned(1, 10, 2, true)?,
        ),
        (
            rt.heap.alloc_atom_payload_owned(7, &k1)?,
            rt.heap.alloc_atom_payload_owned(7, &k1)?,
        ),
        (
            rt.heap.alloc_array_owned(&[&k1, &k2])?,
            rt.heap.alloc_array_owned(&[&k1, &k2])?,
        ),
        (
            rt.heap.alloc_pset_owned(&[&k1, &k2])?,
            rt.heap.alloc_pset_owned(&[&k2, &k1])?,
        ),
        (
            rt.heap.alloc_pmap_owned(&[(&k1, &k2)])?,
            rt.heap.alloc_pmap_owned(&[(&k1, &k2)])?,
        ),
        (
            rt.heap.alloc_closure_owned(0x1234, 2, &[&k1])?,
            rt.heap.alloc_closure_owned(0x1234, 2, &[&k1])?,
        ),
    ];
    let mut seen = BTreeSet::new();
    for (a, b) in pairs {
        let da = compute_word_digest(&rt.heap, &a)?;
        let db = compute_word_digest(&rt.heap, &b)?;
        assert_eq!(da, db, "distinct allocations of equal values must match");
        seen.insert(da);
        rt.heap.release(a)?;
        rt.heap.release(b)?;
    }
    assert_eq!(seen.len(), 7);
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r2_p0_2_deferred_remove_pin_qsbr_epoch_policy_b_and_zero_recheck() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();

    // 1. QSBR off-by-one fix: v1 installed at Epoch(1), swapped to v2 at Epoch(2).
    // Pinning Epoch(2) while unpinning Epoch(1) immediately reclaims v1!
    let s1 = eng
        .code
        .live_add_fn(&cap, mk_spec("f1", "->int", b"v1", vec![]))?;
    let ep1 = eng.code.get(s1).ok_or("s1")?.epoch;
    eng.code.pin_epoch(ep1);
    let _ = eng.code.apply_reactive_specs(
        &cap,
        &[(s1, mk_spec("f1", "->int", b"v2", vec![]))],
        &|_, _| None,
    )?;
    let ep2 = eng.code.get(s1).ok_or("s1 v2")?.epoch;
    assert!(ep2.0 > ep1.0);
    eng.code.pin_epoch(ep2);
    assert_eq!(eng.code.drain_retired_pages(), 0);
    assert_eq!(eng.code.unpin_epoch(ep1), 1);
    assert_eq!(eng.code.retired_page_count(), 0);
    let _ = eng.code.unpin_epoch(ep2);

    // 2. Removing an active Tier-3 Policy-A slot keeps its code page pinned until complete_deferred_frames!
    let s_rem = eng
        .code
        .live_add_fn(&cap, mk_spec("rem_act", "->int", b"r1", vec![]))?;
    let ep_rem = eng.code.get(s_rem).ok_or("s_rem")?.epoch;
    let mut f_act = mk_frame(s_rem, ep_rem, vec![]);
    f_act.has_committed_external_write = true;
    let mut st_act = LiveStackSnapshot {
        frames: vec![f_act],
        ..LiveStackSnapshot::default()
    };
    let (ec, eh, eo, ei) = Default::default();
    let rem_arr = [s_rem];
    let req_rem = PatchRequest {
        cap: &cap,
        edits: &[],
        removed_slots: &rem_arr,
        schema_migrations: &[],
        new_capture_layouts: &ec,
        new_handle_descriptors: &eh,
        osr_targets: &eo,
        preserved_idempotent_writes: &ei,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        wind_forward: None,
        osr_init: None,
        speculative_groups: &[],
    };
    let rep_rem = eng.apply_patch_transaction(
        &mut rt.heap,
        &mut st_act,
        &req_rem,
        &|_, _| None,
        &|_, _, _| Ok(OwnedWord::int(0)),
    )?;
    assert_eq!(rep_rem.selected_tier, RecoveryTier::Tier3DeferToBoundary);
    assert_eq!(rep_rem.reclaimed_code_pages, 0);
    assert_eq!(rep_rem.old_versions_retained, 1);
    assert_eq!(eng.complete_deferred_frames(&mut st_act), 1);
    assert_eq!(eng.code.retired_page_count(), 0);

    // 3. Policy B clears active_closures/incompatible_schemas & rolls back has_uncommitted_txn on popped + entry.
    let mut f_p0 = mk_frame(s1, ep2, vec![]);
    f_p0.has_committed_external_write = true;
    f_p0.has_uncommitted_txn = true;
    f_p0.active_closures.insert(11);
    f_p0.incompatible_schemas.insert(22);
    let mut f_p1 = mk_frame(s1, ep2, vec![]);
    f_p1.has_uncommitted_txn = true;
    let mut st_pb = LiveStackSnapshot {
        frames: vec![f_p0, f_p1],
        ..LiveStackSnapshot::default()
    };
    let cp = WaveCheckpoint {
        wave_epoch: 1,
        port_log_cursor: 0,
        prior_committed_outputs: 0,
    };
    let mut rep_pb = LivePatchReport::new(
        ChangeCheckpoint::BodyOnlyCutoff,
        RecoveryTier::Tier0ZeroRewind,
    );
    let mem_host = zed_rt::MemoryPortHost::new(PortCaps::deny_all());
    let sandbox = super::SandboxedReplayHost::from_memory_host(&mem_host);
    let ctx_pb = RecoveryContext {
        changed_slots: &BTreeSet::from([s1]),
        stale_closures: &BTreeSet::new(),
        incompatible_schemas: &BTreeSet::new(),
        osr_targets: &eo,
        preserved_idempotent_writes: &ei,
        replay_log: &[],
        policy: IrreversibleEffectPolicy::ReplayFromWaveCheckpoint,
        wave_checkpoint: Some(&cp),
        policy_b_sandbox: Some(&sandbox),
        wind_forward: None,
        osr_init: None,
    };
    assert_eq!(
        recover_paused_stack(
            &mut rt.heap,
            &mut eng.code,
            &mut st_pb,
            &ctx_pb,
            &mut rep_pb
        )?,
        RecoveryTier::Tier3WaveCheckpoint
    );
    assert_eq!(st_pb.rolled_back_txns, 2);
    assert!(st_pb.frames[0].active_closures.is_empty());
    assert!(st_pb.frames[0].incompatible_schemas.is_empty());
    assert!(!st_pb.frames[0].has_uncommitted_txn);

    // 4. P1(ii): downstream_recheck returning Digest::ZERO fails closed with InvalidZir.
    let s_caller = eng
        .code
        .live_add_fn(&cap, mk_spec("caller", "->int", b"c1", vec![s1]))?;
    let _ = s_caller;
    let sig_edit = mk_spec("f1", "->str", b"v3_sig", vec![]);
    assert!(matches!(
        eng.code
            .apply_reactive_specs(&cap, &[(s1, sig_edit)], &|_, _| Some(Digest::ZERO)),
        Err(LivePatchError::InvalidZir { .. })
    ));
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut st_pb)?;
    Ok(())
}

#[test]
fn r2_p0_3_multiframe_idempotent_replay_guard_schema_and_osr_types() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s_outer = eng
        .code
        .live_add_fn(&cap, mk_spec("outer", "->int", b"o1", vec![]))?;
    let s_inner = eng
        .code
        .live_add_fn(&cap, mk_spec("inner", "->int", b"i1", vec![]))?;
    let ep_o = eng.code.get(s_outer).ok_or("o")?.epoch;
    let ep_i = eng.code.get(s_inner).ok_or("i")?.epoch;
    let arg_d = compute_body_alpha_hash(b"k1");
    let idem_w = ExternalWriteRecord {
        port_op: "kv.put".to_owned(),
        arg_digest: arg_d,
        idempotent_write: true,
    };
    let (eo, mut rep) = (
        BTreeMap::new(),
        LivePatchReport::new(
            ChangeCheckpoint::BodyOnlyCutoff,
            RecoveryTier::Tier0ZeroRewind,
        ),
    );

    // 1. Multi-frame `[outer_edited, inner_idem]`: preserved ONLY on `inner` (NOT `outer_edited`) -> Tier 3!
    let pres_inner_only =
        BTreeMap::from([(s_inner, BTreeSet::from([("kv.put".to_owned(), arg_d)]))]);
    let mut st_mf = LiveStackSnapshot {
        frames: vec![
            mk_frame(s_outer, ep_o, vec![]),
            mk_frame(s_inner, ep_i, vec![idem_w.clone()]),
        ],
        ..LiveStackSnapshot::default()
    };
    let ctx_mf = RecoveryContext {
        changed_slots: &BTreeSet::from([s_outer]),
        stale_closures: &BTreeSet::new(),
        incompatible_schemas: &BTreeSet::new(),
        osr_targets: &eo,
        preserved_idempotent_writes: &pres_inner_only,
        replay_log: &[],
        policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        wind_forward: None,
        osr_init: None,
    };
    assert_eq!(
        recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st_mf, &ctx_mf, &mut rep)?,
        RecoveryTier::Tier3DeferToBoundary
    );
    let _ = eng.complete_deferred_frames(&mut st_mf);

    // When `outer_edited'` DOES preserve the write -> promotes cleanly to Tier 2!
    let pres_outer = BTreeMap::from([(s_outer, BTreeSet::from([("kv.put".to_owned(), arg_d)]))]);
    let ctx_mf_ok = RecoveryContext {
        preserved_idempotent_writes: &pres_outer,
        ..ctx_mf
    };
    assert_eq!(
        recover_paused_stack(
            &mut rt.heap,
            &mut eng.code,
            &mut st_mf,
            &ctx_mf_ok,
            &mut rep
        )?,
        RecoveryTier::Tier2PureRewindReplay
    );
    assert_eq!(rep.idempotent_tier2_promotions, 1);

    // 2. Unrecorded port reads (`stack.port_log_cursor > replay_log.len()`) fail closed to Tier 3!
    let mut st_unrec = LiveStackSnapshot {
        frames: vec![mk_frame(s_outer, ep_o, vec![])],
        port_log_cursor: 2,
        ..LiveStackSnapshot::default()
    };
    let short_log = [PortReplayEntry {
        port_key: "stdin".to_owned(),
        recorded_value: 1,
    }];
    let ctx_unrec = RecoveryContext {
        replay_log: &short_log,
        ..ctx_mf_ok
    };
    assert_eq!(
        recover_paused_stack(
            &mut rt.heap,
            &mut eng.code,
            &mut st_unrec,
            &ctx_unrec,
            &mut rep
        )?,
        RecoveryTier::Tier3DeferToBoundary
    );
    let _ = eng.complete_deferred_frames(&mut st_unrec);

    // 3. SchemaMigratePlan duplicate target field name & non-Int `default_int` -> Incompatible, 0 leaks!
    let mut flds = BTreeMap::new();
    flds.insert(
        "k".to_owned(),
        (FieldTypeTag::Str, rt.heap.alloc_rope_str_owned("keep")?),
    );
    let rec_id = eng.values.insert_record(LiveRecordValue {
        schema_id: 1,
        fields: flds,
    });
    let live_before = rt.heap.live_objects();
    let dup_plan = SchemaMigratePlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: vec![
            SchemaFieldSpec {
                name: "k".to_owned(),
                ty: FieldTypeTag::Str,
                default_int: None,
            },
            SchemaFieldSpec {
                name: "k".to_owned(),
                ty: FieldTypeTag::Str,
                default_int: None,
            },
        ],
    };
    assert!(matches!(
        eng.values
            .migrate_record(&mut rt.heap, rec_id, &dup_plan, &mut rep)?,
        MigrateOutcome::Incompatible { .. }
    ));
    let bad_def_plan = SchemaMigratePlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: vec![
            SchemaFieldSpec {
                name: "k".to_owned(),
                ty: FieldTypeTag::Str,
                default_int: None,
            },
            SchemaFieldSpec {
                name: "s".to_owned(),
                ty: FieldTypeTag::Str,
                default_int: Some(1),
            },
        ],
    };
    assert!(matches!(
        eng.values
            .migrate_record(&mut rt.heap, rec_id, &bad_def_plan, &mut rep)?,
        MigrateOutcome::Incompatible { .. }
    ));
    assert_eq!(rt.heap.live_objects(), live_before);

    // 4. Non-Int `OsrLocalSpec::NewPure` fails closed out of Tier 1!
    let bad_osr = BTreeMap::from([(
        s_outer,
        OsrTargetSpec {
            new_pc: 6,
            region_skeleton_hash: compute_body_alpha_hash(b"sk"),
            prefix_effects_hash: compute_body_alpha_hash(b"ef"),
            required_locals: BTreeMap::from([(
                "bad_pure".to_owned(),
                OsrLocalSpec::NewPure {
                    ty: FieldTypeTag::Str,
                    init_val: 7,
                    slice_hash: arg_d,
                },
            )]),
            expected_handles: BTreeSet::new(),
        },
    )]);
    let mut st_osr = LiveStackSnapshot {
        frames: vec![mk_frame(s_outer, ep_o, vec![])],
        ..LiveStackSnapshot::default()
    };
    let ctx_bad_osr = RecoveryContext {
        osr_targets: &bad_osr,
        ..ctx_mf_ok
    };
    assert_eq!(
        recover_paused_stack(
            &mut rt.heap,
            &mut eng.code,
            &mut st_osr,
            &ctx_bad_osr,
            &mut rep
        )?,
        RecoveryTier::Tier2PureRewindReplay
    );

    eng.values.clear_all(&mut rt.heap)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r2_cov_extract_migrate_reconcile_and_source_edges() -> UnitRes {
    use zed_zir::{ApplyTarget, ElseArm, ForkMode, JoinMode, NodeId, ParBoolOp};

    // 1. Public `extract_zed_module_fn_specs` + `apply_zed_source_edit` adding a new caller.
    let specs = extract_zed_module_fn_specs("mod.zed", "helper(x: int) -> int = x + 1;")?;
    assert_eq!(specs.len(), 1);
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let _ = eng.register_zed_source(&cap, "m.zed", "helper(x: int) -> int = x + 1;")?;
    let edit_plan = eng.apply_zed_source_edit(
        &cap,
        "m.zed",
        "helper(x: int) -> int = x + 2;\nnew_caller(x: int) -> int = helper(x) + 3;",
    )?;
    assert_eq!(edit_plan.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
    let helper_slot = eng.code.slot_by_name("helper").ok_or("missing helper")?;
    let caller_slot = eng
        .code
        .slot_by_name("new_caller")
        .ok_or("missing new_caller")?;
    assert!(
        eng.code
            .get(caller_slot)
            .is_some_and(|s| s.callees.contains(&helper_slot))
    );

    // 2. `scan_func_effects_and_callees` across all structured region kinds + invalid IDs.
    let mut interner = Interner::new();
    let port_in = interner.intern("stdin");
    let port_out = interner.intern("stdout");
    let atom_sym = interner.intern("err");
    let mut m = ZirModule::new();
    let mk_reg = |kind| Region {
        kind,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    };
    let r_root = m.regions.push(mk_reg(RegionKind::Function));
    let r_leaf_read = m.regions.push(mk_reg(RegionKind::GammaBranch));
    let r_leaf_push = m.regions.push(mk_reg(RegionKind::GammaBranch));
    let r_leaf_sync = m.regions.push(mk_reg(RegionKind::ElseHandler));
    let r_default = m.regions.push(mk_reg(RegionKind::ElseHandler));
    let mk_node = |kind, region| Node {
        kind,
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region,
    };
    let n_read = m.nodes.push(mk_node(
        NodeKind::PortCall {
            port: port_in,
            op: PortOp::Read,
        },
        r_leaf_read,
    ));
    let n_push = m.nodes.push(mk_node(
        NodeKind::PortCall {
            port: port_out,
            op: PortOp::Push,
        },
        r_leaf_push,
    ));
    let n_sync = m.nodes.push(mk_node(
        NodeKind::PortCall {
            port: port_out,
            op: PortOp::Sync,
        },
        r_leaf_sync,
    ));
    let n_call = m.nodes.push(mk_node(
        NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(0)),
        },
        r_default,
    ));
    let n_bad_call = m.nodes.push(mk_node(
        NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(99)),
        },
        r_default,
    ));
    m.regions
        .get_mut(r_leaf_read)
        .ok_or("r_leaf_read")?
        .nodes
        .push(n_read);
    m.regions
        .get_mut(r_leaf_push)
        .ok_or("r_leaf_push")?
        .nodes
        .push(n_push);
    m.regions
        .get_mut(r_leaf_sync)
        .ok_or("r_leaf_sync")?
        .nodes
        .push(n_sync);
    m.regions
        .get_mut(r_default)
        .ok_or("r_default")?
        .nodes
        .extend([n_call, n_bad_call]);
    let pool_start = m.region_pool.len() as u32;
    m.region_pool
        .extend([r_leaf_read, r_leaf_push, RegionId(999)]);
    let br_span = IdSpan::new(pool_start, 3);
    let arm_start = m.else_arm_pool.len() as u32;
    m.else_arm_pool.push(ElseArm {
        atom: atom_sym,
        handler: r_leaf_sync,
    });
    let arm_span = IdSpan::new(arm_start, 1);
    for kind in [
        NodeKind::Theta { body: r_leaf_read },
        NodeKind::ParBool {
            op: ParBoolOp::And,
            full_scan: false,
            branches: br_span,
        },
        NodeKind::ParFork {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            branches: br_span,
        },
        NodeKind::DagSchedule {
            fork_mode: ForkMode::Inline,
            chunks: br_span,
            schedule_idx: 0,
        },
        NodeKind::ElseHandle {
            body: r_leaf_push,
            arms: arm_span,
            default_arm: Some(r_default),
        },
        NodeKind::ElseHandle {
            body: r_leaf_push,
            arms: IdSpan::new(999, 1),
            default_arm: None,
        },
        NodeKind::Gamma {
            branches: IdSpan::new(999, 1),
        },
    ] {
        let nid = m.nodes.push(mk_node(kind, r_root));
        m.regions.get_mut(r_root).ok_or("r_root")?.nodes.push(nid);
    }
    m.regions
        .get_mut(r_root)
        .ok_or("r_root")?
        .nodes
        .push(NodeId(999));
    let (reads, writes, caps, callees) =
        crate::live_patch::zir_extract::scan_func_effects_and_callees(
            &m,
            r_root,
            &["target_fn".to_owned()],
            &interner,
        )?;
    assert!(reads && writes && caps.stdin && caps.stdout);
    assert_eq!(callees, vec!["target_fn".to_owned()]);

    // 3. `migrate_record` full matrix (mismatch, narrowing, missing default, success) + `reconcile` edges.
    let mut rt = RtContext::default();
    let rec_id = eng.values.insert_record(LiveRecordValue {
        schema_id: 10,
        fields: BTreeMap::from([
            (
                "x".to_owned(),
                (FieldTypeTag::Str, rt.heap.alloc_rope_str_owned("val")?),
            ),
            (
                "drop_me".to_owned(),
                (FieldTypeTag::Str, rt.heap.alloc_rope_str_owned("gone")?),
            ),
        ]),
    });
    let mut rep = LivePatchReport::new(
        ChangeCheckpoint::BodyOnlyCutoff,
        RecoveryTier::Tier0ZeroRewind,
    );
    for bad in [
        SchemaMigratePlan {
            old_schema_id: 999,
            new_schema_id: 11,
            target_fields: vec![],
        },
        SchemaMigratePlan {
            old_schema_id: 10,
            new_schema_id: 11,
            target_fields: vec![SchemaFieldSpec {
                name: "x".to_owned(),
                ty: FieldTypeTag::Int,
                default_int: None,
            }],
        },
        SchemaMigratePlan {
            old_schema_id: 10,
            new_schema_id: 11,
            target_fields: vec![SchemaFieldSpec {
                name: "req".to_owned(),
                ty: FieldTypeTag::Int,
                default_int: None,
            }],
        },
    ] {
        assert!(matches!(
            eng.values
                .migrate_record(&mut rt.heap, rec_id, &bad, &mut rep)?,
            MigrateOutcome::Incompatible { .. }
        ));
    }
    let ok_mig = SchemaMigratePlan {
        old_schema_id: 10,
        new_schema_id: 11,
        target_fields: vec![
            SchemaFieldSpec {
                name: "x".to_owned(),
                ty: FieldTypeTag::Str,
                default_int: None,
            },
            SchemaFieldSpec {
                name: "added".to_owned(),
                ty: FieldTypeTag::Int,
                default_int: Some(7),
            },
        ],
    };
    assert!(matches!(
        eng.values
            .migrate_record(&mut rt.heap, rec_id, &ok_mig, &mut rep)?,
        MigrateOutcome::Migrated {
            fields_transferred: 1,
            fields_added: 1,
            fields_dropped: 1,
        }
    ));

    let arg_d = compute_body_alpha_hash(b"arg");
    let va = eng
        .values
        .insert_memo_cell(&rt.heap, helper_slot, arg_d, arg_d, OwnedWord::int(1))?;
    let vb = eng
        .values
        .insert_memo_cell(&rt.heap, caller_slot, arg_d, arg_d, OwnedWord::int(2))?;
    let vc = eng
        .values
        .insert_memo_cell(&rt.heap, caller_slot, arg_d, arg_d, OwnedWord::int(3))?;
    let vd = eng
        .values
        .insert_memo_cell(&rt.heap, caller_slot, arg_d, arg_d, OwnedWord::int(4))?;
    assert!(eng.values.add_cell_dependency(va, vb));
    assert!(eng.values.add_cell_dependency(va, vc));
    assert!(eng.values.add_cell_dependency(vb, vd));
    assert!(eng.values.add_cell_dependency(vc, vd));
    let mut changed = BTreeSet::from([helper_slot, caller_slot]);
    let removed = BTreeSet::from([caller_slot]);
    assert!(
        eng.values
            .reconcile_memo_cells(
                &mut rt.heap,
                &eng.code,
                &BTreeSet::from([helper_slot]),
                &BTreeSet::new(),
                &|_, _, _| Err(LivePatchError::HeapError("eval_err".to_owned())),
                &mut rep,
            )
            .is_err()
    );
    eng.values.reconcile_memo_cells(
        &mut rt.heap,
        &eng.code,
        &changed,
        &removed,
        &|_, _, _| Ok(OwnedWord::int(9)),
        &mut rep,
    )?;

    let cl_id = eng.values.insert_closure(caller_slot, arg_d, arg_d, vec![]);
    let h_id = HandleId(42);
    eng.values.insert_handle(RetainedHandleEntry {
        handle_id: h_id,
        owner_slot: caller_slot,
        descriptor_digest: arg_d,
        diffable: false,
        active: true,
    });
    // Overwrite same HandleId (exercises existing-entry branch).
    eng.values.insert_handle(RetainedHandleEntry {
        handle_id: h_id,
        owner_slot: caller_slot,
        descriptor_digest: arg_d,
        diffable: false,
        active: false,
    });
    let stale1 = eng.values.reconcile_closures(
        &mut rt.heap,
        &eng.code,
        &changed,
        &removed,
        &BTreeMap::new(),
        &mut rep,
    )?;
    assert_eq!(stale1, vec![cl_id]);
    // Re-insert inactive closure via second pass on removed slot + inactive handle.
    let cl2 = eng.values.insert_closure(helper_slot, arg_d, arg_d, vec![]);
    let _ = eng.values.reconcile_closures(
        &mut rt.heap,
        &eng.code,
        &BTreeSet::from([helper_slot]),
        &BTreeSet::new(),
        &BTreeMap::from([(helper_slot, compute_body_alpha_hash(b"new_cap"))]),
        &mut rep,
    )?;
    let stale2 = eng.values.reconcile_closures(
        &mut rt.heap,
        &eng.code,
        &BTreeSet::new(),
        &BTreeSet::from([helper_slot]),
        &BTreeMap::new(),
        &mut rep,
    )?;
    assert!(stale2.is_empty());
    assert!(cl2 > 0);
    changed.insert(helper_slot);
    eng.values.reconcile_handles(
        &BTreeSet::from([h_id]),
        &removed,
        &BTreeMap::new(),
        &mut rep,
    );

    eng.values.clear_all(&mut rt.heap)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
