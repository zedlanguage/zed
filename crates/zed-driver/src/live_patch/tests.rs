//! Unit tests for `live_patch` ZIR local α-hashing, Chapter 5.9 §4(3)
//! `idempotentWrite` Tier-2 promotion vs Tier-3 fail-closed, and fail-closed guard paths.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_intern::Interner;
use zed_rt::{OwnedWord, PortCaps, RtContext, RtHeap};
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, ElseArm, ForkMode, FuncId, IdSpan, JoinMode, Node,
    NodeId, NodeKind, ParBoolOp, PortOp, PrimOp, Region, RegionId, RegionKind, ValueId, ZirModule,
};

use super::{
    ChangeCheckpoint, CodeTier, Epoch, ExternalWriteRecord, FieldTypeTag, FnPatchSpec, FnSlotId,
    HandleId, IrreversibleEffectPolicy, LiveFrame, LivePatchCap, LivePatchEngine, LivePatchError,
    LivePatchReport, LiveStackSnapshot, LocalBinding, OsrLocalSpec, OsrTargetSpec, PatchRequest,
    PreservedIdempotentWrites, RecoveryContext, RecoveryTier, RetainedHandleEntry, ValId,
    compute_body_alpha_hash, compute_local_func_alpha_hash, compute_sig_hash, recover_paused_stack,
};

type UnitRes = Result<(), Box<dyn Error>>;

fn make_idem_spec(name: &str, body: &[u8]) -> FnPatchSpec {
    let a = compute_body_alpha_hash(body);
    let caps = PortCaps::stdio();
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash: compute_sig_hash("->int", false, true, &caps),
        alpha_hash: a,
        verified_zir_digest: a,
        tier: CodeTier::NativeCodePage,
        required_caps: caps,
        reads_external: false,
        writes_external: true,
        code_bytes: 128,
        callees: Vec::new(),
    }
}

fn make_idem_frame(slot: FnSlotId, ep: Epoch, writes: Vec<ExternalWriteRecord>) -> LiveFrame {
    LiveFrame {
        fn_slot: slot,
        fn_alpha_hash: compute_body_alpha_hash(b"v1"),
        pinned_epoch: ep,
        zir_pc: 5,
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

fn run_idem_patch(
    eng: &mut LivePatchEngine,
    heap: &mut RtHeap,
    cap: &LivePatchCap,
    slot: FnSlotId,
    body: &[u8],
    preserved: &PreservedIdempotentWrites,
    st: &mut LiveStackSnapshot,
) -> Result<LivePatchReport, Box<dyn Error>> {
    let (ec, eh, eo) = Default::default();
    let edits = vec![(slot, make_idem_spec("sync_kv", body))];
    let req = PatchRequest {
        cap,
        edits: &edits,
        removed_slots: &[],
        schema_migrations: &[],
        new_capture_layouts: &ec,
        new_handle_descriptors: &eh,
        osr_targets: &eo,
        preserved_idempotent_writes: preserved,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        wind_forward: None,
        osr_init: None,
        speculative_groups: &[],
    };
    Ok(
        eng.apply_patch_transaction(heap, st, &req, &|_, s| Some(s.alpha_hash), &|_, _, _| {
            Ok(OwnedWord::int(0))
        })?,
    )
}

fn build_all_node_kinds_module(
    interner: &mut Interner,
) -> Result<(ZirModule, RegionId), Box<dyn Error>> {
    let (atom, port) = (interner.intern("err"), interner.intern("io"));
    let mut m = ZirModule::new();
    let empty = m.regions.try_push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })?;
    let cid = m.consts.try_push(ConstVal::Bool(true))?;
    m.region_pool.extend_from_slice(&[empty, empty]);
    m.else_arm_pool.push(ElseArm {
        atom,
        handler: empty,
    });
    let (ps, as_) = (IdSpan::new(0, 2), IdSpan::new(0, 1));
    let kinds = [
        NodeKind::Const(cid),
        NodeKind::Prim(PrimOp::Add),
        NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(0)),
        },
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        },
        NodeKind::LoadParam { index: 0 },
        NodeKind::Return,
        NodeKind::Lambda {
            body: empty,
            param_count: 1,
            result_count: 1,
        },
        NodeKind::Theta { body: empty },
        NodeKind::Gamma { branches: ps },
        NodeKind::ParBool {
            op: ParBoolOp::And,
            full_scan: false,
            branches: ps,
        },
        NodeKind::ParFork {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            branches: ps,
        },
        NodeKind::DagSchedule {
            fork_mode: ForkMode::Inline,
            chunks: ps,
            schedule_idx: 0,
        },
        NodeKind::ElseHandle {
            body: empty,
            arms: as_,
            default_arm: Some(empty),
        },
        NodeKind::PortCall {
            port,
            op: PortOp::Read,
        },
    ];
    let root = m.regions.try_push(Region {
        kind: RegionKind::Function,
        params: vec![ValueId(0)],
        nodes: Vec::new(),
        results: vec![ValueId(0)],
    })?;
    m.edge_facts.push(EdgeFact::default());
    m.value_pool.push(ValueId(0));
    let mut nids = Vec::with_capacity(kinds.len());
    for (i, kind) in kinds.into_iter().enumerate() {
        let io = if i == 0 {
            IdSpan::new(0, 1)
        } else {
            IdSpan::EMPTY
        };
        nids.push(m.nodes.try_push(Node {
            region: root,
            kind,
            inputs: io,
            outputs: io,
        })?);
    }
    if let Some(reg) = m.regions.get_mut(root) {
        reg.nodes = nids;
    }
    Ok((m, root))
}

#[test]
fn local_alpha_hash_covers_all_zir_node_kinds_and_errors() -> UnitRes {
    let mut interner = Interner::new();
    let (mut m, root) = build_all_node_kinds_module(&mut interner)?;
    let names = vec!["f".to_owned()];
    let sa = vec![compute_body_alpha_hash(b"a")];
    let sb = vec![compute_body_alpha_hash(b"b")];
    let h1 = compute_local_func_alpha_hash(&m, &interner, root, &names, &sa)?;
    assert_eq!(
        h1,
        compute_local_func_alpha_hash(&m, &interner, root, &names, &sa)?
    );
    assert_ne!(
        h1,
        compute_local_func_alpha_hash(&m, &interner, root, &names, &sb)?
    );
    assert!(compute_local_func_alpha_hash(&m, &interner, RegionId(999), &names, &sa).is_err());
    if let Some(reg) = m.regions.get_mut(root) {
        reg.nodes.push(NodeId(999));
    }
    assert!(compute_local_func_alpha_hash(&m, &interner, root, &names, &sa).is_err());
    let bad = m.nodes.try_push(Node {
        region: root,
        kind: NodeKind::Const(ConstId(999)),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    })?;
    if let Some(reg) = m.regions.get_mut(root) {
        reg.nodes = vec![bad];
    }
    assert!(compute_local_func_alpha_hash(&m, &interner, root, &names, &sa).is_err());
    Ok(())
}

#[test]
fn chapter59_idempotent_write_tier2_promotion_and_fail_closed_tier3() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let slot = eng
        .code
        .live_add_fn(&cap, make_idem_spec("sync_kv", b"v1"))?;
    let ep = eng.code.get(slot).ok_or("missing slot")?.epoch;
    let arg_k1 = compute_body_alpha_hash(b"kv_put_k1_v1");
    let idem_rec = ExternalWriteRecord {
        port_op: "kv.put".to_owned(),
        arg_digest: arg_k1,
        idempotent_write: true,
    };
    let preserved = BTreeMap::from([(slot, BTreeSet::from([("kv.put".to_owned(), arg_k1)]))]);
    let altered = BTreeMap::from([(
        slot,
        BTreeSet::from([("kv.put".to_owned(), compute_body_alpha_hash(b"other"))]),
    )]);
    let empty_pres = BTreeMap::new();

    let mut st1 = LiveStackSnapshot {
        frames: vec![make_idem_frame(slot, ep, vec![idem_rec.clone()])],
        ..LiveStackSnapshot::default()
    };
    let rep1 = run_idem_patch(
        &mut eng,
        &mut rt.heap,
        &cap,
        slot,
        b"v2",
        &preserved,
        &mut st1,
    )?;
    assert_eq!(rep1.selected_tier, RecoveryTier::Tier2PureRewindReplay);
    assert_eq!(rep1.idempotent_tier2_promotions, 1);
    assert_eq!(rep1.duplicated_external_writes, 0);
    assert!(st1.frames[0].committed_external_writes.is_empty());

    for (tag, pmap) in [(b"v3_del".as_slice(), &empty_pres), (b"v3_arg", &altered)] {
        let mut st = LiveStackSnapshot {
            frames: vec![make_idem_frame(slot, ep, vec![idem_rec.clone()])],
            ..LiveStackSnapshot::default()
        };
        let rep = run_idem_patch(&mut eng, &mut rt.heap, &cap, slot, tag, pmap, &mut st)?;
        assert_eq!(rep.selected_tier, RecoveryTier::Tier3DeferToBoundary);
        assert_eq!(rep.idempotent_tier2_promotions, 0);
        let _ = eng.complete_deferred_frames(&mut st);
    }

    let non_idem = ExternalWriteRecord {
        port_op: "log.append".to_owned(),
        arg_digest: arg_k1,
        idempotent_write: false,
    };
    let mut st3 = LiveStackSnapshot {
        frames: vec![make_idem_frame(slot, ep, vec![idem_rec, non_idem])],
        ..LiveStackSnapshot::default()
    };
    let rep3 = run_idem_patch(
        &mut eng,
        &mut rt.heap,
        &cap,
        slot,
        b"v4",
        &preserved,
        &mut st3,
    )?;
    assert_eq!(rep3.selected_tier, RecoveryTier::Tier3DeferToBoundary);
    assert_eq!(rep3.idempotent_tier2_promotions, 0);
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut st3)?;
    Ok(())
}

#[test]
fn fail_closed_guards_cover_caps_code_table_and_diff() -> UnitRes {
    let base = LivePatchCap::new(PortCaps::deny_all(), true);
    let mut caps_list = [(); 11].map(|()| PortCaps::deny_all());
    caps_list[0].stdin = true;
    caps_list[1].stdout = true;
    caps_list[2].stderr = true;
    caps_list[3].clock = true;
    caps_list[4].log = true;
    caps_list[5].read_paths.insert("a".to_owned());
    caps_list[6].write_paths.insert("b".to_owned());
    caps_list[7]
        .net_connect
        .insert(zed_rt::port_net::NetGrant::loopback_v4(
            zed_rt::port_net::PortRange::single(80),
        ));
    caps_list[8]
        .net_listen
        .insert(zed_rt::port_net::NetGrant::loopback_v4(
            zed_rt::port_net::PortRange::any(),
        ));
    caps_list[9]
        .proc_spawn
        .insert(zed_rt::port_proc::ProcGrant::new("/bin/echo")?);
    caps_list[10].env_vars.insert("X".to_owned());
    for c in &caps_list {
        assert!(!base.contains_caps(c));
    }
    let u_ab = FieldTypeTag::Union(BTreeSet::from(["a".to_owned(), "b".to_owned()]));
    let u_a = FieldTypeTag::Union(BTreeSet::from(["a".to_owned()]));
    assert!(!u_ab.is_subtype_of(&u_a));

    let mut eng = LivePatchEngine::new();
    let unk = FnSlotId(999);
    assert_eq!(eng.code.unpin_epoch(Epoch(77)), 0);
    assert!(eng.code.add_specialization_dep(unk, 1).is_err());
    assert!(eng.code.add_retained_port_dep(unk, HandleId(1)).is_err());
    assert!(eng.code.live_remove_fn(&base, unk).is_err());
    assert!(eng.code.resolve_callable(unk).is_err());
    let d0 = compute_body_alpha_hash(b"x");
    assert!(!eng.code.is_alpha_cutoff_o1(unk, d0, d0));
    assert!(
        eng.register_zed_source(&base, "bad.zed", "broken(")
            .is_err()
    );
    assert!(
        eng.apply_zed_source_edit(&base, "bad.zed", "broken(")
            .is_err()
    );

    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let s1 = eng.code.live_add_fn(&cap, make_idem_spec("f1", b"s1"))?;
    let s2 = eng.code.live_add_fn(&cap, make_idem_spec("f2", b"s2"))?;
    let mut s1_sig = make_idem_spec("f1", b"s1_v2");
    s1_sig.sig_hash = compute_sig_hash("int->str", false, true, &PortCaps::stdio());
    let s2_body = make_idem_spec("f2", b"s2_v2");
    let d_mix = eng
        .code
        .apply_reactive_specs(&cap, &[(s1, s1_sig), (s2, s2_body)], &|_, s| {
            Some(s.alpha_hash)
        })?;
    assert_eq!(d_mix.checkpoint, ChangeCheckpoint::InterfaceDirtyCone);
    assert!(
        eng.code
            .apply_reactive_specs(&cap, &[(unk, make_idem_spec("f1", b"x"))], &|_, _| None)
            .is_err()
    );
    let _ = eng.code.live_remove_fn(&cap, s2)?;
    assert_eq!(eng.code.live_remove_fn(&cap, s2)?, 0);
    assert!(!eng.code.is_alpha_cutoff_o1(s2, d0, d0));

    // Unregistered external callee slots cover `if let Some(t)` miss branches in add/swap/remove.
    let mut ext_spec = make_idem_spec("ext_caller", b"ext1");
    ext_spec.callees = vec![FnSlotId(998)];
    let s_ext = eng.code.live_add_fn(&cap, ext_spec)?;
    let mut ext_v2 = make_idem_spec("ext_caller", b"ext2");
    ext_v2.callees = vec![FnSlotId(997)];
    let _ = eng
        .code
        .apply_reactive_specs(&cap, &[(s_ext, ext_v2)], &|_, _| None)?;
    let _ = eng.code.live_remove_fn(&cap, s_ext)?;
    // Engine register/edit capability error paths (both add-fn and update-existing-fn paths).
    let no_splice = LivePatchCap::new(PortCaps::deny_all(), false);
    assert!(
        eng.register_zed_source(&no_splice, "ok.zed", "main() -> int = 1;\n")
            .is_err()
    );
    assert!(
        eng.apply_zed_source_edit(&no_splice, "ok.zed", "main() -> int = 2;\n")
            .is_err()
    );
    let _ = eng.register_zed_source(&base, "ok.zed", "main() -> int = 1;\n")?;
    assert!(
        eng.apply_zed_source_edit(&no_splice, "ok.zed", "main() -> int = 2;\n")
            .is_err()
    );
    Ok(())
}

#[test]
fn fail_closed_guards_cover_reconcile_and_engine_errors() -> UnitRes {
    let base = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut other_rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let mut stack = LiveStackSnapshot::default();
    let s1 = eng.code.live_add_fn(&base, make_idem_spec("f1", b"v1"))?;
    let d_a = compute_body_alpha_hash(b"a");

    let foreign = other_rt
        .heap
        .alloc_rope_str_owned("foreign-heap-rope-payload")?;
    assert!(
        eng.values
            .insert_memo_cell(&rt.heap, s1, d_a, d_a, foreign)
            .is_err()
    );
    let w_ok = rt.heap.alloc_rope_str_owned("ok")?;
    let v1 = eng.values.insert_memo_cell(&rt.heap, s1, d_a, d_a, w_ok)?;
    let w_ok2 = rt.heap.alloc_rope_str_owned("ok2")?;
    let v2 = eng.values.insert_memo_cell(&rt.heap, s1, d_a, d_a, w_ok2)?;
    let w_ok3 = rt.heap.alloc_rope_str_owned("ok3")?;
    let v3 = eng.values.insert_memo_cell(&rt.heap, s1, d_a, d_a, w_ok3)?;
    assert!(eng.values.add_cell_dependency(v1, v3));
    assert!(eng.values.add_cell_dependency(v2, v3));
    let _ = eng.values.insert_closure(s1, d_a, d_a, vec![]);
    eng.values.insert_handle(RetainedHandleEntry {
        handle_id: HandleId(77),
        owner_slot: s1,
        descriptor_digest: d_a,
        diffable: true,
        active: true,
    });
    let (ec, eh, eo, ei) = Default::default();
    let bad_rem = [FnSlotId(999)];
    let req_rem = PatchRequest {
        cap: &base,
        edits: &[],
        removed_slots: &bad_rem,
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
    assert!(
        eng.apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
            &req_rem,
            &|_, _| None,
            &|_, _, _| { Ok(OwnedWord::int(0)) }
        )
        .is_err()
    );
    // Unknown edit slot & unknown record migration error paths in `run_paused_patch` / `reconcile_phase`.
    let bad_ed = [(FnSlotId(999), make_idem_spec("unk", b"u"))];
    let req_unk = PatchRequest {
        edits: &bad_ed,
        removed_slots: &[],
        ..req_rem
    };
    assert!(
        eng.apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
            &req_unk,
            &|_, _| None,
            &|_, _, _| Ok(OwnedWord::int(0))
        )
        .is_err()
    );
    let bad_mig = [(
        ValId(777),
        super::SchemaMigratePlan {
            old_schema_id: 1,
            new_schema_id: 2,
            target_fields: vec![],
        },
    )];
    let req_mig = PatchRequest {
        edits: &[],
        removed_slots: &[],
        schema_migrations: &bad_mig,
        ..req_rem
    };
    assert!(
        eng.apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
            &req_mig,
            &|_, _| None,
            &|_, _, _| Ok(OwnedWord::int(0))
        )
        .is_err()
    );
    // Diamond cell reconcile (`v1 -> v3`, `v2 -> v3`) + eval_cell error path.
    let ed_ok = [(s1, make_idem_spec("f1", b"v2_diamond"))];
    let req_ok = PatchRequest {
        edits: &ed_ok,
        removed_slots: &[],
        ..req_rem
    };
    let _ = eng.apply_patch_transaction(
        &mut rt.heap,
        &mut stack,
        &req_ok,
        &|_, _| None,
        &|_, _, h| {
            h.alloc_rope_str_owned("reconciled")
                .map_err(|e| LivePatchError::HeapError(e.to_string()))
        },
    )?;
    let ed_err = [(s1, make_idem_spec("f1", b"v3_err"))];
    let req_err = PatchRequest {
        edits: &ed_err,
        removed_slots: &[],
        ..req_rem
    };
    assert!(
        eng.apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
            &req_err,
            &|_, _| None,
            &|_, _, _| { Err(LivePatchError::HeapError("boom".to_owned())) }
        )
        .is_err()
    );
    let mut rep = LivePatchReport::new(
        ChangeCheckpoint::BodyOnlyCutoff,
        RecoveryTier::Tier0ZeroRewind,
    );
    let _ = eng.values.reconcile_closures(
        &mut rt.heap,
        &eng.code,
        &BTreeSet::from([s1]),
        &BTreeSet::new(),
        &BTreeMap::new(),
        &mut rep,
    )?;
    eng.values.reconcile_handles(
        &BTreeSet::from([HandleId(77)]),
        &BTreeSet::new(),
        &BTreeMap::new(),
        &mut rep,
    );
    assert_eq!(rep.retained_handles_patched, 0);
    eng.values.reconcile_handles(
        &BTreeSet::from([HandleId(77)]),
        &BTreeSet::new(),
        &BTreeMap::from([(HandleId(77), d_a)]),
        &mut rep,
    );
    assert_eq!(rep.retained_handles_patched, 1);
    let _ = ValId(0);
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    Ok(())
}

#[test]
fn fail_closed_guards_cover_osr_and_stack_release() -> UnitRes {
    let base = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut other_rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s1 = eng.code.live_add_fn(&base, make_idem_spec("f1", b"v1"))?;
    let ep = eng.code.get(s1).ok_or("slot")?.epoch;
    let d_a = compute_body_alpha_hash(b"a");
    let sk = compute_body_alpha_hash(b"sk");
    let ef = compute_body_alpha_hash(b"ef");
    let (eo, ei) = Default::default();
    let mut rep = LivePatchReport::new(
        ChangeCheckpoint::BodyOnlyCutoff,
        RecoveryTier::Tier0ZeroRewind,
    );

    let mut f_bad = make_idem_frame(s1, ep, vec![]);
    f_bad.live_locals.insert(
        "a".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Str,
            slice_hash: sk,
            value: other_rt.heap.alloc_rope_str_owned("foreign-heap-rope-x")?,
        },
    );
    assert!(f_bad.release_locals_only(&mut rt.heap).is_err());
    let mut f_bad2 = make_idem_frame(s1, ep, vec![]);
    f_bad2
        .entry_args
        .push(other_rt.heap.alloc_rope_str_owned("foreign-heap-rope-y")?);
    let mut st_bad = LiveStackSnapshot {
        frames: vec![f_bad2],
        ..LiveStackSnapshot::default()
    };
    assert!(st_bad.clear_all(&mut rt.heap).is_err());

    let mk = |pfx, hdl, loc| OsrTargetSpec {
        new_pc: 1,
        region_skeleton_hash: sk,
        prefix_effects_hash: pfx,
        required_locals: loc,
        expected_handles: hdl,
    };
    let bad_loc = BTreeMap::from([(
        "v".to_owned(),
        OsrLocalSpec::Surviving {
            ty: FieldTypeTag::Int,
            slice_hash: ef,
        },
    )]);
    for t in [
        mk(d_a, BTreeSet::new(), BTreeMap::new()),
        mk(ef, BTreeSet::from([HandleId(5)]), BTreeMap::new()),
        mk(ef, BTreeSet::new(), bad_loc),
    ] {
        let mut f = make_idem_frame(s1, ep, vec![]);
        f.live_locals.insert(
            "v".to_owned(),
            LocalBinding {
                ty: FieldTypeTag::Int,
                slice_hash: sk,
                value: OwnedWord::int(1),
            },
        );
        let mut st = LiveStackSnapshot {
            frames: vec![f],
            ..LiveStackSnapshot::default()
        };
        let om = BTreeMap::from([(s1, t)]);
        let ctx = RecoveryContext {
            changed_slots: &BTreeSet::from([s1]),
            stale_closures: &BTreeSet::new(),
            incompatible_schemas: &BTreeSet::new(),
            osr_targets: &om,
            preserved_idempotent_writes: &ei,
            replay_log: &[],
            policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
            wave_checkpoint: None,
            policy_b_sandbox: None,
            wind_forward: None,
            osr_init: None,
        };
        assert_eq!(
            recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st, &ctx, &mut rep)?,
            RecoveryTier::Tier2PureRewindReplay
        );
    }
    let mut f_inc = make_idem_frame(s1, ep, vec![]);
    f_inc.incompatible_schemas.insert(55);
    let mut st_inc = LiveStackSnapshot {
        frames: vec![f_inc],
        ..LiveStackSnapshot::default()
    };
    let ctx_inc = RecoveryContext {
        changed_slots: &BTreeSet::new(),
        stale_closures: &BTreeSet::new(),
        incompatible_schemas: &BTreeSet::from([55]),
        osr_targets: &eo,
        preserved_idempotent_writes: &ei,
        replay_log: &[],
        policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        wind_forward: None,
        osr_init: None,
    };
    assert_eq!(
        recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st_inc, &ctx_inc, &mut rep)?,
        RecoveryTier::Tier2PureRewindReplay
    );
    // Foreign-heap unwind error on callable slot, then tombstoned slot fails closed to Tier 3.
    let ctx_rem = RecoveryContext {
        changed_slots: &BTreeSet::from([s1]),
        ..ctx_inc
    };
    let mut f_err_loc = make_idem_frame(s1, ep, vec![]);
    f_err_loc.live_locals.insert(
        "bad".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Str,
            slice_hash: sk,
            value: other_rt.heap.alloc_rope_str_owned("foreign-heap-rope-z")?,
        },
    );
    let mut st_err = LiveStackSnapshot {
        frames: vec![f_err_loc],
        ..LiveStackSnapshot::default()
    };
    assert!(
        recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st_err, &ctx_rem, &mut rep).is_err()
    );
    let _ = eng.code.live_remove_fn(&base, s1)?;
    let mut st_rem = LiveStackSnapshot {
        frames: vec![
            make_idem_frame(s1, ep, vec![]),
            make_idem_frame(s1, ep, vec![]),
        ],
        ..LiveStackSnapshot::default()
    };
    assert_eq!(
        recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st_rem, &ctx_rem, &mut rep)?,
        RecoveryTier::Tier3DeferToBoundary
    );
    let _ = eng.complete_deferred_frames(&mut st_rem);
    let mut f_sh = make_idem_frame(s1, ep, vec![]);
    f_sh.entry_args
        .push(other_rt.heap.alloc_rope_str_owned("foreign-heap-rope-sh")?);
    let mut st_sh = LiveStackSnapshot {
        frames: vec![f_sh],
        ..LiveStackSnapshot::default()
    };
    assert!(
        eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut st_sh)
            .is_err()
    );
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn fail_closed_guards_cover_reconcile_clear_and_shutdown() -> UnitRes {
    let base = LivePatchCap::new(PortCaps::stdio(), true);
    let (mut rt, mut other_rt) = (RtContext::default(), RtContext::default());
    let mut eng = LivePatchEngine::new();
    let s1 = eng.code.live_add_fn(&base, make_idem_spec("f1", b"v1"))?;
    let d_a = compute_body_alpha_hash(b"a");

    // 1. `clear_all` error on record + cell + `shutdown_and_verify_zero_leaks` leaked_pages & values error.
    let mut r_fields = BTreeMap::new();
    r_fields.insert(
        "k".to_owned(),
        (
            FieldTypeTag::Str,
            other_rt.heap.alloc_rope_str_owned("foreign-heap-bad_rec")?,
        ),
    );
    let _ = eng.values.insert_record(super::LiveRecordValue {
        schema_id: 1,
        fields: r_fields,
    });
    assert!(eng.values.clear_all(&mut rt.heap).is_err());
    let w_cell = other_rt
        .heap
        .alloc_rope_str_owned("foreign-heap-bad_cell")?;
    let _ = eng
        .values
        .insert_memo_cell(&other_rt.heap, s1, d_a, d_a, w_cell)?;
    let mut empty_st = LiveStackSnapshot::default();
    assert!(
        eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut empty_st)
            .is_err()
    );

    // 2. `reconcile_closures` foreign-heap release error via `apply_patch_transaction`.
    let _ = eng.values.insert_closure(
        s1,
        d_a,
        d_a,
        vec![other_rt.heap.alloc_rope_str_owned("foreign-heap-bad_cl")?],
    );
    let (ec, eh, eo, ei) = Default::default();
    let ed_cl = [(s1, make_idem_spec("f1", b"v2"))];
    let req_cl = PatchRequest {
        cap: &base,
        edits: &ed_cl,
        removed_slots: &[],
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
    assert!(
        eng.apply_patch_transaction(
            &mut rt.heap,
            &mut empty_st,
            &req_cl,
            &|_, _| None,
            &|_, _, _| { Ok(OwnedWord::int(0)) }
        )
        .is_err()
    );
    // Pinned retired page triggers `leaked_pages != 0` on shutdown.
    let mut eng_pin = LivePatchEngine::new();
    let sp = eng_pin
        .code
        .live_add_fn(&base, make_idem_spec("p", b"p1"))?;
    let ep_p = eng_pin.code.get(sp).ok_or("sp")?.epoch;
    eng_pin.code.pin_epoch(ep_p);
    let _ = eng_pin.code.apply_reactive_specs(
        &base,
        &[(sp, make_idem_spec("p", b"p2"))],
        &|_, _| None,
    )?;
    assert!(
        eng_pin
            .shutdown_and_verify_zero_leaks(&mut rt.heap, &mut empty_st)
            .is_err()
    );
    // Direct `reconcile_closures`, `clear_all` (closure), & `reconcile_memo_cells` (removed producer) foreign-word errors.
    let mut store_cl = super::LiveValueStore::new();
    let _ = store_cl.insert_closure(
        s1,
        d_a,
        d_a,
        vec![other_rt.heap.alloc_rope_str_owned("foreign-heap-rope-c1")?],
    );
    let mut rep_e = LivePatchReport::new(
        ChangeCheckpoint::BodyOnlyCutoff,
        RecoveryTier::Tier0ZeroRewind,
    );
    assert!(
        store_cl
            .reconcile_closures(
                &mut rt.heap,
                &eng.code,
                &BTreeSet::from([s1]),
                &BTreeSet::new(),
                &BTreeMap::new(),
                &mut rep_e
            )
            .is_err()
    );
    let mut store_cl2 = super::LiveValueStore::new();
    let _ = store_cl2.insert_closure(
        s1,
        d_a,
        d_a,
        vec![other_rt.heap.alloc_rope_str_owned("foreign-heap-rope-c2")?],
    );
    assert!(store_cl2.clear_all(&mut rt.heap).is_err());
    let mut store_rem = super::LiveValueStore::new();
    let w_rm = other_rt.heap.alloc_rope_str_owned("foreign-heap-rope-rm")?;
    let _ = store_rem.insert_memo_cell(&other_rt.heap, s1, d_a, d_a, w_rm)?;
    assert!(
        store_rem
            .reconcile_memo_cells(
                &mut rt.heap,
                &eng.code,
                &BTreeSet::new(),
                &BTreeSet::from([s1]),
                &|_, _, _| Ok(OwnedWord::int(0)),
                &mut rep_e
            )
            .is_err()
    );
    Ok(())
}

#[test]
fn fail_closed_guards_cover_osr_and_policy_b_release_errors() -> UnitRes {
    let base = LivePatchCap::new(PortCaps::stdio(), true);
    let (mut rt, mut other_rt) = (RtContext::default(), RtContext::default());
    let mut eng = LivePatchEngine::new();
    let s1 = eng.code.live_add_fn(&base, make_idem_spec("f1", b"v1"))?;
    let ep = eng.code.get(s1).ok_or("slot")?.epoch;
    let sk = compute_body_alpha_hash(b"sk");
    let ef = compute_body_alpha_hash(b"ef");
    let (eo, ei) = Default::default();
    let mut rep = LivePatchReport::new(
        ChangeCheckpoint::BodyOnlyCutoff,
        RecoveryTier::Tier0ZeroRewind,
    );
    let mut f_osr = make_idem_frame(s1, ep, vec![]);
    f_osr.live_locals.insert(
        "obs".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Str,
            slice_hash: sk,
            value: other_rt
                .heap
                .alloc_rope_str_owned("foreign-heap-rope-obs")?,
        },
    );
    let om = BTreeMap::from([(
        s1,
        OsrTargetSpec {
            new_pc: 2,
            region_skeleton_hash: sk,
            prefix_effects_hash: ef,
            required_locals: BTreeMap::new(),
            expected_handles: BTreeSet::new(),
        },
    )]);
    let mut st_osr = LiveStackSnapshot {
        frames: vec![f_osr],
        ..LiveStackSnapshot::default()
    };
    let ctx_osr = RecoveryContext {
        changed_slots: &BTreeSet::from([s1]),
        stale_closures: &BTreeSet::new(),
        incompatible_schemas: &BTreeSet::new(),
        osr_targets: &om,
        preserved_idempotent_writes: &ei,
        replay_log: &[],
        policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        wind_forward: None,
        osr_init: None,
    };
    assert!(
        recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st_osr, &ctx_osr, &mut rep).is_err()
    );

    let mut f_pop = make_idem_frame(s1, ep, vec![]);
    f_pop.entry_args.push(
        other_rt
            .heap
            .alloc_rope_str_owned("foreign-heap-rope-pop")?,
    );
    let mut st_t2 = LiveStackSnapshot {
        frames: vec![make_idem_frame(s1, ep, vec![]), f_pop],
        ..LiveStackSnapshot::default()
    };
    let ctx_t2 = RecoveryContext {
        osr_targets: &eo,
        ..ctx_osr
    };
    assert!(
        recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st_t2, &ctx_t2, &mut rep).is_err()
    );

    let cp = super::WaveCheckpoint {
        wave_epoch: 1,
        port_log_cursor: 0,
        prior_committed_outputs: 1,
    };
    let mut f_b0 = make_idem_frame(s1, ep, vec![]);
    f_b0.has_committed_external_write = true;
    let mut f_b1 = make_idem_frame(s1, ep, vec![]);
    f_b1.entry_args.push(
        other_rt
            .heap
            .alloc_rope_str_owned("foreign-heap-rope-bpop")?,
    );
    let mut st_b1 = LiveStackSnapshot {
        frames: vec![f_b0, f_b1],
        ..LiveStackSnapshot::default()
    };
    let mem_host = zed_rt::MemoryPortHost::new(PortCaps::deny_all());
    let sandbox = super::SandboxedReplayHost::from_memory_host(&mem_host);
    let ctx_b = RecoveryContext {
        osr_targets: &eo,
        policy: IrreversibleEffectPolicy::ReplayFromWaveCheckpoint,
        wave_checkpoint: Some(&cp),
        policy_b_sandbox: Some(&sandbox),
        ..ctx_osr
    };
    assert!(
        recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st_b1, &ctx_b, &mut rep).is_err()
    );
    let mut f_b_loc = make_idem_frame(s1, ep, vec![]);
    f_b_loc.has_committed_external_write = true;
    f_b_loc.live_locals.insert(
        "bl".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Str,
            slice_hash: sk,
            value: other_rt.heap.alloc_rope_str_owned("foreign-heap-rope-bl")?,
        },
    );
    let mut st_b2 = LiveStackSnapshot {
        frames: vec![f_b_loc],
        ..LiveStackSnapshot::default()
    };
    assert!(
        recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st_b2, &ctx_b, &mut rep).is_err()
    );
    // Tombstoned slot fails closed out of Tier-1 OSR & Tier-2 (defers to Tier-3 Policy A), and Policy B returns FunctionRemoved.
    let _ = eng.code.live_remove_fn(&base, s1)?;
    let mut st_osr_rem = LiveStackSnapshot {
        frames: vec![make_idem_frame(s1, ep, vec![])],
        ..LiveStackSnapshot::default()
    };
    assert_eq!(
        recover_paused_stack(
            &mut rt.heap,
            &mut eng.code,
            &mut st_osr_rem,
            &ctx_osr,
            &mut rep
        )?,
        RecoveryTier::Tier3DeferToBoundary
    );
    let mut f_b_rem = make_idem_frame(s1, ep, vec![]);
    f_b_rem.has_committed_external_write = true;
    let mut st_b_rem = LiveStackSnapshot {
        frames: vec![f_b_rem],
        ..LiveStackSnapshot::default()
    };
    assert!(matches!(
        recover_paused_stack(&mut rt.heap, &mut eng.code, &mut st_b_rem, &ctx_b, &mut rep),
        Err(LivePatchError::FunctionRemoved(id)) if id == s1
    ));
    Ok(())
}
