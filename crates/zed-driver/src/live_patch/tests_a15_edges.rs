//! Edge-case coverage and unit regression tests for `zed_driver::live_patch`
//! (`digest`, `diff`, `migrate`, `reconcile`, `reconcile_handles`, `recovery`, `txn`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_proc::ProcGrant;
use zed_rt::{OwnedWord, PortCaps, RtContext};

use super::reconcile::{LiveClosure, MemoCell, ValuePartition};
use super::txn::{PatchUndo, RecordPreImage};
use super::{
    ChangeCheckpoint, CodeTier, FieldTypeTag, FnPatchSpec, FnSlotId, HandleId,
    IrreversibleEffectPolicy, LiveFrame, LivePatchCap, LivePatchEngine, LivePatchError,
    LivePatchReport, LiveRecordValue, LiveStackSnapshot, MigrateOutcome, OsrLocalSpec,
    OsrTargetSpec, PatchRequest, PreservedIdempotentWrites, RecoveryTier, RetainedHandleEntry,
    SchemaFieldSpec, SchemaMigratePlan, ValId, compute_body_alpha_hash, compute_sig_hash,
    compute_word_digest,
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

fn mk_osr_frame(fn_slot: FnSlotId, pinned_epoch: super::Epoch) -> LiveFrame {
    LiveFrame {
        fn_slot,
        fn_alpha_hash: compute_body_alpha_hash(b"v1"),
        pinned_epoch,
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

fn mk_osr_fail_target(d1: zed_hash::Digest) -> OsrTargetSpec {
    OsrTargetSpec {
        new_pc: 10,
        region_skeleton_hash: compute_body_alpha_hash(b"sk"),
        prefix_effects_hash: compute_body_alpha_hash(b"ef"),
        required_locals: BTreeMap::from([
            (
                "a_first".to_owned(),
                OsrLocalSpec::NewPure {
                    ty: FieldTypeTag::Int,
                    init_val: 1,
                    slice_hash: d1,
                },
            ),
            (
                "b_fail".to_owned(),
                OsrLocalSpec::NewPure {
                    ty: FieldTypeTag::Int,
                    init_val: 2,
                    slice_hash: d1,
                },
            ),
        ]),
        expected_handles: BTreeSet::new(),
    }
}

#[test]
fn a15_p1_8_osr_init_partial_failure_releases_staged_words() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s2 = eng
        .code
        .live_add_fn(&cap, pure_spec("foo", "->int", b"v1", vec![]))?;
    let ep2 = eng.code.get(s2).ok_or("s2")?.epoch;
    let d1 = compute_body_alpha_hash(b"cap1");
    let mut stack = LiveStackSnapshot {
        frames: vec![mk_osr_frame(s2, ep2)],
        ..LiveStackSnapshot::default()
    };
    let osr_map = BTreeMap::from([(s2, mk_osr_fail_target(d1))]);
    let (ec, eh, ei) = (
        BTreeMap::new(),
        BTreeMap::new(),
        PreservedIdempotentWrites::default(),
    );
    let edits = [(s2, pure_spec("foo", "->int", b"v2_fail", vec![]))];
    let req = PatchRequest {
        cap: &cap,
        edits: &edits,
        removed_slots: &[],
        schema_migrations: &[],
        new_capture_layouts: &ec,
        new_handle_descriptors: &eh,
        osr_targets: &osr_map,
        preserved_idempotent_writes: &ei,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        wind_forward: None,
        osr_init: Some(&|_, name, _, h| {
            if name == "a_first" {
                h.alloc_rope_str_owned("ok")
                    .map_err(|e| LivePatchError::HeapError(e.to_string()))
            } else {
                Err(LivePatchError::HeapError("init_fail".to_owned()))
            }
        }),
        speculative_groups: &[],
    };
    assert!(matches!(
        eng.apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
            &req,
            &|_, s| Some(s.alpha_hash),
            &|_, _, _| Ok(OwnedWord::int(0))
        ),
        Err(LivePatchError::HeapError(_))
    ));
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_digest_all_heap_tags_and_sig_hash_grants() -> UnitRes {
    let mut caps = PortCaps::stdio().with_clock(true).with_log(true);
    caps.read_paths.insert("/tmp/a".to_owned());
    caps.write_paths.insert("/tmp/b".to_owned());
    caps.net_connect.insert(NetGrant::new(
        HostPattern::exact_host("example.com")?,
        PortRange::new(443, 443)?,
    ));
    caps.net_listen.insert(NetGrant::new(
        HostPattern::exact_host("127.0.0.1")?,
        PortRange::new(8080, 8081)?,
    ));
    caps.proc_spawn
        .insert(ProcGrant::new("/usr/bin/env")?.allow_env("PATH")?);
    caps.env_vars.insert("HOME".to_owned());
    assert_ne!(
        compute_sig_hash("->int", true, true, &caps),
        compute_sig_hash("->int", false, false, &PortCaps::deny_all())
    );

    let mut rt = RtContext::default();
    let (i1, i2) = (OwnedWord::int(7), OwnedWord::int(9));
    let words = vec![
        rt.heap.alloc_rope_str_owned("hello-heap-digest-rope")?,
        rt.heap.alloc_bytes_owned(b"abc")?,
        rt.heap.alloc_bigint_owned(1, &[42, 99])?,
        rt.heap.alloc_range_owned(0, 10, 1, false)?,
        rt.heap.alloc_atom_payload_owned(3, &i1)?,
        rt.heap.alloc_tuple_owned(&[&i1, &i2])?,
        rt.heap.alloc_array_owned(&[&i1, &i2])?,
        rt.heap.alloc_pvec_owned(&[&i1, &i2])?,
        rt.heap.alloc_pset_owned(&[&i1, &i2])?,
        rt.heap.alloc_pmap_owned(&[(&i1, &i2)])?,
        rt.heap.alloc_record_owned(&[(1, &i1), (2, &i2)])?,
        rt.heap.alloc_closure_owned(0x1234, 1, &[&i1])?,
    ];
    let mut digests = BTreeSet::new();
    for w in &words {
        digests.insert(compute_word_digest(&rt.heap, w)?);
    }
    assert_eq!(digests.len(), words.len());
    let c_same = rt.heap.alloc_closure_owned(0x1234, 1, &[&i1])?;
    let c_cap2 = rt.heap.alloc_closure_owned(0x1234, 1, &[&i2])?;
    let c_code2 = rt.heap.alloc_closure_owned(0x5678, 1, &[&i1])?;
    let c_ar2 = rt.heap.alloc_closure_owned(0x1234, 2, &[&i1])?;
    assert_eq!(
        compute_word_digest(&rt.heap, &words[11])?,
        compute_word_digest(&rt.heap, &c_same)?
    );
    for diff_c in [&c_cap2, &c_code2, &c_ar2] {
        assert_ne!(
            compute_word_digest(&rt.heap, &words[11])?,
            compute_word_digest(&rt.heap, diff_c)?
        );
    }
    let other_rt = RtContext::default();
    assert!(compute_word_digest(&other_rt.heap, &words[0]).is_err());
    for w in words.into_iter().chain([c_same, c_cap2, c_code2, c_ar2]) {
        rt.heap.release(w)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_diff_rollback_edges() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("leaf", "->int", b"v1", vec![]))?;
    let s2 = eng
        .code
        .live_add_fn(&cap, pure_spec("c1", "->int", b"c1", vec![s1]))?;
    let _s3 = eng
        .code
        .live_add_fn(&cap, pure_spec("c2", "->int", b"c2", vec![s1, s2]))?;
    let sig_edit = pure_spec("leaf", "->str", b"v2", vec![]);
    assert!(matches!(
        eng.code
            .apply_reactive_specs(&cap, &[(s1, sig_edit)], &|_, _| Some(
                zed_hash::Digest::ZERO
            )),
        Err(LivePatchError::InvalidZir { .. })
    ));
    Ok(())
}

#[test]
fn a15_migrate_incompatible_dup_and_drop() -> UnitRes {
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let rec_id = eng.values.insert_record(LiveRecordValue {
        schema_id: 1,
        fields: BTreeMap::from([("a".to_owned(), (FieldTypeTag::Int, OwnedWord::int(5)))]),
    });
    let mut rep =
        LivePatchReport::new(ChangeCheckpoint::AlphaCutoff, RecoveryTier::Tier0ZeroRewind);
    let empty_plan = SchemaMigratePlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: vec![],
    };
    assert!(
        eng.values
            .migrate_record(&mut rt.heap, ValId(999), &empty_plan, &mut rep)
            .is_err()
    );
    let bad_def = SchemaMigratePlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: vec![SchemaFieldSpec {
            name: "s".to_owned(),
            ty: FieldTypeTag::Str,
            default_int: Some(1),
        }],
    };
    assert!(matches!(
        eng.values
            .migrate_record(&mut rt.heap, rec_id, &bad_def, &mut rep)?,
        MigrateOutcome::Incompatible { .. }
    ));
    let dup_plan = SchemaMigratePlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: vec![
            SchemaFieldSpec {
                name: "a".to_owned(),
                ty: FieldTypeTag::Int,
                default_int: None,
            },
            SchemaFieldSpec {
                name: "a".to_owned(),
                ty: FieldTypeTag::Int,
                default_int: None,
            },
        ],
    };
    assert!(matches!(
        eng.values
            .migrate_record(&mut rt.heap, rec_id, &dup_plan, &mut rep)?,
        MigrateOutcome::Incompatible { .. }
    ));
    let drop_plan = SchemaMigratePlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: vec![SchemaFieldSpec {
            name: "b".to_owned(),
            ty: FieldTypeTag::Int,
            default_int: Some(9),
        }],
    };
    assert!(matches!(
        eng.values
            .migrate_record(&mut rt.heap, rec_id, &drop_plan, &mut rep)?,
        MigrateOutcome::Migrated {
            fields_dropped: 1,
            fields_added: 1,
            ..
        }
    ));
    eng.values.clear_all(&mut rt.heap)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_direct_reconcile_cells_closures_handles_and_clear() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("leaf", "->int", b"v1", vec![]))?;
    let s2 = eng
        .code
        .live_add_fn(&cap, pure_spec("c1", "->int", b"c1", vec![s1]))?;
    let a1 = eng.code.get(s1).ok_or("s1")?.alpha_hash;
    let d1 = compute_body_alpha_hash(b"d1");
    let w_rm = rt.heap.alloc_rope_str_owned("rm")?;
    let _ = eng.values.insert_memo_cell(&rt.heap, s2, a1, d1, w_rm)?;
    let _ = eng.values.insert_closure(
        s2,
        eng.code.get(s2).ok_or("s2")?.sig_hash,
        d1,
        vec![rt.heap.alloc_rope_str_owned("cl")?],
    );
    let _ = eng.values.insert_closure(
        s1,
        eng.code.get(s1).ok_or("s1")?.sig_hash,
        d1,
        vec![rt.heap.alloc_rope_str_owned("keep")?],
    );
    let _ = eng.values.insert_closure(
        s1,
        compute_body_alpha_hash(b"bad"),
        d1,
        vec![rt.heap.alloc_rope_str_owned("drop")?],
    );
    eng.values.insert_handle(RetainedHandleEntry {
        handle_id: HandleId(20),
        owner_slot: s2,
        descriptor_digest: d1,
        diffable: false,
        active: true,
    });
    let mut rep =
        LivePatchReport::new(ChangeCheckpoint::AlphaCutoff, RecoveryTier::Tier0ZeroRewind);
    let (rem, chg) = (BTreeSet::from([s2]), BTreeSet::from([s1, s2]));
    eng.values.reconcile_memo_cells(
        &mut rt.heap,
        &eng.code,
        &chg,
        &rem,
        &|_, _, _| Ok(OwnedWord::int(0)),
        &mut rep,
    )?;
    let _ = eng.values.reconcile_closures(
        &mut rt.heap,
        &eng.code,
        &chg,
        &rem,
        &BTreeMap::new(),
        &mut rep,
    )?;
    eng.values
        .reconcile_handles(&BTreeSet::new(), &rem, &BTreeMap::new(), &mut rep);
    eng.values.clear_all(&mut rt.heap)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_txn_undo_commit_error_propagation() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut other = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("u1", "->int", b"v1", vec![]))?;
    let d1 = compute_body_alpha_hash(b"d1");
    let mut uc = PatchUndo::new(&eng.code);
    uc.updated_cells.push((
        ValId(1),
        other.heap.alloc_rope_str_owned("foreign-heap-rope-f1")?,
        d1,
        ValuePartition::Clean,
        d1,
    ));
    uc.removed_cells.push(MemoCell {
        val_id: ValId(2),
        producer: s1,
        producer_alpha: d1,
        args_digest: d1,
        val_digest: d1,
        value: other.heap.alloc_rope_str_owned("foreign-heap-rope-f2")?,
        partition: ValuePartition::Clean,
        dependents: vec![],
    });
    uc.migrated_records.push(RecordPreImage {
        val_id: ValId(3),
        old_schema_id: 1,
        surviving_old_types: vec![],
        dropped_fields: vec![(
            "x".to_owned(),
            (
                FieldTypeTag::Str,
                other.heap.alloc_rope_str_owned("foreign-heap-rope-f3")?,
            ),
        )],
        added_field_names: vec![],
    });
    uc.removed_closures.push(LiveClosure {
        id: 0,
        fn_slot: s1,
        sig_hash: d1,
        capture_layout_hash: d1,
        env_words: vec![other.heap.alloc_rope_str_owned("foreign-heap-rope-f4")?],
        active: true,
    });
    assert!(uc.commit(&mut rt.heap).is_err());
    Ok(())
}

#[test]
fn a15_txn_undo_rollback_error_propagation() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut other = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("u1", "->int", b"v1", vec![]))?;
    let d1 = compute_body_alpha_hash(b"d1");
    let mut ur = PatchUndo::new(&eng.code);
    ur.record_added_slot(s1, "u1".to_owned());
    let cid = eng
        .values
        .insert_memo_cell(&rt.heap, s1, d1, d1, OwnedWord::int(1))?;
    let rid = eng.values.insert_record(LiveRecordValue {
        schema_id: 2,
        fields: BTreeMap::from([(
            "new_f".to_owned(),
            (
                FieldTypeTag::Str,
                other.heap.alloc_rope_str_owned("foreign-heap-rope-f5")?,
            ),
        )]),
    });
    ur.updated_cells
        .push((cid, OwnedWord::int(0), d1, ValuePartition::Clean, d1));
    if let Some(c) = eng.values.cells.get_mut(&cid) {
        c.value = other.heap.alloc_rope_str_owned("foreign-heap-rope-f6")?;
    }
    ur.migrated_records.push(RecordPreImage {
        val_id: rid,
        old_schema_id: 1,
        surviving_old_types: vec![],
        dropped_fields: vec![],
        added_field_names: vec!["new_f".to_owned()],
    });
    ur.updated_cells
        .push((ValId(999), OwnedWord::int(0), d1, ValuePartition::Clean, d1));
    ur.meta_cells.push((ValId(999), ValuePartition::Clean, d1));
    ur.migrated_records.push(RecordPreImage {
        val_id: ValId(999),
        old_schema_id: 1,
        surviving_old_types: vec![],
        dropped_fields: vec![],
        added_field_names: vec![],
    });
    ur.handle_pre.push((HandleId(999), true, d1));
    assert!(
        ur.rollback(&mut eng.code, &mut eng.values, &mut rt.heap)
            .is_err()
    );
    assert!(eng.code.slot_by_name("u1").is_none());

    // Exercise all `is_deny_all_caps` clauses with an env-only effectful spec!
    let mut env_caps = PortCaps::deny_all();
    env_caps.env_vars.insert("ZED_MODE".to_owned());
    let mut env_spec = pure_spec("env_fn", "->int", b"e1", vec![]);
    env_spec.reads_external = true;
    env_spec.required_caps = env_caps.clone();
    let env_cap = LivePatchCap::new(env_caps, true);
    let _ = eng.code.live_add_fn(&env_cap, env_spec)?;
    Ok(())
}

#[test]
fn a15_tier2_uncommitted_txn_rollback_on_entry_and_popped_frames() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("t2fn", "->int", b"v1", vec![]))?;
    let ep1 = eng.code.get(s1).ok_or("s1")?.epoch;
    let mut f0 = mk_osr_frame(s1, ep1);
    f0.has_uncommitted_txn = true;
    let mut f1 = mk_osr_frame(s1, ep1);
    f1.has_uncommitted_txn = true;
    let mut stack = LiveStackSnapshot {
        frames: vec![f0, f1],
        ..LiveStackSnapshot::default()
    };
    let (ec, eh, eo, ei) = Default::default();
    let edits = [(s1, pure_spec("t2fn", "->int", b"v2", vec![]))];
    let req = PatchRequest {
        cap: &cap,
        edits: &edits,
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
    let rep = eng.apply_patch_transaction(
        &mut rt.heap,
        &mut stack,
        &req,
        &|_, s| Some(s.alpha_hash),
        &|_, _, _| Ok(OwnedWord::int(0)),
    )?;
    assert_eq!(rep.selected_tier, RecoveryTier::Tier2PureRewindReplay);
    assert_eq!(stack.rolled_back_txns, 2);
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_txn_undo_rollback_full_restoration() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("r1", "->int", b"v1", vec![]))?;
    let d1 = compute_body_alpha_hash(b"d1");
    let d2 = compute_body_alpha_hash(b"d2");
    let cid = eng
        .values
        .insert_memo_cell(&rt.heap, s1, d1, d1, OwnedWord::int(5))?;
    let rid = eng.values.insert_record(LiveRecordValue {
        schema_id: 2,
        fields: BTreeMap::from([
            ("keep".to_owned(), (FieldTypeTag::Any, OwnedWord::int(1))),
            ("added".to_owned(), (FieldTypeTag::Int, OwnedWord::int(9))),
        ]),
    });
    eng.values.insert_handle(RetainedHandleEntry {
        handle_id: HandleId(77),
        owner_slot: s1,
        descriptor_digest: d2,
        diffable: false,
        active: false,
    });
    let mut ur = PatchUndo::new(&eng.code);
    ur.record_slot(&eng.code, s1);
    ur.record_removed_name("gone".to_owned(), s1);
    ur.meta_cells.push((cid, ValuePartition::Clean, d1));
    ur.removed_cells.push(MemoCell {
        val_id: ValId(88),
        producer: s1,
        producer_alpha: d1,
        args_digest: d1,
        val_digest: d1,
        value: OwnedWord::int(88),
        partition: ValuePartition::Clean,
        dependents: vec![],
    });
    ur.removed_by_producer.push((s1, vec![cid, ValId(88)]));
    ur.migrated_records.push(RecordPreImage {
        val_id: rid,
        old_schema_id: 1,
        surviving_old_types: vec![
            ("keep".to_owned(), FieldTypeTag::Int),
            ("missing_field".to_owned(), FieldTypeTag::Int),
        ],
        dropped_fields: vec![("old_f".to_owned(), (FieldTypeTag::Int, OwnedWord::int(3)))],
        added_field_names: vec!["added".to_owned()],
    });
    ur.removed_closures.push(LiveClosure {
        id: 42,
        fn_slot: s1,
        sig_hash: d1,
        capture_layout_hash: d1,
        env_words: vec![OwnedWord::int(4)],
        active: true,
    });
    ur.removed_handles_by_slot.push((s1, vec![HandleId(77)]));
    ur.handle_pre.push((HandleId(77), true, d1));
    ur.rollback(&mut eng.code, &mut eng.values, &mut rt.heap)?;
    assert_eq!(eng.code.slot_by_name("gone"), Some(s1));
    assert!(eng.values.has_record(rid));
    eng.values.clear_all(&mut rt.heap)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn a15_txn_preflight_denials_and_conflicts() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let no_splice = LivePatchCap::new(PortCaps::stdio(), false);
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let s1 = eng
        .code
        .live_add_fn(&cap, pure_spec("pf1", "->int", b"v1", vec![]))?;
    let mut stack = LiveStackSnapshot::default();
    let (ec, eh, eo, ei) = Default::default();
    let rem = [s1];
    let edits = [(s1, pure_spec("pf1", "->int", b"v2", vec![]))];
    let bad_mig = [(
        ValId(999),
        SchemaMigratePlan {
            old_schema_id: 1,
            new_schema_id: 2,
            target_fields: vec![],
        },
    )];
    let mut req = PatchRequest {
        cap: &no_splice,
        edits: &[],
        removed_slots: &rem,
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
    let run = |e: &mut LivePatchEngine,
               h: &mut zed_rt::RtHeap,
               st: &mut LiveStackSnapshot,
               r: &PatchRequest<'_>| {
        e.apply_patch_transaction(h, st, r, &|_, s| Some(s.alpha_hash), &|_, _, _| {
            Ok(OwnedWord::int(0))
        })
    };
    assert!(matches!(
        run(&mut eng, &mut rt.heap, &mut stack, &req),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    req.cap = &cap;
    req.edits = &edits;
    assert!(matches!(
        run(&mut eng, &mut rt.heap, &mut stack, &req),
        Err(LivePatchError::IntegrityViolation { .. })
    ));
    req.edits = &[];
    req.removed_slots = &[];
    req.schema_migrations = &bad_mig;
    assert!(matches!(
        run(&mut eng, &mut rt.heap, &mut stack, &req),
        Err(LivePatchError::IncompatibleMigration { .. })
    ));
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
