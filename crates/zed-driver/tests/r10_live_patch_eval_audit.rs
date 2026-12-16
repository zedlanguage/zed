//! Adversarial transactional soundness and capability regression suite covering
//! `live_patch` and `live_eval`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_driver::SyntaxMode;
use zed_driver::live_patch::{
    ChangeCheckpoint, CodeTier, Epoch, FieldTypeTag, FnPatchSpec, FnSlotId,
    IrreversibleEffectPolicy, LiveFrame, LivePatchCap, LivePatchEngine, LivePatchError,
    LiveSourcePatchOptions, LiveStackSnapshot, LocalBinding, OsrLocalSpec, OsrTargetSpec,
    PreservedIdempotentWrites, RecoveryTier,
};
use zed_hash::Digest;
use zed_rt::{DEFAULT_STACK_LIMIT, PortCaps, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_frame(
    slot: FnSlotId,
    alpha: Digest,
    epoch: Epoch,
    locals: BTreeMap<String, LocalBinding>,
) -> LiveFrame {
    LiveFrame {
        fn_slot: slot,
        fn_alpha_hash: alpha,
        pinned_epoch: epoch,
        zir_pc: 0,
        region_skeleton_hash: Digest::from_bytes([7; 32]),
        prefix_effects_hash: Digest::ZERO,
        entry_args: Vec::new(),
        live_locals: locals,
        must_consume_handles: BTreeSet::new(),
        has_committed_external_write: false,
        committed_external_writes: Vec::new(),
        has_uncommitted_txn: false,
        port_log_cursor: 0,
        wave_epoch: 0,
        active_closures: BTreeSet::new(),
        incompatible_schemas: BTreeSet::new(),
    }
}

fn mk_stack(frames: Vec<LiveFrame>) -> LiveStackSnapshot {
    LiveStackSnapshot {
        frames,
        port_log_cursor: 0,
        deferred_epochs: Vec::new(),
        rolled_back_txns: 0,
    }
}

fn mk_osr_target(new_pc: u32, required_locals: BTreeMap<String, OsrLocalSpec>) -> OsrTargetSpec {
    OsrTargetSpec {
        new_pc,
        region_skeleton_hash: Digest::from_bytes([7; 32]),
        prefix_effects_hash: Digest::ZERO,
        required_locals,
        expected_handles: BTreeSet::new(),
    }
}

#[test]
fn t01_live_patch_pmu_caps_and_cross_unit_sig_change_fail_closed() -> TestRes {
    let deny_cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let mut pmu_caps = PortCaps::deny_all();
    pmu_caps.pmu = true;
    assert!(!deny_cap.contains_caps(&pmu_caps));

    let pmu_cap = LivePatchCap::new(pmu_caps.clone(), true);
    assert!(pmu_cap.contains_caps(&pmu_caps));

    let mut eng = LivePatchEngine::new();
    let spec = FnPatchSpec {
        name: "read_pmu".to_owned(),
        sig_hash: Digest::from_bytes([1; 32]),
        alpha_hash: Digest::from_bytes([2; 32]),
        verified_zir_digest: Digest::from_bytes([2; 32]),
        tier: CodeTier::NativeCodePage,
        required_caps: pmu_caps,
        reads_external: true,
        writes_external: false,
        code_bytes: 32,
        callees: Vec::new(),
    };
    assert!(eng.code.live_add_fn(&deny_cap, spec.clone()).is_err());
    assert!(eng.code.live_add_fn(&pmu_cap, spec).is_ok());

    let mut eng2 = LivePatchEngine::new();
    let cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let s_a = eng2.register_zed_source_with_mode(
        &cap,
        "unit_a.zed",
        "f(x: int) -> int = x + 1;\n",
        SyntaxMode::DotAssign,
    )?;
    eng2.code.live_add_fn(
        &cap,
        FnPatchSpec {
            name: "cross_caller".to_owned(),
            sig_hash: Digest::from_bytes([3; 32]),
            alpha_hash: Digest::from_bytes([4; 32]),
            verified_zir_digest: Digest::from_bytes([4; 32]),
            tier: CodeTier::NativeCodePage,
            required_caps: PortCaps::deny_all(),
            reads_external: false,
            writes_external: false,
            code_bytes: 32,
            callees: vec![s_a[0]],
        },
    )?;
    let res = eng2.apply_zed_source_edit_with_mode(
        &cap,
        "unit_a.zed",
        "f(x: int, y: int) -> int = x + y;\n",
        SyntaxMode::DotAssign,
    );
    assert!(
        matches!(res, Err(LivePatchError::IntegrityViolation { .. })),
        "expected cross-unit IntegrityViolation, got {res:?}"
    );
    Ok(())
}

#[test]
fn t02_live_patch_rollback_zombie_unit_slots_implicit_del_and_tier1_atomicity() -> TestRes {
    let cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let empty_cap_layouts = BTreeMap::new();
    let empty_handles = BTreeMap::new();
    let empty_preserved = PreservedIdempotentWrites::new();
    let empty_memo = BTreeMap::new();
    let empty_osr = BTreeMap::new();
    let empty_osr_src = BTreeMap::new();

    // 1 & 2. Aborted patch adding `bar` calling `foo` leaves zero zombie slots & rolls back unit_slots.
    let mut eng = LivePatchEngine::new();
    let slots = eng.register_zed_source_with_mode(
        &cap,
        "u.zed",
        "foo(x: int) -> int = x + 1;\n",
        SyntaxMode::DotAssign,
    )?;
    let s_foo = slots[0];
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut stack = mk_stack(vec![mk_frame(
        s_foo,
        eng.code.get(s_foo).ok_or("missing foo")?.alpha_hash,
        eng.code.get(s_foo).ok_or("missing foo")?.epoch,
        BTreeMap::new(),
    )]);
    let mut bad_osr_src = BTreeMap::new();
    bad_osr_src.insert((s_foo, "z".to_owned()), "syntax error !!!".to_owned());
    let mut req_locals = BTreeMap::new();
    req_locals.insert(
        "z".to_owned(),
        OsrLocalSpec::NewPure {
            ty: FieldTypeTag::Int,
            slice_hash: Digest::from_bytes([9; 32]),
            init_val: 0,
        },
    );
    let mut osr_targets = BTreeMap::new();
    osr_targets.insert(s_foo, mk_osr_target(1, req_locals));
    let opts = LiveSourcePatchOptions {
        mode: SyntaxMode::DotAssign,
        removed_names: &[],
        schema_migrations: &[],
        new_capture_layouts: &empty_cap_layouts,
        new_handle_descriptors: &empty_handles,
        osr_targets: &osr_targets,
        osr_init_sources: &bad_osr_src,
        osr_resume_locals: &[],
        preserved_idempotent_writes: &empty_preserved,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        speculative_groups: &[],
        memo_eval_args: &empty_memo,
        resume_slot: None,
        resume_record_id: None,
        resume_args: &[],
    };
    assert!(
        eng.apply_source_patch_and_resume(
            &mut rt,
            &mut stack,
            &cap,
            "u.zed",
            "foo(x: int) -> int = x + 2;\nbar(x: int) -> int = foo(x);\n",
            &opts,
        )
        .is_err()
    );
    assert_eq!(eng.code.len(), 1);
    assert!(eng.code.slot_by_name("bar").is_none());
    let ok = eng.apply_zed_source_edit_with_mode(
        &cap,
        "u.zed",
        "foo(x: int) -> int = x + 3;\n",
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(ok.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);

    // 3. Implicitly deleting `foo` while paused inside `foo` must NOT pick Tier0ZeroRewind.
    let mut stack_del = mk_stack(vec![mk_frame(
        s_foo,
        eng.code.get(s_foo).ok_or("missing foo")?.alpha_hash,
        eng.code.get(s_foo).ok_or("missing foo")?.epoch,
        BTreeMap::new(),
    )]);
    let del_opts = LiveSourcePatchOptions {
        osr_targets: &empty_osr,
        osr_init_sources: &empty_osr_src,
        ..opts
    };
    let del_out = eng.apply_source_patch_and_resume(
        &mut rt,
        &mut stack_del,
        &cap,
        "u.zed",
        "other(x: int) -> int = x;\n",
        &del_opts,
    )?;
    assert_ne!(del_out.report.selected_tier, RecoveryTier::Tier0ZeroRewind);
    assert!(!stack_del.deferred_epochs.is_empty());

    // 4. Two-frame Tier 1 OSR atomicity when frame1's osr_init fails.
    let mut eng3 = LivePatchEngine::new();
    let s3 = eng3.register_zed_source_with_mode(
        &cap,
        "t1.zed",
        "f0(x: int) -> int = x + 1;\nf1(x: int) -> int = x + 2;\n",
        SyntaxMode::DotAssign,
    )?;
    let (sf0, sf1) = (s3[0], s3[1]);
    let mut rt3 = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut f0_locals = BTreeMap::new();
    f0_locals.insert(
        "dropped".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Str,
            slice_hash: Digest::from_bytes([3; 32]),
            value: rt3.heap.alloc_rope_str_owned("keep_me")?,
        },
    );
    let f0_orig_alpha = eng3.code.get(sf0).ok_or("missing f0")?.alpha_hash;
    let f0_orig_epoch = eng3.code.get(sf0).ok_or("missing f0")?.epoch;
    let mut st3 = mk_stack(vec![
        mk_frame(sf0, f0_orig_alpha, f0_orig_epoch, f0_locals),
        mk_frame(
            sf1,
            eng3.code.get(sf1).ok_or("missing f1")?.alpha_hash,
            eng3.code.get(sf1).ok_or("missing f1")?.epoch,
            BTreeMap::new(),
        ),
    ]);
    let mut osr3 = BTreeMap::new();
    osr3.insert(sf0, mk_osr_target(7, BTreeMap::new()));
    let mut f1_req = BTreeMap::new();
    f1_req.insert(
        "bad".to_owned(),
        OsrLocalSpec::NewPure {
            ty: FieldTypeTag::Int,
            slice_hash: Digest::from_bytes([4; 32]),
            init_val: 0,
        },
    );
    osr3.insert(sf1, mk_osr_target(9, f1_req));
    let mut bad_f1 = BTreeMap::new();
    bad_f1.insert((sf1, "bad".to_owned()), "not valid zed !!!".to_owned());
    let opts3 = LiveSourcePatchOptions {
        osr_targets: &osr3,
        osr_init_sources: &bad_f1,
        ..opts
    };
    assert!(
        eng3.apply_source_patch_and_resume(
            &mut rt3,
            &mut st3,
            &cap,
            "t1.zed",
            "f0(x: int) -> int = x + 10;\nf1(x: int) -> int = x + 20;\n",
            &opts3,
        )
        .is_err()
    );
    assert_eq!(st3.frames[0].zir_pc, 0);
    assert_eq!(st3.frames[0].fn_alpha_hash, f0_orig_alpha);
    assert_eq!(st3.frames[0].pinned_epoch, f0_orig_epoch);
    assert!(st3.frames[0].live_locals.contains_key("dropped"));
    st3.clear_all(&mut rt3.heap)?;
    assert_eq!(rt3.heap.live_objects(), 0);
    Ok(())
}

fn mk_spec(name: &str, sig: u8, alpha: u8, callees: Vec<FnSlotId>) -> FnPatchSpec {
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash: Digest::from_bytes([sig; 32]),
        alpha_hash: Digest::from_bytes([alpha; 32]),
        verified_zir_digest: Digest::from_bytes([alpha; 32]),
        tier: CodeTier::NativeCodePage,
        required_caps: PortCaps::deny_all(),
        reads_external: false,
        writes_external: false,
        code_bytes: 32,
        callees,
    }
}

#[test]
fn t03_tier1_osr_missing_init_callback_and_diff_alpha_cutoff() -> TestRes {
    let mut engine = LivePatchEngine::new();
    let cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let spec_f = mk_spec("f", 11, 12, Vec::new());
    let slot = engine.code.live_add_fn(&cap, spec_f.clone())?;
    let plan = engine
        .code
        .apply_reactive_specs(&cap, &[(slot, spec_f.clone())], &|_, _| None)?;
    assert_eq!(plan.checkpoint, ChangeCheckpoint::AlphaCutoff);
    assert_eq!(plan.alpha_cutoff, vec![slot]);

    let _caller = engine
        .code
        .live_add_fn(&cap, mk_spec("caller", 21, 22, vec![slot]))?;
    let fail_recheck = |_id: FnSlotId, _s: &zed_driver::live_patch::LiveFnSlot| Some(Digest::ZERO);
    let err = engine
        .code
        .apply_reactive_specs(
            &cap,
            &[(slot, mk_spec("f", 99, 98, Vec::new()))],
            &fail_recheck,
        )
        .err()
        .ok_or("expected InvalidZir")?;
    assert!(matches!(err, LivePatchError::InvalidZir { .. }), "{err:?}");

    let _ = engine.code.apply_reactive_specs(
        &cap,
        &[(slot, mk_spec("f", 11, 13, Vec::new()))],
        &|_, _| None,
    )?;
    let mut stack = mk_stack(vec![mk_frame(
        slot,
        Digest::from_bytes([12; 32]),
        Epoch(1),
        BTreeMap::new(),
    )]);
    let mut req_locals = BTreeMap::new();
    req_locals.insert(
        "x".to_owned(),
        OsrLocalSpec::NewPure {
            ty: FieldTypeTag::Int,
            init_val: 7,
            slice_hash: Digest::from_bytes([3; 32]),
        },
    );
    let mut osr_targets = BTreeMap::new();
    osr_targets.insert(slot, mk_osr_target(5, req_locals));
    let mut rt = RtContext::with_limits(DEFAULT_STACK_LIMIT, 1 << 20);
    let mut changed = BTreeSet::new();
    changed.insert(slot);
    let ctx = zed_driver::live_patch::RecoveryContext {
        changed_slots: &changed,
        stale_closures: &BTreeSet::new(),
        incompatible_schemas: &BTreeSet::new(),
        osr_targets: &osr_targets,
        preserved_idempotent_writes: &PreservedIdempotentWrites::default(),
        replay_log: &[],
        policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        wind_forward: None,
        osr_init: None,
    };
    let mut report = zed_driver::live_patch::LivePatchReport::new(
        ChangeCheckpoint::BodyOnlyCutoff,
        RecoveryTier::Tier0ZeroRewind,
    );
    zed_driver::live_patch::recover_paused_stack(
        &mut rt.heap,
        &mut engine.code,
        &mut stack,
        &ctx,
        &mut report,
    )?;
    assert_ne!(report.selected_tier, RecoveryTier::Tier1StructuralOsr);
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn t04_diff_skips_tombstoned_callers_in_specs_and_source_edits() -> TestRes {
    let cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let mut eng = LivePatchEngine::new();
    let s_a = eng
        .code
        .live_add_fn(&cap, mk_spec("a", 41, 42, Vec::new()))?;
    let s_dead = eng
        .code
        .live_add_fn(&cap, mk_spec("dead_caller", 43, 44, vec![s_a]))?;
    eng.code.live_remove_fn(&cap, s_dead)?;
    let plan = eng.code.apply_reactive_specs(
        &cap,
        &[(s_a, mk_spec("a", 45, 46, Vec::new()))],
        &|_, _| None,
    )?;
    assert_eq!(plan.checkpoint, ChangeCheckpoint::InterfaceDirtyCone);

    let mut eng2 = LivePatchEngine::new();
    let s_u = eng2.register_zed_source_with_mode(
        &cap,
        "tomb_u.zed",
        "g(x: int) -> int = x + 1;\n",
        SyntaxMode::DotAssign,
    )?;
    let dead2 = eng2
        .code
        .live_add_fn(&cap, mk_spec("dead_cross", 51, 52, vec![s_u[0]]))?;
    eng2.code.live_remove_fn(&cap, dead2)?;
    let rep = eng2.apply_zed_source_edit_with_mode(
        &cap,
        "tomb_u.zed",
        "g(x: int, y: int) -> int = x + y;\n",
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.checkpoint, ChangeCheckpoint::InterfaceDirtyCone);

    let mut eng3 = LivePatchEngine::new();
    let _ = eng3.register_zed_source_with_mode(
        &cap,
        "rec_u.zed",
        "rec_f(x: int) -> int = if x <= 0 then 0 else rec_f(x - 1);\n",
        SyntaxMode::DotAssign,
    )?;
    let rep3 = eng3.apply_zed_source_edit_with_mode(
        &cap,
        "rec_u.zed",
        "rec_f(x: int, y: int) -> int = if x <= 0 then y else rec_f(x - 1, y);\n",
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep3.checkpoint, ChangeCheckpoint::InterfaceDirtyCone);

    let mut unauth_spec = mk_spec("a", 45, 47, Vec::new());
    unauth_spec.required_caps.pmu = true;
    assert!(
        eng.code
            .apply_reactive_specs(&cap, &[(s_a, unauth_spec)], &|_, _| None)
            .is_err()
    );
    assert!(
        eng.code
            .apply_reactive_specs(
                &cap,
                &[(FnSlotId(9999), mk_spec("missing", 1, 2, Vec::new()))],
                &|_, _| None
            )
            .is_err()
    );
    Ok(())
}
