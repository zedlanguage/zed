//! Adversarial audit regression suite for `crates/zed-opt/src/` (O1–O7).
//!
//! Covers:
//! - O1 (`fold_plan_zir.rs`): `extract_fold_plans` traverses `ParFork`,
//!   `ParBool`, and `DagSchedule` child regions, refusing to extract a `FoldPlan`
//!   when any child region performs an impure `PortCall`.
//! - O2 (`hoist/region.rs`, `hoist/pass.rs`): exhaustive fail-closed
//!   `is_fallible_kind` + atom-admitting output fact check refuse hoisting
//!   `ArraySlice`, `Pow`, `Shl`, `Shr`, `TupleGet`, `AtomPayload`, and
//!   atom-typed outputs out of potentially zero-trip loops while hoisting `Add`.
//! - O3 (`placement/taint.rs`): `#secret` taint propagates through `LoadParam`,
//!   `Apply(Direct)` (into callee body ranks & back to caller results), `Lambda`,
//!   and `ElseHandle` handlers, pinning all tainted DDG ranks to CPU.
//! - O4 (`par_fork_plan/spec_admit.rs`): `admit_speculative_select` rejects arms
//!   calling `@cryptosafe` helpers in `module.cryptosafe_funcs`, rejects forged
//!   `EdgeFact [1, 1]` on literal `Const(0)` divisors, and rejects negative
//!   `Mod` divisors while admitting positive `Mod` divisors.
//! - O5 (`laws/purity_cache.rs`, `fuse/guards.rs`): `DeadPruning` and
//!   `fuse_module` reject negative-divisor `PrimOp::Mod` while permitting
//!   negative-divisor `PrimOp::Div` and positive-divisor `PrimOp::Mod`.
//! - O6 (`vectorize/loop_plan.rs`, `slp_plan.rs`): `loop_plan` rejects mutating
//!   / callback / collection `PrimOp`s (`WriteHoleSlot`, `Reindex`, `ParFold`);
//!   both `loop_plan` and `slp_plan` record `eff_crypto == true` when
//!   `module.cryptosafe_funcs` is non-empty.
//! - O7 (`ad_opt/cleanup.rs`): `optimize_ad_module` never DCEs fallible
//!   `Shl`/`Shr` and uses intra-region topological order so reverse-stored
//!   `reg.nodes` preserve live producers and pass `validate_module`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::ad_opt::{AdOptConfig, optimize_ad_module};
use zed_opt::fuse::{FuseConfig, fuse_module};
use zed_opt::hoist::{
    HoistDirective, HoistKind, HoistPlan, HoistRefusalReason, hoist_invariant_subgraphs,
};
use zed_opt::laws::{LawConfig, apply_law};
use zed_opt::par_fork_plan::{ForkPlanConfig, SpecArmReject, admit_speculative_select};
use zed_opt::placement::{
    DeviceAssignment, PlacementConfig, PlacementProfile, PlacementReason, PlacementTargetKind,
    plan_placement,
};
use zed_opt::vectorize::{
    LoopVecRejectReason, SimdElemKind, SimdTargetSpec, plan_module_loop_vectorization,
    plan_module_slp_packs,
};
use zed_opt::{Determinism, extract_fold_plans};
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, DomainSummary, EdgeFact, ElseArm, ForkMode, IntInterval,
    JoinMode, ModuleBuilder, NodeKind, ParForkEmitSpec, ParamSpec, PortOp, PrimOp, Purity,
    RegionKind, ValueDdgRank, VersionRank, WorkQuantum, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn int_f() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        purity: Purity::Pure,
        ..EdgeFact::default()
    }
}

fn bool_f() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Bool,
        purity: Purity::Pure,
        ..EdgeFact::default()
    }
}

fn arr_int_f() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Array(Box::new(ZirType::Int)),
        purity: Purity::Pure,
        ..EdgeFact::default()
    }
}

fn closed_int_f(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo),
            Int::from(hi),
        ))),
        purity: Purity::Pure,
        ..EdgeFact::default()
    }
}

#[test]
fn o1_fold_plan_tracks_impure_port_call_inside_par_fork_branch() -> TestRes {
    let mut interner = Interner::new();
    let port_sym = interner.intern("audit_port");
    let mut build_loop = |with_port_call: bool| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let st_f = EdgeFact {
            ty: ZirType::State(port_sym),
            purity: Purity::Impure,
            ..EdgeFact::default()
        };
        let fn_params: Vec<ParamSpec> = if with_port_call {
            vec![
                ParamSpec::new(int_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(st_f.clone()),
            ]
        } else {
            vec![ParamSpec::new(int_f()), ParamSpec::new(int_f())]
        };
        let (fid, body, ps) =
            b.begin_function(interner.intern("fold_parfork"), &fn_params, true, sp())?;
        b.set_entry(fid);
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &fn_params)?;
        let br_ps: Vec<ParamSpec> = if with_port_call {
            vec![ParamSpec::new(int_f()), ParamSpec::new(st_f.clone())]
        } else {
            vec![ParamSpec::new(int_f())]
        };
        let (br0, b0p) = b.create_region(RegionKind::ParForkBranch, &br_ps)?;
        if with_port_call {
            let (_, st_out) = b.emit_node(
                br0,
                NodeKind::PortCall {
                    port: port_sym,
                    op: PortOp::Push,
                },
                &[b0p[1], b0p[0]],
                std::slice::from_ref(&st_f),
                sp(),
            )?;
            b.set_region_results(br0, &[st_out[0]])?;
        } else {
            let (_, one0) = b.emit_const(br0, ConstVal::Int(Int::one()), int_f(), sp())?;
            let (_, r0) = b.emit_prim(br0, PrimOp::Add, &[b0p[0], one0], int_f(), sp())?;
            b.set_region_results(br0, &[r0])?;
        }

        let (br1, b1p) = b.create_region(RegionKind::ParForkBranch, &br_ps)?;
        let (_, two1) = b.emit_const(br1, ConstVal::Int(Int::from(2)), int_f(), sp())?;
        let (_, r1) = b.emit_prim(br1, PrimOp::Add, &[b1p[0], two1], int_f(), sp())?;
        b.set_region_results(br1, &[r1])?;

        let pf_in: Vec<_> = if with_port_call {
            vec![tp[0], tp[2]]
        } else {
            vec![tp[0]]
        };
        let pf_out_facts: Vec<_> = if with_port_call {
            vec![st_f.clone(), int_f()]
        } else {
            vec![int_f(), int_f()]
        };
        let spec = ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &pf_in,
            branches: &[br0, br1],
            branch_quanta: vec![
                WorkQuantum::constant(4, 8, 0),
                WorkQuantum::constant(4, 8, 0),
            ],
            out_facts: &pf_out_facts,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        };
        let (_, pf_outs) = b.emit_par_fork(tb, spec, sp())?;
        let next_i = pf_outs[1];
        let (_, acc_next) = b.emit_prim(tb, PrimOp::Add, &[tp[1], next_i], int_f(), sp())?;
        let (_, ten) = b.emit_const(tb, ConstVal::Int(Int::from(10)), int_f(), sp())?;
        let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[next_i, ten], bool_f(), sp())?;
        if with_port_call {
            b.set_region_results(tb, &[cond, next_i, acc_next, pf_outs[0]])?;
            let (_, th_outs) = b.emit_theta(
                body,
                tb,
                &[ps[0], ps[1], ps[2]],
                &[int_f(), int_f(), st_f],
                sp(),
            )?;
            b.set_region_results(body, &[th_outs[1], th_outs[2]])?;
        } else {
            b.set_region_results(tb, &[cond, next_i, acc_next])?;
            let (_, th_outs) =
                b.emit_theta(body, tb, &[ps[0], ps[1]], &[int_f(), int_f()], sp())?;
            b.set_region_results(body, &[th_outs[1]])?;
        }
        Ok(b.finish())
    };

    let pure_m = build_loop(false)?;
    validate_module(&pure_m)?;
    let pure_plans = extract_fold_plans(&pure_m, Determinism::BitIdentical)?;
    assert_eq!(
        pure_plans.len(),
        1,
        "pure Theta with ParFork should extract its FoldPlan"
    );

    let impure_m = build_loop(true)?;
    validate_module(&impure_m)?;
    let impure_plans = extract_fold_plans(&impure_m, Determinism::BitIdentical)?;
    assert!(
        impure_plans.is_empty(),
        "Theta containing PortCall inside ParFork branch must NEVER extract a FoldPlan"
    );
    Ok(())
}

#[test]
fn o2_hoist_rejects_fallible_prims_and_atom_admitting_outputs_in_zero_trip_loop() -> TestRes {
    let mut interner = Interner::new();
    let tag_sym = interner.intern("err");
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("hoist_fallible"),
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(arr_int_f()),
            ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int]))),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);

    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(arr_int_f()),
            ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int]))),
        ],
    )?;
    // Unconditionally total Add -> SHOULD hoist!
    let (n_add, v_add) = b.emit_prim(tb, PrimOp::Add, &[tp[0], tp[1]], int_f(), sp())?;
    // Fallible ops previously missed by denylist: Pow, Shl, Shr, ArraySlice, TupleGet(0)!
    let (n_pow, _) = b.emit_prim(tb, PrimOp::Pow, &[tp[0], tp[1]], int_f(), sp())?;
    let (n_shl, _) = b.emit_prim(tb, PrimOp::Shl, &[tp[0], tp[1]], int_f(), sp())?;
    let (n_shr, _) = b.emit_prim(tb, PrimOp::Shr, &[tp[0], tp[1]], int_f(), sp())?;
    let (n_slice, _) = b.emit_prim(
        tb,
        PrimOp::ArraySlice,
        &[tp[2], tp[0], tp[1]],
        arr_int_f(),
        sp(),
    )?;
    let (n_tget, _) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tp[3]], int_f(), sp())?;
    // Pure Add whose output fact admits an atom (`Int | #err`) -> MUST ALSO refuse!
    let atom_union_f = EdgeFact {
        ty: ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(tag_sym))]),
        purity: Purity::Pure,
        ..EdgeFact::default()
    };
    let (n_atom_out, _) = b.emit_prim(tb, PrimOp::Add, &[tp[0], tp[1]], atom_union_f, sp())?;

    let (_, stop) = b.emit_const(tb, ConstVal::Bool(false), bool_f(), sp())?;
    b.set_region_results(tb, &[stop, tp[0], tp[1], tp[2], tp[3]])?;
    let (_, th_out) = b.emit_theta(
        body,
        tb,
        &[ps[0], ps[1], ps[2], ps[3]],
        &[
            int_f(),
            int_f(),
            arr_int_f(),
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int])),
        ],
        sp(),
    )?;
    let _ = v_add;
    b.set_region_results(body, &[th_out[0]])?;
    let m = b.finish();

    let mut plan = HoistPlan::default();
    for nid in [n_add, n_pow, n_shl, n_shr, n_slice, n_tget, n_atom_out] {
        plan.directives.push(HoistDirective {
            node: nid,
            kind: HoistKind::LoopInvariant {
                target_depth: 0,
                lazy_guarded: false,
            },
        });
    }
    let outcome = hoist_invariant_subgraphs(&m, &plan)?;
    assert_eq!(outcome.report.witnesses.len(), 1);
    assert_eq!(outcome.report.witnesses[0].node, n_add);
    assert_eq!(outcome.report.refusals.len(), 6);
    for r in &outcome.report.refusals {
        assert_eq!(
            r.reason,
            HoistRefusalReason::FallibleInZeroTripLoop,
            "node {:?} refused with wrong reason {:?}",
            r.node,
            r.reason
        );
    }
    Ok(())
}

#[test]
fn o3_placement_taint_propagates_across_load_param_apply_and_else_handle() -> TestRes {
    let mut interner = Interner::new();
    let err_sym = interner.intern("err");
    let mut b = ModuleBuilder::new();

    // Helper function taking 1 int param, emitting a heavy GPU-eligible op with a DDG rank.
    let (callee_fid, callee_body, callee_ps) = b.begin_function(
        interner.intern("secret_helper"),
        &[ParamSpec::new(int_f())],
        false,
        sp(),
    )?;
    let (_, lp_val) = b.emit_load_param(callee_body, 0, int_f(), sp())?;
    let (_, one_c) = b.emit_const(callee_body, ConstVal::Int(Int::one()), int_f(), sp())?;
    let (callee_add_n, callee_add_v) =
        b.emit_prim(callee_body, PrimOp::Add, &[lp_val, one_c], int_f(), sp())?;
    b.set_region_results(callee_body, &[callee_add_v])?;

    // Entry function takes a `#secret` parameter, passes it via `Apply(Direct(callee_fid))`,
    // and passes that through an `ElseHandle` whose handler receives a param and computes a ranked op.
    let (entry_fid, entry_body, entry_ps) = b.begin_function(
        interner.intern("entry_secret"),
        &[ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    b.set_entry(entry_fid);
    let (_, call_outs) = b.emit_apply(
        entry_body,
        ApplyTarget::Direct(callee_fid),
        &[entry_ps[0]],
        &[int_f()],
        sp(),
    )?;

    let (eh_body, eh_bp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f())])?;
    b.set_region_results(eh_body, &[eh_bp[0]])?;
    let (eh_arm, eh_ap) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, two_c) = b.emit_const(eh_arm, ConstVal::Int(Int::from(2)), int_f(), sp())?;
    let (_, handler_add_v) = b.emit_prim(eh_arm, PrimOp::Add, &[eh_ap[0], two_c], int_f(), sp())?;
    b.set_region_results(eh_arm, &[handler_add_v])?;

    let (_, eh_outs) = b.emit_else_handle(
        entry_body,
        eh_body,
        &[ElseArm {
            atom: err_sym,
            handler: eh_arm,
        }],
        None,
        &[call_outs[0]],
        &[int_f()],
        sp(),
    )?;

    // Also emit a `Lambda` capturing the secret-derived value and computing a ranked op inside!
    let (lam_body, lam_ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, three_c) = b.emit_const(lam_body, ConstVal::Int(Int::from(3)), int_f(), sp())?;
    let (_, lam_add_v) =
        b.emit_prim(lam_body, PrimOp::Add, &[lam_ps[0], three_c], int_f(), sp())?;
    b.set_region_results(lam_body, &[lam_add_v])?;
    let fn_fact = EdgeFact {
        ty: ZirType::Unknown,
        purity: Purity::Pure,
        ..EdgeFact::default()
    };
    let (_, _lam_val) = b.emit_lambda(entry_body, lam_body, 1, 1, &[eh_outs[0]], fn_fact, sp())?;
    b.set_region_results(entry_body, &[eh_outs[0]])?;

    let mut m = b.finish();
    let _ = callee_add_n;
    for (v, step) in [
        (entry_ps[0], 0),
        (callee_ps[0], 0),
        (lp_val, 1),
        (one_c, 1),
        (callee_add_v, 2),
        (call_outs[0], 3),
        (eh_bp[0], 4),
        (eh_ap[0], 4),
        (two_c, 4),
        (handler_add_v, 5),
        (eh_outs[0], 6),
        (lam_ps[0], 7),
        (three_c, 7),
        (lam_add_v, 8),
    ] {
        m.ddg_ranks.push(ValueDdgRank {
            value: v,
            source: None,
            edge_rank: DdgEdgeRank::Tier1Static,
            version_rank: VersionRank::new(0, step),
        });
    }
    let mut cfg = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        4,
        PlacementTargetKind::GpuCuda,
    ));
    cfg.secret_values.insert(entry_ps[0]);
    cfg.work_overrides.insert(callee_add_v, (500_000, 64));
    cfg.work_overrides.insert(handler_add_v, (500_000, 64));
    cfg.work_overrides.insert(lam_add_v, (500_000, 64));
    let plan = plan_placement(&m, None, &cfg)?;
    let pinned: Vec<_> = plan
        .placements
        .iter()
        .filter(|p| p.value == callee_add_v || p.value == handler_add_v || p.value == lam_add_v)
        .collect();
    assert_eq!(pinned.len(), 3);
    for a in pinned {
        assert_eq!(
            a.device,
            DeviceAssignment::CpuSerial,
            "secret-tainted rank {:?} must be pinned to CpuSerial, got {:?}",
            a.value,
            a.device
        );
        assert_eq!(a.reason, PlacementReason::CryptoSafePinnedCpu);
    }
    Ok(())
}

#[test]
fn o4_par_fork_spec_admit_blocks_cryptosafe_callee_forged_zero_div_and_neg_mod() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();

    // Helper marked in `module.cryptosafe_funcs`:
    let (crypto_fid, crypto_body, crypto_ps) = b.begin_function(
        interner.intern("crypto_helper"),
        &[ParamSpec::new(int_f())],
        false,
        sp(),
    )?;
    b.set_region_results(crypto_body, &[crypto_ps[0]])?;

    let (entry_fid, entry_body, ps) = b.begin_function(
        interner.intern("spec_entry"),
        &[
            ParamSpec::new(bool_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(closed_int_f(-5, -2)),
            ParamSpec::new(closed_int_f(1, 5)),
        ],
        true,
        sp(),
    )?;
    b.set_entry(entry_fid);

    let br_ps = [
        ParamSpec::new(int_f()),
        ParamSpec::new(closed_int_f(-5, -2)),
        ParamSpec::new(closed_int_f(1, 5)),
    ];
    // Arm 0: calls `@cryptosafe` helper -> MUST be rejected (ImpureOrUnbounded).
    let (arm_crypto, acp) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let (_, c_out) = b.emit_apply(
        arm_crypto,
        ApplyTarget::Direct(crypto_fid),
        &[acp[0]],
        &[int_f()],
        sp(),
    )?;
    b.set_region_results(arm_crypto, &[c_out[0]])?;

    // Arm 1: Div by literal Const(0) with FORGED EdgeFact [1, 1] -> MUST be rejected!
    let (arm_forged_div, adp) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let (_, forged_zero) = b.emit_const(
        arm_forged_div,
        ConstVal::Int(Int::zero()),
        closed_int_f(1, 1),
        sp(),
    )?;
    let (_, d_out) = b.emit_prim(
        arm_forged_div,
        PrimOp::Div,
        &[adp[0], forged_zero],
        int_f(),
        sp(),
    )?;
    b.set_region_results(arm_forged_div, &[d_out])?;

    // Arm 2: Mod by negative divisor [-5, -2] -> MUST be rejected!
    let (arm_neg_mod, anp) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let (_, nm_out) = b.emit_prim(arm_neg_mod, PrimOp::Mod, &[anp[0], anp[1]], int_f(), sp())?;
    b.set_region_results(arm_neg_mod, &[nm_out])?;

    // Arm 3: Mod by positive divisor [1, 5] -> ADMITTED!
    let (arm_pos_mod, app) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let (_, pm_out) = b.emit_prim(arm_pos_mod, PrimOp::Mod, &[app[0], app[2]], int_f(), sp())?;
    b.set_region_results(arm_pos_mod, &[pm_out])?;

    let (gamma_n, g_outs) = b.emit_gamma(
        entry_body,
        ps[0],
        &[ps[1], ps[2], ps[3]],
        &[arm_crypto, arm_forged_div, arm_neg_mod, arm_pos_mod],
        &[int_f()],
        sp(),
    )?;
    b.set_region_results(entry_body, &[g_outs[0]])?;
    let mut m = b.finish();
    m.cryptosafe_funcs.push(crypto_fid);

    let mut cfg = ForkPlanConfig::default();
    cfg.target.max_spec_arms = 4;
    let cond_q = WorkQuantum::constant(100, 120, 0);
    let arm_q = WorkQuantum::constant(100, 120, 0);
    let dec = admit_speculative_select(
        &m,
        gamma_n,
        cond_q,
        &[arm_crypto, arm_forged_div, arm_neg_mod, arm_pos_mod],
        &[arm_q, arm_q, arm_q, arm_q],
        &cfg,
        false,
    )
    .map_err(|e| format!("admit_speculative_select failed: {e:?}"))?;
    // ONLY arm 3 (positive Mod) may be admitted!
    assert_eq!(dec.spec_arm_mask, 1u32 << 3);
    assert_eq!(dec.excluded_arms.len(), 3);
    assert_eq!(dec.excluded_arms[0], (0, SpecArmReject::ImpureOrUnbounded));
    assert_eq!(
        dec.excluded_arms[1],
        (1, SpecArmReject::GuardDependentTrapHazard)
    );
    assert_eq!(
        dec.excluded_arms[2],
        (2, SpecArmReject::GuardDependentTrapHazard)
    );
    Ok(())
}

#[test]
fn o5_laws_and_fuse_reject_negative_mod_while_permitting_positive_mod() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("laws_mod_neg"),
        &[ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, neg3) = b.emit_const(rid, ConstVal::Int(Int::from(-3)), int_f(), sp())?;
    let (_, pos3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), int_f(), sp())?;
    let (_, _dead_div_neg) = b.emit_prim(rid, PrimOp::Div, &[ps[0], neg3], int_f(), sp())?;
    let (_, _dead_mod_pos) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], pos3], int_f(), sp())?;
    let (_, _kept_mod_neg) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], neg3], int_f(), sp())?;
    b.set_region_results(rid, &[ps[0]])?;
    let m = b.finish();

    let res = apply_law(
        &m,
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;
    validate_module(&res.module)?;
    let remaining_mods = res
        .module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::Mod)))
        .count();
    let remaining_divs = res
        .module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::Div)))
        .count();
    assert_eq!(remaining_divs, 0, "dead Div(-3) should be pruned");
    assert_eq!(
        remaining_mods, 1,
        "dead Mod(+3) should be pruned while dead Mod(-3) must be KEPT"
    );

    // Horizontal fusion refuses loops containing Mod(-3).
    let mut bf = ModuleBuilder::new();
    let (ff, rf, pf) = bf.begin_function(
        interner.intern("fuse_mod_neg"),
        &[ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    bf.set_entry(ff);
    let make_loop = |builder: &mut ModuleBuilder| -> Result<zed_zir::RegionId, Box<dyn Error>> {
        let (tb, tp) = builder.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])?;
        let (_, n3) = builder.emit_const(tb, ConstVal::Int(Int::from(-3)), int_f(), sp())?;
        let (_, r) = builder.emit_prim(tb, PrimOp::Mod, &[tp[0], n3], int_f(), sp())?;
        let (_, stop) = builder.emit_const(tb, ConstVal::Bool(false), bool_f(), sp())?;
        builder.set_region_results(tb, &[stop, r])?;
        Ok(tb)
    };
    let tb1 = make_loop(&mut bf)?;
    let tb2 = make_loop(&mut bf)?;
    let (_, o1) = bf.emit_theta(rf, tb1, &[pf[0]], &[int_f()], sp())?;
    let (_, o2) = bf.emit_theta(rf, tb2, &[pf[0]], &[int_f()], sp())?;
    let (_, sum) = bf.emit_prim(rf, PrimOp::Add, &[o1[0], o2[0]], int_f(), sp())?;
    bf.set_region_results(rf, &[sum])?;
    let mf = bf.finish();
    let fused = fuse_module(&mf, &interner, &FuseConfig::default())?;
    assert_eq!(
        fused.stats.horizontal_fusions, 0,
        "loops containing Mod(-3) must not fuse"
    );
    Ok(())
}

#[test]
fn o6_vectorize_rejects_mutating_callback_prims_and_records_eff_crypto() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("vec_loop"),
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, bad_v) = b.emit_prim(
        tb,
        PrimOp::WriteHoleSlot,
        &[tp[0], tp[1], tp[1]],
        int_f(),
        sp(),
    )?;
    let (_, stop) = b.emit_const(tb, ConstVal::Bool(false), bool_f(), sp())?;
    b.set_region_results(tb, &[stop, bad_v, tp[1]])?;
    let (_, th_out) = b.emit_theta(body, tb, &[ps[0], ps[1]], &[int_f(), int_f()], sp())?;
    b.set_region_results(body, &[th_out[0]])?;
    let mut m = b.finish();
    for (v, step) in [(ps[0], 0), (ps[1], 0), (tp[0], 1), (tp[1], 1), (bad_v, 2)] {
        m.ddg_ranks.push(ValueDdgRank {
            value: v,
            source: None,
            edge_rank: DdgEdgeRank::Tier1Static,
            version_rank: VersionRank::new(0, step),
        });
    }
    m.cryptosafe_funcs.push(fid);

    let target = SimdTargetSpec::avx2();
    let lplan = plan_module_loop_vectorization(&m, None, target, SimdElemKind::I64, false)?;
    assert!(
        lplan.is_cryptosafe,
        "LoopVecPlan::is_cryptosafe must reflect module.cryptosafe_funcs"
    );
    assert!(lplan.vectorized_loops.is_empty());
    assert_eq!(lplan.rejected_loops.len(), 1);
    assert_eq!(
        lplan.rejected_loops[0].reason,
        LoopVecRejectReason::UnsupportedControlOp
    );

    let splan = plan_module_slp_packs(&m, target, false)?;
    assert!(
        splan.is_cryptosafe,
        "SlpPackPlan::is_cryptosafe must reflect module.cryptosafe_funcs"
    );
    Ok(())
}

#[test]
fn o7_ad_cleanup_preserves_fallible_shifts_and_reverse_stored_live_producers() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("ad_shift_topo"),
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    // Unused Shl & Shr must NOT be DCEd (negative/huge shift emits #invalidShift!).
    let (_, _dead_shl) = b.emit_prim(body, PrimOp::Shl, &[ps[0], ps[1]], int_f(), sp())?;
    let (_, _dead_shr) = b.emit_prim(body, PrimOp::Shr, &[ps[0], ps[1]], int_f(), sp())?;
    // Live chain: p0 + 1 -> v1; v1 + p1 -> v2 (returned).
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), int_f(), sp())?;
    let (_, v1) = b.emit_prim(body, PrimOp::Add, &[ps[0], one], int_f(), sp())?;
    let (_, v2) = b.emit_prim(body, PrimOp::Add, &[v1, ps[1]], int_f(), sp())?;
    b.set_region_results(body, &[v2])?;
    let mut m = b.finish();

    // Reverse `reg.nodes` so consumers precede producers (valid RVSDG, breaks naive linear rev DCE!).
    if let Some(reg) = m.regions.get_mut(body) {
        reg.nodes.reverse();
    }
    validate_module(&m)?;

    let out = optimize_ad_module(&m, &AdOptConfig::default())?;
    validate_module(&out.module)?;
    let has_shl = out
        .module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::Shl)));
    let has_shr = out
        .module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::Shr)));
    assert!(
        has_shl,
        "Shl must NOT be dead-code eliminated by AD cleanup"
    );
    assert!(
        has_shr,
        "Shr must NOT be dead-code eliminated by AD cleanup"
    );
    Ok(())
}
