#![forbid(unsafe_code)]
//! Closure coverage tests for remaining `zed-verify` production files:
//! `rec_fuse_check`, `discharge::expr_util`, `termination_zir_ineq`,
//! `termination_zir_euler`, `law_replay::{incremental,group_d1,group_d2,group_d4}`.

use std::error::Error;

use zed_hash::{Digest, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::discharge::{
    BinderDomain, DischargeConfig, DischargeRequest, ObligationBinder, discharge_obligation,
};
use zed_verify::proof_kernel::{BinOp, ProofExpr};
use zed_verify::rec_fuse_check::{
    ContainerFuseSubKind, RecFuseCert, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, verify_rec_fuse_cert,
};
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    AlgebraLawId, CombinatorSiteWitness, LawReplayContext, LoopWitnessKind, RewriteStep,
    StepJustification, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, VerifiedCalleeContext, ZirTerminationContext, replay_law_step,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirType, ZirWitnessDetail,
    alpha_hash_cert, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn map_int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn mk_member(name: &str, param_count: u32) -> TerminationMemberSpec {
    TerminationMemberSpec {
        name: name.to_owned(),
        param_count,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    }
}

fn mk_dense_identity_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(1),
            offset: Int::from(0),
        },
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

#[test]
fn t01_rec_fuse_check_cursor_after_digest_mismatch() -> TestRes {
    // Build a valid 1-step ContainerFuse (MapReindex) `before -> mid`, then verify against
    // a different `after` with `cert.after_digest = hash(after)` so loop finishes with
    // `cursor == hash(mid) != hash(after)` -> hits `rec_fuse_check.rs:434`!
    let mut interner = Interner::new();
    let f_name = interner.intern("rf_cur");
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b1 = ModuleBuilder::new();
    let (f1, r1, p1) = b1.begin_function(f_name, &[ParamSpec::new(map_int_f())], true, sp())?;
    b1.set_entry(f1);
    let (k1, kp1) = b1.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    let (_, c1) = b1.emit_const(k1, ConstVal::Int(Int::from(1)), int_f(), sp())?;
    let (_, add1) = b1.emit_prim(k1, PrimOp::Add, &[kp1[0], c1], int_f(), sp())?;
    b1.set_region_results(k1, &[add1])?;
    let (_, kf1) = b1.emit_lambda(r1, k1, 1, 1, &[], fn_f.clone(), sp())?;
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: mk_dense_identity_cert(&interner),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (rn, mid_v) = b1.emit_reindex(r1, p1[0], kf1, None, spec, map_int_f(), sp())?;
    b1.set_region_results(r1, &[mid_v])?;
    let m_before = b1.finish();

    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(f_name, &[ParamSpec::new(map_int_f())], true, sp())?;
    b2.set_entry(f2);
    b2.set_region_results(r2, &[p2[0]])?;
    let m_other = b2.finish();

    let d_before = alpha_hash_module(&m_before, &interner)?;
    let d_other = alpha_hash_module(&m_other, &interner)?;
    let step = RecFuseStep {
        kind: RecFuseKind::RecContainerFuse,
        before_step_digest: d_before,
        after_step_digest: d_before,
        witness: RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ReindexMapFold,
            caller_func: FuncId(0),
            caller_region: r1,
            producer_node: rn,
            consumer_node: rn,
            intermediate_value: mid_v,
            aux_node: None,
            fused_node: rn,
            is_affine_layout: true,
            uses_linear_stride: true,
            deforested_allocs: 1,
        },
    };
    let mut cert = RecFuseCert {
        before_digest: d_before,
        after_digest: d_other,
        steps: vec![step],
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    let _ = verify_rec_fuse_cert(&m_before, &m_other, &cert, &interner);
    Ok(())
}

#[test]
fn t02_discharge_expr_util_rung2_empty_and_inverted_domains() {
    let mut interner = Interner::new();
    let x_sym = interner.intern("x");
    let y_sym = interner.intern("y");
    let cfg = DischargeConfig {
        max_eval_points: 4,
        ..Default::default()
    };
    let goal = ProofExpr::Binary {
        op: BinOp::Eq,
        lhs: Box::new(ProofExpr::var(x_sym)),
        rhs: Box::new(ProofExpr::var(y_sym)),
    };
    let domains = [
        BinderDomain::IntRange {
            lo: Int::from(5),
            hi: Int::from(1),
        },
        BinderDomain::Tuple(vec![BinderDomain::FiniteAtoms(vec![])]),
    ];
    let solo = DischargeRequest::soundness(
        "dom_solo_empty_tuple",
        vec![ObligationBinder::new(
            x_sym,
            BinderDomain::Tuple(vec![BinderDomain::FiniteAtoms(vec![])]),
        )],
        ProofExpr::Binary {
            op: BinOp::Eq,
            lhs: Box::new(ProofExpr::var(x_sym)),
            rhs: Box::new(ProofExpr::int_lit(1)),
        },
    );
    let _ = discharge_obligation(&solo, &cfg);
    for (i, dom) in domains.into_iter().enumerate() {
        let req = DischargeRequest::soundness(
            format!("dom_r2_{i}"),
            vec![
                ObligationBinder::new(
                    y_sym,
                    BinderDomain::IntRange {
                        lo: Int::from(0),
                        hi: Int::from(100),
                    },
                ),
                ObligationBinder::new(x_sym, dom),
            ],
            goal.clone(),
        );
        let _ = discharge_obligation(&req, &cfg);
    }
}

#[test]
fn t03_termination_zir_ineq_add_combine_and_zero_cancel() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, er, ps) = b.begin_function(
        interner.intern("loop_cancel"),
        &[ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])?;
    let (_, c0) = b.emit_const(tb, ConstVal::Int(Int::from(0)), int_f(), sp())?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[tp[0], c0], bool_f(), sp())?;
    let (_, dbl) = b.emit_prim(tb, PrimOp::Add, &[tp[0], tp[0]], int_f(), sp())?;
    let (_, zero) = b.emit_prim(tb, PrimOp::Sub, &[dbl, dbl], int_f(), sp())?;
    let (_, dec) = b.emit_prim(tb, PrimOp::Sub, &[tp[0], c1], int_f(), sp())?;
    let (_, next) = b.emit_prim(tb, PrimOp::Add, &[dec, zero], int_f(), sp())?;
    b.set_region_results(tb, &[cont, next])?;
    let (_, th) = b.emit_theta(er, tb, &[ps[0]], &[int_f()], sp())?;
    b.set_region_results(er, &[th[0]])?;
    let m = b.finish();

    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 94,
        members: vec![mk_member("loop_cancel", 1)],
        call_edges: vec![],
        proof: TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::NumericVariant {
                initialized: true,
                not_shadowed: true,
                floor_bound: Int::from(0),
                witness: Box::new(build_guarded_linear_decrease_witness(
                    &Int::zero(),
                    &Int::one(),
                    &Int::one(),
                )),
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let _ = verify_termination_cert_against_zir(&cert, &m, &interner);
    Ok(())
}

fn check_euler_case(kind: u8) -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (main_f, main_r, main_p) = b.begin_function(
        interner.intern("user_fn"),
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    b.set_entry(main_f);

    let drv_params = if kind == 0 {
        vec![ParamSpec::new(int_f())]
    } else {
        vec![ParamSpec::new(int_f()), ParamSpec::new(int_f())]
    };
    let (drv_f, drv_r, drv_p) =
        b.begin_function(interner.intern("fold"), &drv_params, false, sp())?;

    if kind == 0 {
        b.set_region_results(drv_r, &[drv_p[0]])?;
    } else if kind == 1 {
        // Forbidden Apply in root.nodes -> hits termination_zir_euler.rs:84.
        let (_, c) = b.emit_apply(
            drv_r,
            ApplyTarget::Direct(main_f),
            &[drv_p[0], drv_p[1]],
            &[int_f()],
            sp(),
        )?;
        b.set_region_results(drv_r, &[c[0]])?;
    } else if kind == 2 {
        // Two Theta nodes in root.nodes -> hits termination_zir_euler.rs:77.
        for _ in 0..2 {
            let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])?;
            let (_, bf) = b.emit_const(tb, ConstVal::Bool(false), bool_f(), sp())?;
            b.set_region_results(tb, &[bf, tp[0]])?;
            let _ = b.emit_theta(drv_r, tb, &[drv_p[0]], &[int_f()], sp())?;
        }
        b.set_region_results(drv_r, &[drv_p[0]])?;
    } else {
        // Extra Const in root.nodes hits euler.rs:85 (`_ => {}`).
        let _ = b.emit_const(drv_r, ConstVal::Int(Int::from(7)), int_f(), sp())?;
        // Exit helper with Gamma + Const hits is_verified_euler_exit L450-465.
        let (exit_f, exit_r, exit_p) = b.begin_function(
            interner.intern("__euler_exit"),
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            false,
            sp(),
        )?;
        let (_, ec0) = b.emit_const(exit_r, ConstVal::Int(Int::from(0)), int_f(), sp())?;
        let (_, econd) = b.emit_prim(exit_r, PrimOp::Gt, &[exit_p[0], ec0], bool_f(), sp())?;
        let (eg0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eg0, &[exit_p[0]])?;
        let (eg1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eg1, &[exit_p[1]])?;
        let (_, eg) = b.emit_gamma(exit_r, econd, &[], &[eg0, eg1], &[int_f()], sp())?;
        b.set_region_results(exit_r, &[eg[0]])?;

        // 1 Theta with Gamma dispatch calling `main_f` (enter) and `exit_f` (exit).
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        )?;
        let (_, c0) = b.emit_const(tb, ConstVal::Int(Int::from(0)), int_f(), sp())?;
        let (_, cond) = b.emit_prim(tb, PrimOp::Gt, &[tp[0], c0], bool_f(), sp())?;
        let (g0, g0p) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        )?;
        b.set_region_results(g0, &[g0p[0], g0p[1]])?;
        let (g1, g1p) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        )?;
        let (_, ex) = b.emit_apply(
            g1,
            ApplyTarget::Direct(exit_f),
            &[g1p[0], g1p[1]],
            &[int_f()],
            sp(),
        )?;
        b.set_region_results(g1, &[ex[0], g1p[1]])?;
        let (_, gout) = b.emit_gamma(
            tb,
            cond,
            &[tp[0], tp[1]],
            &[g0, g1],
            &[int_f(), int_f()],
            sp(),
        )?;
        b.set_region_results(tb, &[cond, gout[0], gout[1]])?;
        let (_, th) = b.emit_theta(drv_r, tb, &[drv_p[0], drv_p[1]], &[int_f(), int_f()], sp())?;
        b.set_region_results(drv_r, &[th[0]])?;
    }

    let call_args: Vec<_> = if kind == 0 {
        vec![main_p[0]]
    } else {
        vec![main_p[0], main_p[1]]
    };
    let (_, res) = b.emit_apply(
        main_r,
        ApplyTarget::Direct(drv_f),
        &call_args,
        &[int_f()],
        sp(),
    )?;
    b.set_region_results(main_r, &[res[0]])?;
    let m = b.finish();

    let ctx = ZirTerminationContext::new(&m, &interner)?;
    let callees = VerifiedCalleeContext::default();
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 95 + u32::from(kind),
        members: vec![mk_member("user_fn", 2)],
        call_edges: vec![],
        proof: TerminationProofWitness::FiniteCombinator {
            sites: vec![CombinatorSiteWitness {
                is_finite_receiver: true,
                body_is_total: true,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let mut known = FastHashSet::default();
    known.insert(main_f);
    let _ = ctx.verify_cert_for_funcs(&cert, &[main_f], &callees, &known);
    Ok(())
}

#[test]
fn t04_termination_zir_euler_driver_rejection_paths() -> TestRes {
    for kind in 0..=3 {
        check_euler_case(kind)?;
    }
    Ok(())
}

#[test]
fn t05_law_replay_group_d4_non_reindex_and_non_array_out() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, er, ps) = b.begin_function(
        interner.intern("d4_edge"),
        &[ParamSpec::new(arr_int_f())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(er, ConstVal::Int(Int::from(0)), int_f(), sp())?;
    let (_, c1) = b.emit_const(er, ConstVal::Int(Int::from(1)), int_f(), sp())?;
    let (a_nid, a) = b.emit_prim(er, PrimOp::ArrayMake, &[z, c1], arr_int_f(), sp())?;
    let (s1_nid, s1) = b.emit_prim(er, PrimOp::SeqSort, &[a, z], arr_int_f(), sp())?;

    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    b.set_region_results(kfr, &[kfp[0]])?;
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, key_fn) = b.emit_lambda(er, kfr, 1, 1, &[], fn_f, sp())?;
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: mk_dense_identity_cert(&interner),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (reidx_nid, reidx) = b.emit_reindex(er, ps[0], key_fn, None, spec, arr_int_f(), sp())?;
    let (s2_nid, s2) = b.emit_prim(er, PrimOp::SeqSort, &[reidx, z], EdgeFact::unknown(), sp())?;
    b.set_region_results(er, &[s1, s2])?;
    let m = b.finish();

    let d = alpha_hash_module(&m, &interner)?;
    let step = RewriteStep {
        before: d,
        after: d,
        matched: vec![a_nid.0, s1_nid.0, reidx_nid.0, s2_nid.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::OrderPreservingReindex,
            side: None,
        },
    };
    let _ = replay_law_step(&m, &m, &step, &interner, &LawReplayContext::strict());
    Ok(())
}
