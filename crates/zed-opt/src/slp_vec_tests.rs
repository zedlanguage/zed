//! Targeted unit tests sealing `>= 95.0%` R/F/L coverage on `slp_vec.rs` and `slp_vec/analyze.rs`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, Congruence, ConstVal, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy,
    IntInterval, IntrinsicId, LineageTransform, ModuleBuilder, NodeRemapInfo, ParamSpec, PrimOp,
    RegionKind, RemapMoveKind, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirRemapOp, ZirType, ZirWitnessDetail,
};

use super::{
    SlpConfig, SlpCostBreakdown, SlpOp, collect_cryptosafe_regions, exact_i64_bounds,
    i64_proved_no_overflow, plan_strict_ieee_slp,
};
use crate::vectorize::{SimdElemKind, SimdTargetSpec};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn bounded_int_fact(lo: i64, hi: i64) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )));
    f
}

#[test]
fn slp_op_metadata_cost_and_exact_i64_bounds_cover_all_variants() -> Res {
    let ops = [
        SlpOp::Add,
        SlpOp::Sub,
        SlpOp::Mul,
        SlpOp::Div,
        SlpOp::Sqrt,
        SlpOp::Neg,
        SlpOp::Abs,
        SlpOp::BitAnd,
        SlpOp::BitOr,
        SlpOp::BitXor,
    ];
    let mut tags = Vec::new();
    for op in ops {
        assert!(op.arity() == 1 || op.arity() == 2);
        assert!(op.scalar_unit_cost() >= 2);
        assert_eq!(op.is_var_latency(), matches!(op, SlpOp::Div | SlpOp::Sqrt));
        assert_eq!(
            op.needs_i64_overflow_proof(),
            matches!(
                op,
                SlpOp::Add | SlpOp::Sub | SlpOp::Mul | SlpOp::Neg | SlpOp::Abs
            )
        );
        tags.push(op.tag());
    }
    tags.sort_unstable();
    tags.dedup();
    assert_eq!(tags.len(), ops.len());

    let c = SlpCostBreakdown::new(16, 4, 2, 2);
    assert_eq!(c.net_savings, 8);

    // exact_i64_bounds: bottom, interval, singleton congruence, finite_set, unbounded
    assert_eq!(exact_i64_bounds(&DomainSummary::bottom()), None);
    let iv = DomainSummary::from_interval(IntInterval::closed(Int::from(-10), Int::from(10)));
    assert_eq!(exact_i64_bounds(&iv), Some((Int::from(-10), Int::from(10))));
    let cong = DomainSummary {
        interval: None,
        congruence: Congruence::new(Int::from(42), Int::from(0)),
        finite_set: None,
        is_bottom: false,
    };
    assert_eq!(
        exact_i64_bounds(&cong),
        Some((Int::from(42), Int::from(42)))
    );
    let fset = DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(-5), Int::from(7)]),
        is_bottom: false,
    };
    assert_eq!(exact_i64_bounds(&fset), Some((Int::from(-5), Int::from(7))));
    let unb = DomainSummary {
        interval: None,
        congruence: None,
        finite_set: None,
        is_bottom: false,
    };
    assert_eq!(exact_i64_bounds(&unb), None);
    Ok(())
}

#[test]
fn slp_i64_overflow_proofs_and_bitwise_and_cryptosafe_child_regions() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("crypto_nested");
    let boom = interner.intern("boom");
    let p_a = interner.intern("a");
    let p_b = interner.intern("b");
    let small = bounded_int_fact(-100, 100);
    let min_f = bounded_int_fact(i64::MIN, 0);
    let (fid, rid, params) = b.begin_function(
        f_sym,
        &[
            ParamSpec {
                name: Some(p_a),
                fact: small.clone(),
            },
            ParamSpec {
                name: Some(p_b),
                fact: min_f.clone(),
            },
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    b.record_cryptosafe(fid);

    // Emit Neg, Abs, Add, Sub, Mul, BitAnd, BitOr, BitXor with bounded & min_i64 inputs
    let (n_neg_ok, _) = b.emit_prim(rid, PrimOp::Neg, &[params[0]], small.clone(), sp())?;
    let (n_neg_bad, _) = b.emit_prim(rid, PrimOp::Neg, &[params[1]], min_f.clone(), sp())?;
    let (n_abs_ok, _) = b.emit_prim(rid, PrimOp::Abs, &[params[0]], small.clone(), sp())?;
    let (n_add_ok, _) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[params[0], params[0]],
        bounded_int_fact(-200, 200),
        sp(),
    )?;
    let (n_sub_ok, _) = b.emit_prim(
        rid,
        PrimOp::Sub,
        &[params[0], params[0]],
        bounded_int_fact(-200, 200),
        sp(),
    )?;
    let (n_mul_ok, _) = b.emit_prim(
        rid,
        PrimOp::Mul,
        &[params[0], params[0]],
        bounded_int_fact(-10000, 10000),
        sp(),
    )?;
    let (n_and, v_and) = b.emit_prim(
        rid,
        PrimOp::BitAnd,
        &[params[0], params[0]],
        small.clone(),
        sp(),
    )?;
    let (n_or, _) = b.emit_prim(
        rid,
        PrimOp::BitOr,
        &[params[0], params[0]],
        small.clone(),
        sp(),
    )?;
    let (n_xor, _) = b.emit_prim(
        rid,
        PrimOp::BitXor,
        &[params[0], params[0]],
        small.clone(),
        sp(),
    )?;
    let (n_unb, _) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[params[0], params[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;

    // Nested Theta, Gamma, Lambda, ElseHandle inside @cryptosafe to cover push_child_regions
    let (cond_n, cond_v) = b.emit_const(
        rid,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let _ = cond_n;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, b0v) = b.emit_const(br0, ConstVal::Int(Int::from(1)), small.clone(), sp())?;
    b.set_region_results(br0, &[b0v])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, b1v) = b.emit_const(br1, ConstVal::Int(Int::from(2)), small.clone(), sp())?;
    b.set_region_results(br1, &[b1v])?;
    let (_, g_outs) = b.emit_gamma(rid, cond_v, &[], &[br0, br1], &[small.clone()], sp())?;

    let (th_body, th_ps) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            name: None,
            fact: small.clone(),
        }],
    )?;
    let (_, th_stop) = b.emit_const(
        th_body,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    b.set_region_results(th_body, &[th_stop, th_ps[0]])?;
    let (_, th_outs) = b.emit_theta(rid, th_body, &[g_outs[0]], &[small.clone()], sp())?;

    let (lam_body, lam_ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec {
            name: None,
            fact: small.clone(),
        }],
    )?;
    b.set_region_results(lam_body, &[lam_ps[0]])?;
    let _ = b.emit_lambda(
        rid,
        lam_body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;

    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ebv) = b.emit_const(eh_body, ConstVal::Int(Int::from(3)), small.clone(), sp())?;
    b.set_region_results(eh_body, &[ebv])?;
    let atom_p = [ParamSpec {
        name: None,
        fact: EdgeFact::typed(ZirType::Atom(None)),
    }];
    let (eh_arm, _) = b.create_region(RegionKind::ElseHandler, &atom_p)?;
    let (_, eav) = b.emit_const(eh_arm, ConstVal::Int(Int::from(4)), small.clone(), sp())?;
    b.set_region_results(eh_arm, &[eav])?;
    let (eh_def, _) = b.create_region(RegionKind::ElseHandler, &atom_p)?;
    let (_, edv) = b.emit_const(eh_def, ConstVal::Int(Int::from(5)), small.clone(), sp())?;
    b.set_region_results(eh_def, &[edv])?;
    let (_, eh_outs) = b.emit_else_handle(
        rid,
        eh_body,
        &[ElseArm {
            atom: boom,
            handler: eh_arm,
        }],
        Some(eh_def),
        &[],
        &[small.clone()],
        sp(),
    )?;
    let (_, ret_v) = b.emit_prim(
        rid,
        PrimOp::BitXor,
        &[th_outs[0], eh_outs[0]],
        small.clone(),
        sp(),
    )?;
    let _ = b.emit_prim(rid, PrimOp::BitAnd, &[ret_v, v_and], small.clone(), sp())?;
    b.set_region_results(rid, &[ret_v])?;

    let m = b.finish();
    assert!(i64_proved_no_overflow(&m, n_neg_ok, SlpOp::Neg, &small));
    assert!(!i64_proved_no_overflow(&m, n_neg_bad, SlpOp::Neg, &min_f));
    assert!(i64_proved_no_overflow(&m, n_abs_ok, SlpOp::Abs, &small));
    assert!(i64_proved_no_overflow(
        &m,
        n_add_ok,
        SlpOp::Add,
        &bounded_int_fact(-200, 200)
    ));
    assert!(i64_proved_no_overflow(
        &m,
        n_sub_ok,
        SlpOp::Sub,
        &bounded_int_fact(-200, 200)
    ));
    assert!(i64_proved_no_overflow(
        &m,
        n_mul_ok,
        SlpOp::Mul,
        &bounded_int_fact(-10000, 10000)
    ));
    assert!(i64_proved_no_overflow(&m, n_and, SlpOp::BitAnd, &small));
    assert!(i64_proved_no_overflow(&m, n_or, SlpOp::BitOr, &small));
    assert!(i64_proved_no_overflow(&m, n_xor, SlpOp::BitXor, &small));
    assert!(!i64_proved_no_overflow(
        &m,
        n_unb,
        SlpOp::Add,
        &EdgeFact::typed(ZirType::Int)
    ));
    assert!(!i64_proved_no_overflow(&m, n_add_ok, SlpOp::Div, &small));

    let cregs = collect_cryptosafe_regions(&m);
    for r in [rid, br0, br1, th_body, lam_body, eh_body, eh_arm, eh_def] {
        assert!(cregs.contains(&r), "missing cryptosafe child region {r:?}");
    }
    let plan = plan_strict_ieee_slp(&m, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    assert!(plan.has_cryptosafe);
    Ok(())
}

#[test]
fn slp_plans_f32_4lane_sqrt_div_secret_remap_and_no_f64_targets() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sqrt_sym = interner.intern("math_sqrt");
    let f32_f = EdgeFact::typed(ZirType::F32);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let (sqrt_fid, sqrt_rid, sqrt_ps) = b.begin_function(
        sqrt_sym,
        &[ParamSpec {
            name: Some(interner.intern("x")),
            fact: f32_f.clone(),
        }],
        true,
        sp(),
    )?;
    b.set_region_results(sqrt_rid, &[sqrt_ps[0]])?;
    b.record_intrinsic(sqrt_fid, IntrinsicId::MathSqrt);

    let main_sym = interner.intern("main");
    let ps: Vec<ParamSpec> = ["a", "b", "c", "d", "k"]
        .iter()
        .map(|n| ParamSpec {
            name: Some(interner.intern(n)),
            fact: f32_f.clone(),
        })
        .collect();
    let (fid, rid, params) = b.begin_function(main_sym, &ps, true, sp())?;
    b.set_entry(fid);
    // 4-lane chained F32: sqrt -> fdiv by splat k -> fadd with self -> fneg -> fabs
    let mut s_vals = Vec::new();
    let mut first_div_nid = None;
    for i in 0..4 {
        let (_, sq) = b.emit_apply(
            rid,
            ApplyTarget::Direct(sqrt_fid),
            &[params[i]],
            &[f32_f.clone()],
            sp(),
        )?;
        let (dn, dv) = b.emit_prim(rid, PrimOp::Div, &[sq[0], params[4]], f32_f.clone(), sp())?;
        if first_div_nid.is_none() {
            first_div_nid = Some(dn);
        }
        let (_, av) = b.emit_prim(rid, PrimOp::Add, &[dv, dv], f32_f.clone(), sp())?;
        let (_, nv) = b.emit_prim(rid, PrimOp::Neg, &[av], f32_f.clone(), sp())?;
        let (_, ab) = b.emit_prim(rid, PrimOp::Abs, &[nv], f32_f.clone(), sp())?;
        s_vals.push(ab);
    }
    let (_, c1) = b.emit_const(rid, ConstVal::F64(CanonF64::new(1.5)), f64_f.clone(), sp())?;
    let (_, c2) = b.emit_const(rid, ConstVal::F64(CanonF64::new(2.5)), f64_f.clone(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::Sub, &[c1, c2], f64_f.clone(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::Sub, &[c2, c1], f64_f.clone(), sp())?;
    let (_, s01) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[s_vals[0], s_vals[1]],
        f32_f.clone(),
        sp(),
    )?;
    let (_, s23) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[s_vals[2], s_vals[3]],
        f32_f.clone(),
        sp(),
    )?;
    let (_, out) = b.emit_prim(rid, PrimOp::Add, &[s01, s23], f32_f, sp())?;
    let (rm_nid, _) = b.emit_prim(
        rid,
        PrimOp::Reindex,
        &[params[0], params[1]],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    b.set_region_results(rid, &[out])?;

    let mut m = b.finish();

    // 1. AVX2 packs 4-lane F32 sqrt/div/add/neg/abs trees
    let plan = plan_strict_ieee_slp(&m, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::Sqrt && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::Div && p.lanes == 4)
    );
    assert!(plan.packs.iter().any(|p| p.elem == SimdElemKind::F32));

    // 2. Target with supports_f64 = false skips F64 candidates cleanly
    let mut no_f64 = SimdTargetSpec::neon();
    no_f64.supports_f64 = false;
    let plan_no_f64 = plan_strict_ieee_slp(&m, &SlpConfig::for_target(no_f64))?;
    assert!(
        plan_no_f64
            .packs
            .iter()
            .all(|p| p.elem != SimdElemKind::F64)
    );

    // 3. Secret seed propagates and rejects secret-tainted float/var-latency lanes
    let mut cfg_sec = SlpConfig::for_target(SimdTargetSpec::avx2());
    cfg_sec.secret_values.insert(params[0]);
    let plan_sec = plan_strict_ieee_slp(&m, &cfg_sec)?;
    assert!(plan_sec.rejected_cryptosafe > 0);

    // 4. Non-affine remap skips the remapped node cleanly
    let _ = first_div_nid;
    m.remaps.push(NodeRemapInfo {
        node: rm_nid,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Injective,
            requires_collision_atom: false,
            digest: Digest::from_bytes([0u8; 32]),
            detail: ZirWitnessDetail::MonotonePower { exp: 3 },
            sub_witnesses: Vec::new(),
        }),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let plan_rm = plan_strict_ieee_slp(&m, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    assert!(plan_rm.skipped_nodes > 0);
    Ok(())
}
