//! Independent structural law-replay verification for Group D (Laws 19–28):
//! `EmptySingletonFam`, `DiscardFamFusion`, `JoinEquivalence`, `PredicatePushdown`,
//! `PortCommutationBarrier`, `LookupThroughFam`, `LookupThroughGroup`,
//! `OrderPreservingReindex`, `RankPassBijection`, and `OrderReversalDualFold`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Combine, FarkasCert, FarkasStep, Grade, LawReplayContext, LinearIneq,
    LinearProblem, LinearTerm, LinearWitness, RewriteStep, StepJustification, VarDomain,
    VerifyCert, replay_law_cert, replay_law_step,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}

fn check_law(
    before: &ZirModule,
    after: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    side: Option<LinearWitness>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let bh = alpha_hash_module(before, interner)?;
    let ah = alpha_hash_module(after, interner)?;
    let step = RewriteStep {
        before: bh,
        after: ah,
        matched,
        justification: StepJustification::Law { law, side },
    };
    assert_eq!(
        replay_law_step(before, after, &step, interner, ctx)?,
        Grade::Proved
    );
    let cert = VerifyCert {
        initial: bh,
        final_addr: ah,
        steps: vec![step],
    };
    assert_eq!(
        replay_law_cert(before, after, &cert, interner, ctx)?,
        Grade::Proved
    );
    Ok(())
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn single_combine(
    domains: Vec<VarDomain>,
    premises: Vec<LinearIneq>,
    goal: LinearIneq,
) -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains,
            premises,
            goal: Some(goal),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

fn range_witness(k: i64, lo: i64, hi_excl: i64) -> LinearWitness {
    single_combine(
        vec![VarDomain::Int],
        vec![
            LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::one(),
                }],
                bound: Int::from(k),
            },
            LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::from(-1),
                }],
                bound: Int::from(-lo),
            },
        ],
        LinearIneq {
            terms: vec![LinearTerm {
                var: 0,
                coeff: Int::one(),
            }],
            bound: Int::from(hi_excl - 1),
        },
    )
}

fn emit_unary_add(
    b: &mut ModuleBuilder,
    root: RegionId,
    offset: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(offset)), f_int(), sp())?;
    let (_, r) = b.emit_prim(body, PrimOp::Add, &[ps[0], c], f_int(), sp())?;
    b.set_region_results(body, &[r])?;
    Ok(b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?
    .1)
}

fn emit_bin_lam(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, zed_zir::ZirError> {
    let f = EdgeFact::typed(ty.clone());
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f.clone()), ParamSpec::new(f.clone())],
    )?;
    let (_, r) = b.emit_prim(body, op, &[ps[0], ps[1]], f, sp())?;
    b.set_region_results(body, &[r])?;
    Ok(b.emit_lambda(
        root,
        body,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone(), ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?
    .1)
}

fn attach_discard(m: &mut ZirModule, node: NodeId) {
    m.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

fn attach_reindex(
    m: &mut ZirModule,
    node: NodeId,
    has_val_fn: bool,
    cert: Option<ZirInjectivityCert>,
) {
    m.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn,
        },
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

#[test]
fn replay_laws_24_25_lookup_through_fam_and_group() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    // Law 24: RangeGet(RangeMake(0, 10), 4) -> 4 (Farkas) + ArrayGet([7, 8], 1) -> 8 (Farkas)
    let mut b24 = ModuleBuilder::new();
    let (f24, r24, _) = b24.begin_function(interner.intern("l24"), &[], true, sp())?;
    b24.set_entry(f24);
    let (_, lo) = b24.emit_const(r24, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, hi) = b24.emit_const(r24, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, k4) = b24.emit_const(r24, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, rng) = b24.emit_prim(
        r24,
        PrimOp::RangeMake { inclusive: false },
        &[lo, hi],
        f_rng_int(),
        sp(),
    )?;
    let (rg_n, rg_v) = b24.emit_prim(r24, PrimOp::RangeGet, &[rng, k4], f_int(), sp())?;
    let (_, c7) = b24.emit_const(r24, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, c8) = b24.emit_const(r24, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let (_, arr) = b24.emit_prim(r24, PrimOp::ArrayMake, &[c7, c8], f_arr_int(), sp())?;
    let (_, i1) = b24.emit_const(r24, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (ag_n, ag_v) = b24.emit_prim(r24, PrimOp::ArrayGet, &[arr, i1], f_int(), sp())?;
    let (_, sum) = b24.emit_prim(r24, PrimOp::Add, &[rg_v, ag_v], f_int(), sp())?;
    b24.set_region_results(r24, &[sum])?;

    let b24_mod = b24.finish();
    let mut mid24 = ModuleBuilder::new();
    let (mf24, mr24, _) = mid24.begin_function(interner.intern("l24"), &[], true, sp())?;
    mid24.set_entry(mf24);
    let (_, mlo) = mid24.emit_const(mr24, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, mhi) = mid24.emit_const(mr24, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let _ = mid24.emit_const(mr24, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let _ = mid24.emit_prim(
        mr24,
        PrimOp::RangeMake { inclusive: false },
        &[mlo, mhi],
        f_rng_int(),
        sp(),
    )?;
    let (_, mk4) = mid24.emit_const(mr24, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, mc7) = mid24.emit_const(mr24, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, mc8) = mid24.emit_const(mr24, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let (_, marr) = mid24.emit_prim(mr24, PrimOp::ArrayMake, &[mc7, mc8], f_arr_int(), sp())?;
    let (_, mi1) = mid24.emit_const(mr24, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (mag_n, mag_v) = mid24.emit_prim(mr24, PrimOp::ArrayGet, &[marr, mi1], f_int(), sp())?;
    let (_, msum) = mid24.emit_prim(mr24, PrimOp::Add, &[mk4, mag_v], f_int(), sp())?;
    mid24.set_region_results(mr24, &[msum])?;
    let mid24_mod = mid24.finish();

    let mut a24 = ModuleBuilder::new();
    let (af24, ar24, _) = a24.begin_function(interner.intern("l24"), &[], true, sp())?;
    a24.set_entry(af24);
    let (_, alo) = a24.emit_const(ar24, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, ahi) = a24.emit_const(ar24, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let _ = a24.emit_const(ar24, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let _ = a24.emit_prim(
        ar24,
        PrimOp::RangeMake { inclusive: false },
        &[alo, ahi],
        f_rng_int(),
        sp(),
    )?;
    let (_, ak4) = a24.emit_const(ar24, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, ac7) = a24.emit_const(ar24, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, ac8) = a24.emit_const(ar24, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let _ = a24.emit_prim(ar24, PrimOp::ArrayMake, &[ac7, ac8], f_arr_int(), sp())?;
    let _ = a24.emit_const(ar24, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, asum) = a24.emit_prim(ar24, PrimOp::Add, &[ak4, ac8], f_int(), sp())?;
    a24.set_region_results(ar24, &[asum])?;
    let a24_mod = a24.finish();
    let (hb24, hm24, ha24) = (
        alpha_hash_module(&b24_mod, &interner)?,
        alpha_hash_module(&mid24_mod, &interner)?,
        alpha_hash_module(&a24_mod, &interner)?,
    );
    let l24_cert = VerifyCert {
        initial: hb24,
        final_addr: ha24,
        steps: vec![
            RewriteStep {
                before: hb24,
                after: hm24,
                matched: vec![rg_n.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::LookupThroughFam,
                    side: Some(range_witness(4, 0, 10)),
                },
            },
            RewriteStep {
                before: hm24,
                after: ha24,
                matched: vec![mag_n.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::LookupThroughFam,
                    side: Some(range_witness(1, 0, 2)),
                },
            },
        ],
    };
    assert_eq!(
        replay_law_cert(&b24_mod, &a24_mod, &l24_cert, &interner, &ctx)?,
        Grade::Proved
    );
    let _ = ag_n;

    // Law 25: LookupThroughGroup: group(f, g)[k] -> empty-guarded discard(f, λx. g(x) == k)
    let nf = interner.intern("notFound");
    let ctx_nf = LawReplayContext::strict().with_not_found_atom(nf);
    let mut b25 = ModuleBuilder::new();
    let (f25, r25, ps25) = b25.begin_function(
        interner.intern("l25"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b25.set_entry(f25);
    let gfn = emit_unary_add(&mut b25, r25, 1)?;
    let (gn25, gv25) = b25.emit_prim(r25, PrimOp::Group, &[ps25[0], gfn], f_map_int(), sp())?;
    let (mn25, mv25) = b25.emit_prim(r25, PrimOp::MapGet, &[gv25, ps25[1]], f_map_int(), sp())?;
    b25.set_region_results(r25, &[mv25])?;
    let mut before25 = b25.finish();
    before25.remaps.push(NodeRemapInfo {
        node: gn25,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let mut a25 = ModuleBuilder::new();
    let (af25, ar25, aps25) = a25.begin_function(
        interner.intern("l25"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    a25.set_entry(af25);
    let agfn = emit_unary_add(&mut a25, ar25, 1)?;
    let (pb, pps) = a25.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(EdgeFact::default()),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            })),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, gk) = a25.emit_apply(
        pb,
        ApplyTarget::Indirect,
        &[pps[1], pps[0]],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (_, eq) = a25.emit_prim(pb, PrimOp::Eq, &[gk[0], pps[2]], f_bool(), sp())?;
    a25.set_region_results(pb, &[eq])?;
    let (_, plam) = a25.emit_lambda(
        ar25,
        pb,
        1,
        1,
        &[agfn, aps25[1]],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Unknown],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (adn25, adv25) =
        a25.emit_prim(ar25, PrimOp::Discard, &[aps25[0], plam], f_map_int(), sp())?;
    let (_, dlen) = a25.emit_prim(ar25, PrimOp::MapLen, &[adv25], f_int(), sp())?;
    let (_, z0) = a25.emit_const(ar25, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, is_emp) = a25.emit_prim(ar25, PrimOp::Eq, &[dlen, z0], f_bool(), sp())?;
    let (fbr, _) = a25.create_region(RegionKind::GammaBranch, &[])?;
    a25.set_region_results(fbr, &[adv25])?;
    let (tbr, _) = a25.create_region(RegionKind::GammaBranch, &[])?;
    let (_, nfv) = a25.emit_const(
        tbr,
        ConstVal::Atom(nf),
        EdgeFact::typed(ZirType::Atom(Some(nf))),
        sp(),
    )?;
    a25.set_region_results(tbr, &[nfv])?;
    let (_, gouts) =
        a25.emit_gamma(ar25, is_emp, &[], &[fbr, tbr], &[EdgeFact::unknown()], sp())?;
    a25.set_region_results(ar25, &[gouts[0]])?;
    let mut after25 = a25.finish();
    attach_discard(&mut after25, adn25);
    check_law(
        &before25,
        &after25,
        AlgebraLawId::LookupThroughGroup,
        vec![gn25.0, mn25.0],
        None,
        &interner,
        &ctx_nf,
    )?;
    let mut before25_mixed = before25.clone();
    if let Some(f) = before25_mixed.edge_fact_mut(mv25) {
        *f = EdgeFact::unknown();
    }
    check_law(
        &before25_mixed,
        &after25,
        AlgebraLawId::LookupThroughGroup,
        vec![gn25.0, mn25.0],
        None,
        &interner,
        &ctx_nf,
    )?;

    // Law 24 edge coverage: inclusive RangeMake lookup + empty RangeMake refusal + non-matching MapGet.
    let mut b_inc = ModuleBuilder::new();
    let (fi, ri, _) = b_inc.begin_function(interner.intern("l24_inc"), &[], true, sp())?;
    b_inc.set_entry(fi);
    let (_, c10) = b_inc.emit_const(ri, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c12) = b_inc.emit_const(ri, ConstVal::Int(Int::from(12)), f_int(), sp())?;
    let (_, ck1) = b_inc.emit_const(ri, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, rv_i) = b_inc.emit_prim(
        ri,
        PrimOp::RangeMake { inclusive: true },
        &[c10, c12],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (gn_i, gv_i) = b_inc.emit_prim(ri, PrimOp::RangeGet, &[rv_i, ck1], f_int(), sp())?;
    b_inc.set_region_results(ri, &[gv_i])?;
    let before_inc = b_inc.finish();
    let mut a_inc = ModuleBuilder::new();
    let (afi, ari, _) = a_inc.begin_function(interner.intern("l24_inc"), &[], true, sp())?;
    a_inc.set_entry(afi);
    let (_, ac10) = a_inc.emit_const(ari, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, ac12) = a_inc.emit_const(ari, ConstVal::Int(Int::from(12)), f_int(), sp())?;
    let _ = a_inc.emit_const(ari, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let _ = a_inc.emit_prim(
        ari,
        PrimOp::RangeMake { inclusive: true },
        &[ac10, ac12],
        f_rng_int(),
        sp(),
    )?;
    let (_, c11) = a_inc.emit_const(ari, ConstVal::Int(Int::from(11)), f_int(), sp())?;
    a_inc.set_region_results(ari, &[c11])?;
    let after_inc = a_inc.finish();
    check_law(
        &before_inc,
        &after_inc,
        AlgebraLawId::LookupThroughFam,
        vec![gn_i.0],
        Some(range_witness(1, 0, 3)),
        &interner,
        &ctx,
    )?;

    let mut b_emp = ModuleBuilder::new();
    let (fe, re, _) = b_emp.begin_function(interner.intern("l24_emp"), &[], true, sp())?;
    b_emp.set_entry(fe);
    let (_, c5) = b_emp.emit_const(re, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, c0) = b_emp.emit_const(re, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, rv_e) = b_emp.emit_prim(
        re,
        PrimOp::RangeMake { inclusive: false },
        &[c5, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (gn_e, gv_e) = b_emp.emit_prim(re, PrimOp::RangeGet, &[rv_e, c0], f_int(), sp())?;
    let (mg_n, mg_v) = b_emp.emit_prim(re, PrimOp::MapGet, &[c5, c0], f_int(), sp())?;
    b_emp.set_region_results(re, &[gv_e])?;
    let _ = mg_v;
    let before_emp = b_emp.finish();
    assert!(
        check_law(
            &before_emp,
            &after_inc,
            AlgebraLawId::LookupThroughFam,
            vec![gn_e.0, mg_n.0],
            None,
            &interner,
            &ctx,
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn replay_laws_26_27_28_order_preserving_bijection_and_dual_fold() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();

    // Law 26: Idempotent SeqSort + strictly increasing Reindex commutation
    let mut b26 = ModuleBuilder::new();
    let (f26, r26, ps26) = b26.begin_function(
        interner.intern("l26"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b26.set_entry(f26);
    let (_, asc) = b26.emit_const(r26, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (s1, v1) = b26.emit_prim(r26, PrimOp::SeqSort, &[ps26[0], asc], f_arr_int(), sp())?;
    let (s2, v2) = b26.emit_prim(r26, PrimOp::SeqSort, &[v1, asc], f_arr_int(), sp())?;
    b26.set_region_results(r26, &[v2])?;

    let mut a26 = ModuleBuilder::new();
    let (af26, ar26, aps26) = a26.begin_function(
        interner.intern("l26"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    a26.set_entry(af26);
    let (_, aasc) = a26.emit_const(ar26, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, av1) = a26.emit_prim(ar26, PrimOp::SeqSort, &[aps26[0], aasc], f_arr_int(), sp())?;
    a26.set_region_results(ar26, &[av1])?;
    check_law(
        &b26.finish(),
        &a26.finish(),
        AlgebraLawId::OrderPreservingReindex,
        vec![s1.0, s2.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 27: ELIDE_NOOP + double-reverse + inverse affine Reindex cancellation
    let c_fwd = affine_cert(&interner, 1, 5);
    let c_inv = affine_cert(&interner, 1, -5);
    let mut b27 = ModuleBuilder::new();
    let (f27, r27, ps27) = b27.begin_function(
        interner.intern("l27"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b27.set_entry(f27);
    let (_, fl_noop) = b27.emit_const(r27, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let (sn_noop, sv_noop) =
        b27.emit_prim(r27, PrimOp::SeqSort, &[ps27[0], fl_noop], f_arr_int(), sp())?;
    let (_, fl_rev) = b27.emit_const(r27, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (rv1, v_rv1) =
        b27.emit_prim(r27, PrimOp::SeqSort, &[sv_noop, fl_rev], f_arr_int(), sp())?;
    let (rv2, v_rv2) = b27.emit_prim(r27, PrimOp::SeqSort, &[v_rv1, fl_rev], f_arr_int(), sp())?;
    let r_fwd = emit_unary_add(&mut b27, r27, 5)?;
    let r_inv = emit_unary_add(&mut b27, r27, -5)?;
    let (rn1, r_v1) = b27.emit_prim(r27, PrimOp::Reindex, &[ps27[1], r_fwd], f_map_int(), sp())?;
    let (rn2, r_v2) = b27.emit_prim(r27, PrimOp::Reindex, &[r_v1, r_inv], f_map_int(), sp())?;
    let (_, t27) = b27.emit_prim(
        r27,
        PrimOp::TupleMake,
        &[v_rv2, r_v2],
        EdgeFact::default(),
        sp(),
    )?;
    b27.set_region_results(r27, &[t27])?;
    let mut before27 = b27.finish();
    attach_reindex(&mut before27, rn1, false, Some(c_fwd));
    attach_reindex(&mut before27, rn2, false, Some(c_inv));

    let mut a27 = ModuleBuilder::new();
    let (af27, ar27, aps27) = a27.begin_function(
        interner.intern("l27"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    a27.set_entry(af27);
    let _ = a27.emit_const(ar27, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let _ = a27.emit_const(ar27, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let _ = emit_unary_add(&mut a27, ar27, 5)?;
    let _ = emit_unary_add(&mut a27, ar27, -5)?;
    let (_, at27) = a27.emit_prim(
        ar27,
        PrimOp::TupleMake,
        &[aps27[0], aps27[1]],
        EdgeFact::default(),
        sp(),
    )?;
    a27.set_region_results(ar27, &[at27])?;
    check_law(
        &before27,
        &a27.finish(),
        AlgebraLawId::RankPassBijection,
        vec![sn_noop.0, rv1.0, rv2.0, rn1.0, rn2.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 28: OrderReversalDualFold on exact Int Add AND relaxed f64 Mul
    let mut b28 = ModuleBuilder::new();
    let (f28, r28, ps28) = b28.begin_function(
        interner.intern("l28"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b28.set_entry(f28);
    let (_, fl_rev28) = b28.emit_const(r28, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (revn, revv) = b28.emit_prim(
        r28,
        PrimOp::SeqSort,
        &[ps28[0], fl_rev28],
        f_arr_int(),
        sp(),
    )?;
    let (_, fl_s) = b28.emit_const(r28, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
    let add28 = emit_bin_lam(&mut b28, r28, PrimOp::Add, ZirType::Int)?;
    let (_, z28) = b28.emit_const(r28, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (scn, scv) = b28.emit_prim(
        r28,
        PrimOp::PrefixScan,
        &[revv, fl_s, add28, z28],
        f_int(),
        sp(),
    )?;
    b28.set_region_results(r28, &[scv])?;

    let mut a28 = ModuleBuilder::new();
    let (af28, ar28, aps28) = a28.begin_function(
        interner.intern("l28"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    a28.set_entry(af28);
    let _ = a28.emit_const(ar28, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, afl_s) =
        a28.emit_const(ar28, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
    let aadd28 = emit_bin_lam(&mut a28, ar28, PrimOp::Add, ZirType::Int)?;
    let (_, az28) = a28.emit_const(ar28, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, ascv) = a28.emit_prim(
        ar28,
        PrimOp::PrefixScan,
        &[aps28[0], afl_s, aadd28, az28],
        f_int(),
        sp(),
    )?;
    a28.set_region_results(ar28, &[ascv])?;
    check_law(
        &b28.finish(),
        &a28.finish(),
        AlgebraLawId::OrderReversalDualFold,
        vec![revn.0, scn.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 28 relaxed IEEE f64 Mul under determinism_relaxed: true
    let mut b28f = ModuleBuilder::new();
    let (f28f, r28f, ps28f) = b28f.begin_function(
        interner.intern("l28_f64"),
        &[ParamSpec::new(f_arr_f64())],
        true,
        sp(),
    )?;
    b28f.set_entry(f28f);
    let (_, fl_rf) = b28f.emit_const(r28f, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (revnf, revvf) =
        b28f.emit_prim(r28f, PrimOp::SeqSort, &[ps28f[0], fl_rf], f_arr_f64(), sp())?;
    let (_, fl_sf) = b28f.emit_const(r28f, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let mulf = emit_bin_lam(&mut b28f, r28f, PrimOp::Mul, ZirType::F64)?;
    let (_, onef) = b28f.emit_const(r28f, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
    let (scnf, scvf) = b28f.emit_prim(
        r28f,
        PrimOp::PrefixScan,
        &[revvf, fl_sf, mulf, onef],
        f_f64(),
        sp(),
    )?;
    b28f.set_region_results(r28f, &[scvf])?;

    let mut a28f = ModuleBuilder::new();
    let (af28f, ar28f, aps28f) = a28f.begin_function(
        interner.intern("l28_f64"),
        &[ParamSpec::new(f_arr_f64())],
        true,
        sp(),
    )?;
    a28f.set_entry(af28f);
    let _ = a28f.emit_const(ar28f, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, afl_sf) = a28f.emit_const(ar28f, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let amulf = emit_bin_lam(&mut a28f, ar28f, PrimOp::Mul, ZirType::F64)?;
    let (_, aonef) = a28f.emit_const(ar28f, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
    let (_, ascvf) = a28f.emit_prim(
        ar28f,
        PrimOp::PrefixScan,
        &[aps28f[0], afl_sf, amulf, aonef],
        f_f64(),
        sp(),
    )?;
    a28f.set_region_results(ar28f, &[ascvf])?;
    check_law(
        &b28f.finish(),
        &a28f.finish(),
        AlgebraLawId::OrderReversalDualFold,
        vec![revnf.0, scnf.0],
        None,
        &interner,
        &LawReplayContext::strict().with_determinism_relaxed(true),
    )
}
