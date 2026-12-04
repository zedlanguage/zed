//! Independent structural law-replay verification for Group C (Laws 12–18):
//! `FixUnfolding`, `FixFusion`, `GenUnfoldingPeel`, `GenKeyOnlySplit`,
//! `FailureBubbling`, `ElseRecovery`, and `ConditionalCommuting`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Combine, FarkasCert, FarkasStep, Grade, LawReplayContext, LinearIneq,
    LinearProblem, LinearTerm, LinearWitness, RewriteStep, StepJustification, VarDomain,
    VerifyCert, replay_law_cert, replay_law_step,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeId, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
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
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}

fn half_open_witness(k: i64, lo: i64, hi_excl: i64) -> LinearWitness {
    let ki = Int::from(k);
    let loi = Int::from(lo);
    let hii = Int::from(hi_excl);
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::one(),
                    }],
                    bound: ki,
                },
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::from(-1),
                    }],
                    bound: loi.neg(),
                },
            ],
            goal: Some(LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::one(),
                }],
                bound: hii.sub(&Int::one()),
            }),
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

fn build_counter_theta(
    b: &mut ModuleBuilder,
    root: RegionId,
    i0: ValueId,
    acc0: ValueId,
    step_v: i64,
) -> Result<(NodeId, Vec<ValueId>), zed_zir::ZirError> {
    let (body, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, i_next) = b.emit_prim(body, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ten) = b.emit_const(body, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[i_next, ten], f_bool(), sp())?;
    let (_, sc) = b.emit_const(body, ConstVal::Int(Int::from(step_v)), f_int(), sp())?;
    let (_, acc_next) = b.emit_prim(body, PrimOp::Add, &[tp[1], sc], f_int(), sp())?;
    b.set_region_results(body, &[cont, i_next, acc_next])?;
    b.emit_theta(root, body, &[i0, acc0], &[f_int(), f_int()], sp())
}

fn emit_add_lambda(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[ps[0], ps[1]], f_int(), sp())?;
    b.set_region_results(body, &[sum])?;
    Ok(b.emit_lambda(
        root,
        body,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?
    .1)
}

fn emit_unary_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, res) = b.emit_prim(body, PrimOp::Add, &[ps[0], c], f_int(), sp())?;
    b.set_region_results(body, &[res])?;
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

#[test]
fn replay_law12_and_law13_fix_unfolding_and_fix_fusion() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    // Law 12: FixUnfolding
    let mut b12 = ModuleBuilder::new();
    let (f12, r12, _) = b12.begin_function(interner.intern("l12"), &[], true, sp())?;
    b12.set_entry(f12);
    let (_, i0) = b12.emit_const(r12, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tn12, outs12) = build_counter_theta(&mut b12, r12, i0, i0, 2)?;
    b12.set_region_results(r12, &[outs12[1]])?;

    let mut a12 = ModuleBuilder::new();
    let (af12, ar12, _) = a12.begin_function(interner.intern("l12"), &[], true, sp())?;
    a12.set_entry(af12);
    let (_, ai0) = a12.emit_const(ar12, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, aone) = a12.emit_const(ar12, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ai1) = a12.emit_prim(ar12, PrimOp::Add, &[ai0, aone], f_int(), sp())?;
    let (_, aten) = a12.emit_const(ar12, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, acont) = a12.emit_prim(ar12, PrimOp::Lt, &[ai1, aten], f_bool(), sp())?;
    let (_, asc) = a12.emit_const(ar12, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, aacc1) = a12.emit_prim(ar12, PrimOp::Add, &[ai0, asc], f_int(), sp())?;
    let (br_done, dps) = a12.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    a12.set_region_results(br_done, &dps)?;
    let (br_cont, cps) = a12.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, res_outs) = build_counter_theta(&mut a12, br_cont, cps[0], cps[1], 2)?;
    a12.set_region_results(br_cont, &res_outs)?;
    let (_, g_outs) = a12.emit_gamma(
        ar12,
        acont,
        &[ai1, aacc1],
        &[br_done, br_cont],
        &[f_int(), f_int()],
        sp(),
    )?;
    a12.set_region_results(ar12, &[g_outs[1]])?;
    check_law(
        &b12.finish(),
        &a12.finish(),
        AlgebraLawId::FixUnfolding,
        vec![tn12.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 13: FixFusion on two lockstep Theta loops
    let mut b13 = ModuleBuilder::new();
    let (f13, r13, _) = b13.begin_function(interner.intern("l13"), &[], true, sp())?;
    b13.set_entry(f13);
    let (_, z1) = b13.emit_const(r13, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, z2) = b13.emit_const(r13, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (t1, o1) = build_counter_theta(&mut b13, r13, z1, z1, 2)?;
    let (t2, o2) = build_counter_theta(&mut b13, r13, z2, z2, 3)?;
    let (_, sum) = b13.emit_prim(r13, PrimOp::Add, &[o1[1], o2[1]], f_int(), sp())?;
    b13.set_region_results(r13, &[sum])?;

    let mut a13 = ModuleBuilder::new();
    let (af13, ar13, _) = a13.begin_function(interner.intern("l13"), &[], true, sp())?;
    a13.set_entry(af13);
    let (_, az1) = a13.emit_const(ar13, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, az2) = a13.emit_const(ar13, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (fb, fps) = a13.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, o1a) = a13.emit_const(fb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, in1) = a13.emit_prim(fb, PrimOp::Add, &[fps[0], o1a], f_int(), sp())?;
    let (_, t1a) = a13.emit_const(fb, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c1a) = a13.emit_prim(fb, PrimOp::Lt, &[in1, t1a], f_bool(), sp())?;
    let (_, s1a) = a13.emit_const(fb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, a1n) = a13.emit_prim(fb, PrimOp::Add, &[fps[1], s1a], f_int(), sp())?;
    let (_, o2a) = a13.emit_const(fb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, in2) = a13.emit_prim(fb, PrimOp::Add, &[fps[0], o2a], f_int(), sp())?;
    let (_, t2a) = a13.emit_const(fb, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, _) = a13.emit_prim(fb, PrimOp::Lt, &[in2, t2a], f_bool(), sp())?;
    let (_, s2a) = a13.emit_const(fb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, a2n) = a13.emit_prim(fb, PrimOp::Add, &[fps[2], s2a], f_int(), sp())?;
    a13.set_region_results(fb, &[c1a, in1, a1n, a2n])?;
    let (_, fo) = a13.emit_theta(
        ar13,
        fb,
        &[az1, az1, az2],
        &[f_int(), f_int(), f_int()],
        sp(),
    )?;
    let (_, asum) = a13.emit_prim(ar13, PrimOp::Add, &[fo[1], fo[2]], f_int(), sp())?;
    a13.set_region_results(ar13, &[asum])?;
    check_law(
        &b13.finish(),
        &a13.finish(),
        AlgebraLawId::FixFusion,
        vec![t1.0, t2.0],
        None,
        &interner,
        &ctx,
    )
}

#[test]
fn replay_law14_and_law15_gen_peel_and_key_only_split() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    // Law 14a: RangeMake(0..5) peel with exact Farkas witness
    let mut b14 = ModuleBuilder::new();
    let (f14, r14, _) = b14.begin_function(interner.intern("l14"), &[], true, sp())?;
    b14.set_entry(f14);
    let (_, lo) = b14.emit_const(r14, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, hi) = b14.emit_const(r14, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (rn14, rng) = b14.emit_prim(
        r14,
        PrimOp::RangeMake { inclusive: false },
        &[lo, hi],
        f_rng_int(),
        sp(),
    )?;
    let (_, fl) = b14.emit_const(r14, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let add = emit_add_lambda(&mut b14, r14)?;
    let (_, z) = b14.emit_const(r14, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (sn14, sv14) = b14.emit_prim(
        r14,
        PrimOp::PrefixScan,
        &[rng, fl, add, z],
        f_arr_int(),
        sp(),
    )?;
    b14.set_region_results(r14, &[sv14])?;

    let mut a14 = ModuleBuilder::new();
    let (af14, ar14, _) = a14.begin_function(interner.intern("l14"), &[], true, sp())?;
    a14.set_entry(af14);
    let (_, alo) = a14.emit_const(ar14, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, ahi) = a14.emit_const(ar14, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let _ = a14.emit_prim(
        ar14,
        PrimOp::RangeMake { inclusive: false },
        &[alo, ahi],
        f_rng_int(),
        sp(),
    )?;
    let _ = a14.emit_const(ar14, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let aadd = emit_add_lambda(&mut a14, ar14)?;
    let (_, az) = a14.emit_const(ar14, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, lo1) = a14.emit_const(ar14, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, rest) = a14.emit_prim(
        ar14,
        PrimOp::RangeMake { inclusive: false },
        &[lo1, ahi],
        f_rng_int(),
        sp(),
    )?;
    let (_, init1) = a14.emit_apply(
        ar14,
        ApplyTarget::Indirect,
        &[aadd, az, alo],
        &[f_int()],
        sp(),
    )?;
    let (_, head) = a14.emit_prim(ar14, PrimOp::SeqMake, &[init1[0]], f_arr_int(), sp())?;
    let (_, fl2) = a14.emit_const(ar14, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, tail) = a14.emit_prim(
        ar14,
        PrimOp::PrefixScan,
        &[rest, fl2, aadd, init1[0]],
        f_arr_int(),
        sp(),
    )?;
    let (_, asv) = a14.emit_prim(ar14, PrimOp::SeqConcat, &[head, tail], f_arr_int(), sp())?;
    a14.set_region_results(ar14, &[asv])?;
    check_law(
        &b14.finish(),
        &a14.finish(),
        AlgebraLawId::GenUnfoldingPeel,
        vec![rn14.0, sn14.0],
        Some(half_open_witness(0, 0, 5)),
        &interner,
        &ctx,
    )?;

    // Law 14b: Literal ArrayMake peel (no linear witness required)
    let mut b14b = ModuleBuilder::new();
    let (f14b, r14b, _) = b14b.begin_function(interner.intern("l14b"), &[], true, sp())?;
    b14b.set_entry(f14b);
    let (_, e0) = b14b.emit_const(r14b, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, e1) = b14b.emit_const(r14b, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (an14, arr) = b14b.emit_prim(r14b, PrimOp::ArrayMake, &[e0, e1], f_arr_int(), sp())?;
    let (_, flb) = b14b.emit_const(r14b, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let addb = emit_add_lambda(&mut b14b, r14b)?;
    let (_, zb) = b14b.emit_const(r14b, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (sn14b, sv14b) = b14b.emit_prim(
        r14b,
        PrimOp::PrefixScan,
        &[arr, flb, addb, zb],
        f_arr_int(),
        sp(),
    )?;
    b14b.set_region_results(r14b, &[sv14b])?;

    let mut a14b = ModuleBuilder::new();
    let (af14b, ar14b, _) = a14b.begin_function(interner.intern("l14b"), &[], true, sp())?;
    a14b.set_entry(af14b);
    let (_, ae0) = a14b.emit_const(ar14b, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, ae1) = a14b.emit_const(ar14b, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let _ = a14b.emit_prim(ar14b, PrimOp::ArrayMake, &[ae0, ae1], f_arr_int(), sp())?;
    let _ = a14b.emit_const(ar14b, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let aaddb = emit_add_lambda(&mut a14b, ar14b)?;
    let (_, azb) = a14b.emit_const(ar14b, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, rest_a) = a14b.emit_prim(ar14b, PrimOp::ArrayMake, &[ae1], f_arr_int(), sp())?;
    let (_, init1b) = a14b.emit_apply(
        ar14b,
        ApplyTarget::Indirect,
        &[aaddb, azb, ae0],
        &[f_int()],
        sp(),
    )?;
    let (_, head_b) = a14b.emit_prim(ar14b, PrimOp::SeqMake, &[init1b[0]], f_arr_int(), sp())?;
    let (_, fl2b) = a14b.emit_const(ar14b, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, tail_b) = a14b.emit_prim(
        ar14b,
        PrimOp::PrefixScan,
        &[rest_a, fl2b, aaddb, init1b[0]],
        f_arr_int(),
        sp(),
    )?;
    let (_, asvb) = a14b.emit_prim(
        ar14b,
        PrimOp::SeqConcat,
        &[head_b, tail_b],
        f_arr_int(),
        sp(),
    )?;
    a14b.set_region_results(ar14b, &[asvb])?;
    check_law(
        &b14b.finish(),
        &a14b.finish(),
        AlgebraLawId::GenUnfoldingPeel,
        vec![an14.0, sn14b.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 15: GenKeyOnlySplit strips unused pure val_fn under ArrayLen
    let mut b15 = ModuleBuilder::new();
    let (f15, r15, ps15) = b15.begin_function(
        interner.intern("l15"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b15.set_entry(f15);
    let kf = emit_unary_lambda(&mut b15, r15, 1)?;
    let vf = emit_unary_lambda(&mut b15, r15, 2)?;
    let (rn15, rv15) =
        b15.emit_prim(r15, PrimOp::Reindex, &[ps15[0], kf, vf], f_arr_int(), sp())?;
    let (ln15, lv15) = b15.emit_prim(r15, PrimOp::ArrayLen, &[rv15], f_int(), sp())?;
    b15.set_region_results(r15, &[lv15])?;
    let mut c15 = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
        sub_witnesses: Vec::new(),
    };
    c15.digest = alpha_hash_cert(&c15, &interner);
    let mut before15 = b15.finish();
    before15.remaps.push(NodeRemapInfo {
        node: rn15,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(c15.clone()),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let mut a15 = ModuleBuilder::new();
    let (af15, ar15, aps15) = a15.begin_function(
        interner.intern("l15"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    a15.set_entry(af15);
    let akf = emit_unary_lambda(&mut a15, ar15, 1)?;
    let _ = emit_unary_lambda(&mut a15, ar15, 2)?;
    let (arn15, arv15) =
        a15.emit_prim(ar15, PrimOp::Reindex, &[aps15[0], akf], f_arr_int(), sp())?;
    let (_, alv15) = a15.emit_prim(ar15, PrimOp::ArrayLen, &[arv15], f_int(), sp())?;
    a15.set_region_results(ar15, &[alv15])?;
    let mut after15 = a15.finish();
    after15.remaps.push(NodeRemapInfo {
        node: arn15,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(c15),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    check_law(
        &before15,
        &after15,
        AlgebraLawId::GenKeyOnlySplit,
        vec![rn15.0, ln15.0],
        None,
        &interner,
        &ctx,
    )
}

#[test]
fn replay_laws_16_17_18_bubbling_else_recovery_and_gamma() -> TestResult {
    let mut interner = Interner::new();
    let err_sym = interner.intern("boom");
    let ctx = LawReplayContext::strict();

    // Law 16: Chained 2-node FailureBubbling (Add(#boom, x) -> #boom, Mul(#boom, #boom) -> #boom)
    let mut b16 = ModuleBuilder::new();
    let (f16, r16, ps16) = b16.begin_function(
        interner.intern("l16"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b16.set_entry(f16);
    let (_, fail) = b16.emit_const(
        r16,
        ConstVal::Atom(err_sym),
        EdgeFact::typed(ZirType::Atom(Some(err_sym))),
        sp(),
    )?;
    let (n16a, v16a) = b16.emit_prim(
        r16,
        PrimOp::Add,
        &[fail, ps16[0]],
        EdgeFact::default(),
        sp(),
    )?;
    let (n16b, v16b) = b16.emit_prim(r16, PrimOp::Mul, &[v16a, fail], EdgeFact::default(), sp())?;
    b16.set_region_results(r16, &[v16b])?;

    let mut a16 = ModuleBuilder::new();
    let (af16, ar16, _) = a16.begin_function(
        interner.intern("l16"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    a16.set_entry(af16);
    let (_, afail) = a16.emit_const(
        ar16,
        ConstVal::Atom(err_sym),
        EdgeFact::typed(ZirType::Atom(Some(err_sym))),
        sp(),
    )?;
    a16.set_region_results(ar16, &[afail])?;
    check_law(
        &b16.finish(),
        &a16.finish(),
        AlgebraLawId::FailureBubbling,
        vec![n16a.0, n16b.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 17: ElseRecovery (both atom-matching handler AND non-failing pure body)
    let mut b17 = ModuleBuilder::new();
    let (f17, r17, ps17) = b17.begin_function(
        interner.intern("l17"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b17.set_entry(f17);
    let (eb1, _) = b17.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    let (_, b_fail) = b17.emit_const(
        eb1,
        ConstVal::Atom(err_sym),
        EdgeFact::typed(ZirType::Atom(Some(err_sym))),
        sp(),
    )?;
    b17.set_region_results(eb1, &[b_fail])?;
    let (eh1, eh1_p) = b17.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_sym)))),
            ParamSpec::new(f_int()),
        ],
    )?;
    b17.set_region_results(eh1, &[eh1_p[1]])?;
    let (en1, ev1) = b17.emit_else_handle(
        r17,
        eb1,
        &[ElseArm {
            atom: err_sym,
            handler: eh1,
        }],
        None,
        &[ps17[0]],
        &[f_int()],
        sp(),
    )?;
    let (eb2, eb2_p) = b17.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b17.set_region_results(eb2, &[eb2_p[0]])?;
    let (edef, edef_p) = b17.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default()), ParamSpec::new(f_int())],
    )?;
    b17.set_region_results(edef, &[edef_p[1]])?;
    let (en2, ev2) =
        b17.emit_else_handle(r17, eb2, &[], Some(edef), &[ev1[0]], &[f_int()], sp())?;
    b17.set_region_results(r17, &[ev2[0]])?;

    let mut a17 = ModuleBuilder::new();
    let (af17, ar17, aps17) = a17.begin_function(
        interner.intern("l17"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    a17.set_entry(af17);
    let _ = a17.emit_const(
        ar17,
        ConstVal::Atom(err_sym),
        EdgeFact::typed(ZirType::Atom(Some(err_sym))),
        sp(),
    )?;
    a17.set_region_results(ar17, &[aps17[0]])?;
    check_law(
        &b17.finish(),
        &a17.finish(),
        AlgebraLawId::ElseRecovery,
        vec![en1.0, en2.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 18a: Constant-condition Gamma elim (Bool + Int)
    let mut b18a = ModuleBuilder::new();
    let (f18a, r18a, ps18a) = b18a.begin_function(
        interner.intern("l18a"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b18a.set_entry(f18a);
    let (_, t_c) = b18a.emit_const(r18a, ConstVal::Bool(true), f_bool(), sp())?;
    let (g0, gp0) = b18a.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b18a.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b18a.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, c9) = b18a.emit_const(g1, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, g1_add) = b18a.emit_prim(g1, PrimOp::Add, &[gp1[0], c9], f_int(), sp())?;
    b18a.set_region_results(g1, &[g1_add])?;
    let (gn18a, gv18a) = b18a.emit_gamma(r18a, t_c, &[ps18a[0]], &[g0, g1], &[f_int()], sp())?;
    b18a.set_region_results(r18a, &[gv18a[0]])?;

    let mut a18a = ModuleBuilder::new();
    let (af18a, ar18a, aps18a) = a18a.begin_function(
        interner.intern("l18a"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    a18a.set_entry(af18a);
    let _ = a18a.emit_const(ar18a, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, ac9) = a18a.emit_const(ar18a, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, aadd) = a18a.emit_prim(ar18a, PrimOp::Add, &[aps18a[0], ac9], f_int(), sp())?;
    a18a.set_region_results(ar18a, &[aadd])?;
    check_law(
        &b18a.finish(),
        &a18a.finish(),
        AlgebraLawId::ConditionalCommuting,
        vec![gn18a.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 18b: Strict pure context Add(Gamma(cond), 5) commuted into 2-branch Gamma
    let mut b18b = ModuleBuilder::new();
    let (f18b, r18b, ps18b) = b18b.begin_function(
        interner.intern("l18b"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b18b.set_entry(f18b);
    let (gb0, _) = b18b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, c1) = b18b.emit_const(gb0, ConstVal::Int(Int::one()), f_int(), sp())?;
    b18b.set_region_results(gb0, &[c1])?;
    let (gb1, gbp1) = b18b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b18b.set_region_results(gb1, &[gbp1[0]])?;
    let (gn18b, gv18b) =
        b18b.emit_gamma(r18b, ps18b[0], &[ps18b[1]], &[gb0, gb1], &[f_int()], sp())?;
    let (_, five) = b18b.emit_const(r18b, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (en18b, ev18b) = b18b.emit_prim(r18b, PrimOp::Add, &[gv18b[0], five], f_int(), sp())?;
    b18b.set_region_results(r18b, &[ev18b])?;

    let mut a18b = ModuleBuilder::new();
    let (af18b, ar18b, aps18b) = a18b.begin_function(
        interner.intern("l18b"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    a18b.set_entry(af18b);
    let (_, afive) = a18b.emit_const(ar18b, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (agb0, _) = a18b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, ac1) = a18b.emit_const(agb0, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, a0) = a18b.emit_prim(agb0, PrimOp::Add, &[ac1, afive], f_int(), sp())?;
    a18b.set_region_results(agb0, &[a0])?;
    let (agb1, agbp1) = a18b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, a1) = a18b.emit_prim(agb1, PrimOp::Add, &[agbp1[0], afive], f_int(), sp())?;
    a18b.set_region_results(agb1, &[a1])?;
    let (_, agv) = a18b.emit_gamma(
        ar18b,
        aps18b[0],
        &[aps18b[1]],
        &[agb0, agb1],
        &[f_int()],
        sp(),
    )?;
    a18b.set_region_results(ar18b, &[agv[0]])?;
    check_law(
        &b18b.finish(),
        &a18b.finish(),
        AlgebraLawId::ConditionalCommuting,
        vec![gn18b.0, en18b.0],
        None,
        &interner,
        &ctx,
    )
}
