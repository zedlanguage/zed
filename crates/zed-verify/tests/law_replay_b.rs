//! Independent structural law-replay verification for Group B (Laws 7–11),
//! multi-step chains replayed directly without intermediate snapshots
//! (`replay_law_cert`), trace replay (`replay_law_trace`), and binary codec
//! round-trips.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Combine, FarkasCert, FarkasStep, Grade, LawReplayContext, LinearIneq,
    LinearProblem, LinearTerm, LinearWitness, RewriteStep, StepJustification, VarDomain,
    VerifyCert, decode_verify_cert, encode_verify_cert, replay_law_cert, replay_law_step,
    replay_law_trace,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval,
    LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo, ParamSpec, PrimOp, RegionId,
    RegionKind, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert, alpha_hash_module,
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
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_set_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Bool)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn id_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn attach_reindex(m: &mut ZirModule, node: NodeId, has_val_fn: bool, interner: &Interner) {
    m.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn,
        },
        cert: Some(id_cert(interner)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

fn emit_id_lambda(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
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

fn emit_affine_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    slope: i64,
    offset: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, sc) = b.emit_const(body, ConstVal::Int(Int::from(slope)), f_int(), sp())?;
    let (_, oc) = b.emit_const(body, ConstVal::Int(Int::from(offset)), f_int(), sp())?;
    let (_, scaled) = b.emit_prim(body, PrimOp::Mul, &[ps[0], sc], f_int(), sp())?;
    let (_, res) = b.emit_prim(body, PrimOp::Add, &[scaled, oc], f_int(), sp())?;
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

fn emit_bin_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, zed_zir::ZirError> {
    let fact = EdgeFact::typed(ty.clone());
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(fact.clone()), ParamSpec::new(fact.clone())],
    )?;
    let (_, res) = b.emit_prim(body, op, &[ps[0], ps[1]], fact, sp())?;
    b.set_region_results(body, &[res])?;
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

fn nonzero_witness(val: i64) -> LinearWitness {
    let n = Int::from(val);
    let (coeff, prem_bound) = if n.is_positive() {
        (Int::from(-1), n.neg())
    } else {
        (Int::one(), n)
    };
    let terms = vec![LinearTerm { var: 0, coeff }];
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq {
                terms: terms.clone(),
                bound: prem_bound,
            }],
            goal: Some(LinearIneq {
                terms,
                bound: Int::from(-1),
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

fn check_single_step(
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
    let roundtrip = decode_verify_cert(&encode_verify_cert(&cert))?;
    assert_eq!(roundtrip, cert);
    assert_eq!(
        replay_law_cert(before, after, &roundtrip, interner, ctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_trace(before, &[after], &roundtrip, interner, ctx)?,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn replay_laws_07_08_09_empty_singleton_and_disjoint_fold() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    // Law 7: EmptyFold on collection ArrayMake
    let mut b7 = ModuleBuilder::new();
    let (f7, r7, _) = b7.begin_function(interner.intern("l07"), &[], true, sp())?;
    b7.set_entry(f7);
    let (_, emp) = b7.emit_prim(r7, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, fl) = b7.emit_const(r7, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_bin_lambda(&mut b7, r7, PrimOp::Add, ZirType::Int)?;
    let (_, z) = b7.emit_const(r7, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    let (sn7, sv7) = b7.emit_prim(
        r7,
        PrimOp::PrefixScan,
        &[emp, fl, step, z],
        f_arr_int(),
        sp(),
    )?;
    b7.set_region_results(r7, &[sv7])?;

    let mut a7 = ModuleBuilder::new();
    let (af7, ar7, _) = a7.begin_function(interner.intern("l07"), &[], true, sp())?;
    a7.set_entry(af7);
    let _ = a7.emit_prim(ar7, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let _ = a7.emit_const(ar7, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let _ = emit_bin_lambda(&mut a7, ar7, PrimOp::Add, ZirType::Int)?;
    let _ = a7.emit_const(ar7, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    let (_, a_emp) = a7.emit_prim(ar7, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    a7.set_region_results(ar7, &[a_emp])?;
    check_single_step(
        &b7.finish(),
        &a7.finish(),
        AlgebraLawId::EmptyFold,
        vec![sn7.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 8a + 8b: SingletonFold collection-scan exact identity + single-trip Theta
    let mut b8 = ModuleBuilder::new();
    let (f8, r8, ps8) = b8.begin_function(
        interner.intern("l08"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b8.set_entry(f8);
    let (_, s_arr) = b8.emit_prim(r8, PrimOp::ArrayMake, &[ps8[0]], f_arr_int(), sp())?;
    let (_, fl8) = b8.emit_const(r8, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let add8 = emit_bin_lambda(&mut b8, r8, PrimOp::Add, ZirType::Int)?;
    let (_, z0) = b8.emit_const(r8, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (sn8, sv8) = b8.emit_prim(
        r8,
        PrimOp::PrefixScan,
        &[s_arr, fl8, add8, z0],
        f_arr_int(),
        sp(),
    )?;
    let (tb, tps) = b8.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_arr_int())])?;
    let (_, ffalse) = b8.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, len_t) = b8.emit_prim(tb, PrimOp::ArrayLen, &[tps[0]], f_int(), sp())?;
    b8.set_region_results(tb, &[ffalse, len_t])?;
    let (tn8, tout) = b8.emit_theta(r8, tb, &[sv8], &[f_int()], sp())?;
    b8.set_region_results(r8, &[tout[0]])?;

    let mut a8 = ModuleBuilder::new();
    let (af8, ar8, aps8) = a8.begin_function(
        interner.intern("l08"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    a8.set_entry(af8);
    let _ = a8.emit_prim(ar8, PrimOp::ArrayMake, &[aps8[0]], f_arr_int(), sp())?;
    let _ = a8.emit_const(ar8, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let _ = emit_bin_lambda(&mut a8, ar8, PrimOp::Add, ZirType::Int)?;
    let _ = a8.emit_const(ar8, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, a_sing) = a8.emit_prim(ar8, PrimOp::ArrayMake, &[aps8[0]], f_arr_int(), sp())?;
    let _ = a8.emit_const(ar8, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, alen) = a8.emit_prim(ar8, PrimOp::ArrayLen, &[a_sing], f_int(), sp())?;
    a8.set_region_results(ar8, &[alen])?;
    check_single_step(
        &b8.finish(),
        &a8.finish(),
        AlgebraLawId::SingletonFold,
        vec![sn8.0, tn8.0],
        None,
        &interner,
        &ctx,
    )?;

    let emit_gt = |b: &mut ModuleBuilder,
                   rid: RegionId,
                   arr: ValueId,
                   z_v: ValueId,
                   op: PrimOp,
                   ty: ZirType|
     -> Result<(NodeId, ValueId), zed_zir::ZirError> {
        let af = EdgeFact::typed(ZirType::Array(Box::new(ty.clone())));
        let tf = EdgeFact::typed(ty);
        let (_, lv) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cond) = b.emit_prim(rid, PrimOp::Lt, &[c0, lv], f_bool(), sp())?;
        let (be, pe) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(af.clone()), ParamSpec::new(tf.clone())],
        )?;
        b.set_region_results(be, &[pe[1]])?;
        let (bl, pl) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(af), ParamSpec::new(tf.clone())],
        )?;
        let (_, ll) = b.emit_prim(bl, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
        let (_, l0) = b.emit_const(bl, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(tf.clone())],
        )?;
        let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], tf.clone(), sp())?;
        let (_, ac) = b.emit_prim(tb, op, &[tp[1], el], tf.clone(), sp())?;
        let (_, o1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, i1) = b.emit_prim(tb, PrimOp::Add, &[tp[0], o1], f_int(), sp())?;
        let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[i1, ll], f_bool(), sp())?;
        b.set_region_results(tb, &[tc, i1, ac])?;
        let (_, to) = b.emit_theta(bl, tb, &[l0, pl[1]], &[f_int(), tf.clone()], sp())?;
        b.set_region_results(bl, &[to[1]])?;
        let (gn, go) = b.emit_gamma(rid, cond, &[arr, z_v], &[be, bl], &[tf], sp())?;
        Ok((gn, go[0]))
    };

    // Law 9: FoldDisjointUnion (canonical Gamma+Theta Int Add over ArrayConcat + relaxed f64 Add)
    let mut b9 = ModuleBuilder::new();
    let (f9, r9, ps9) = b9.begin_function(
        interner.intern("l09"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b9.set_entry(f9);
    let (un9, cat9) = b9.emit_prim(
        r9,
        PrimOp::ArrayConcat,
        &[ps9[0], ps9[1]],
        f_arr_int(),
        sp(),
    )?;
    let (_, z9) = b9.emit_const(r9, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (gn9, gv9) = emit_gt(&mut b9, r9, cat9, z9, PrimOp::Add, ZirType::Int)?;
    b9.set_region_results(r9, &[gv9])?;

    let mut a9 = ModuleBuilder::new();
    let (af9, ar9, aps9) = a9.begin_function(
        interner.intern("l09"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    a9.set_entry(af9);
    let (_, acat9) = a9.emit_prim(
        ar9,
        PrimOp::ArrayConcat,
        &[aps9[0], aps9[1]],
        f_arr_int(),
        sp(),
    )?;
    let (_, az9) = a9.emit_const(ar9, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, alv9) = a9.emit_prim(ar9, PrimOp::ArrayLen, &[acat9], f_int(), sp())?;
    let (_, ac09) = a9.emit_const(ar9, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let _ = a9.emit_prim(ar9, PrimOp::Lt, &[ac09, alv9], f_bool(), sp())?;
    let (_, fa) = emit_gt(&mut a9, ar9, aps9[0], az9, PrimOp::Add, ZirType::Int)?;
    let (_, fb) = emit_gt(&mut a9, ar9, aps9[1], az9, PrimOp::Add, ZirType::Int)?;
    let (_, comb) = a9.emit_prim(ar9, PrimOp::Add, &[fa, fb], f_int(), sp())?;
    a9.set_region_results(ar9, &[comb])?;
    check_single_step(
        &b9.finish(),
        &a9.finish(),
        AlgebraLawId::FoldDisjointUnion,
        vec![un9.0, gn9.0],
        None,
        &interner,
        &ctx,
    )?;

    // Relaxed IEEE f64 Add with exact identity `-0.0`
    let mut bf = ModuleBuilder::new();
    let (ff, rf, psf) = bf.begin_function(
        interner.intern("l09_f64"),
        &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_arr_f64())],
        true,
        sp(),
    )?;
    bf.set_entry(ff);
    let (unf, catf) = bf.emit_prim(
        rf,
        PrimOp::ArrayConcat,
        &[psf[0], psf[1]],
        f_arr_f64(),
        sp(),
    )?;
    let (_, zf) = bf.emit_const(rf, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
    let (gnf, gvf) = emit_gt(&mut bf, rf, catf, zf, PrimOp::Add, ZirType::F64)?;
    bf.set_region_results(rf, &[gvf])?;

    let mut af_b = ModuleBuilder::new();
    let (aff, arf, apsf) = af_b.begin_function(
        interner.intern("l09_f64"),
        &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_arr_f64())],
        true,
        sp(),
    )?;
    af_b.set_entry(aff);
    let (_, acatf) = af_b.emit_prim(
        arf,
        PrimOp::ArrayConcat,
        &[apsf[0], apsf[1]],
        f_arr_f64(),
        sp(),
    )?;
    let (_, azf) = af_b.emit_const(arf, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
    let (_, alvf) = af_b.emit_prim(arf, PrimOp::ArrayLen, &[acatf], f_int(), sp())?;
    let (_, ac0f) = af_b.emit_const(arf, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let _ = af_b.emit_prim(arf, PrimOp::Lt, &[ac0f, alvf], f_bool(), sp())?;
    let (_, ffa) = emit_gt(&mut af_b, arf, apsf[0], azf, PrimOp::Add, ZirType::F64)?;
    let (_, ffb) = emit_gt(&mut af_b, arf, apsf[1], azf, PrimOp::Add, ZirType::F64)?;
    let (_, combf) = af_b.emit_prim(arf, PrimOp::Add, &[ffa, ffb], f_f64(), sp())?;
    af_b.set_region_results(arf, &[combf])?;
    let _ = (f_set_int(), f_set_bool());
    check_single_step(
        &bf.finish(),
        &af_b.finish(),
        AlgebraLawId::FoldDisjointUnion,
        vec![unf.0, gnf.0],
        None,
        &interner,
        &LawReplayContext::strict().with_determinism_relaxed(true),
    )
}

#[test]
fn replay_laws_10_11_and_multi_step_chain_without_intermediates() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();
    // Law 10: MapReduceFusion
    let mut b10 = ModuleBuilder::new();
    let (f10, r10, ps10) = b10.begin_function(
        interner.intern("l10"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b10.set_entry(f10);
    let id10 = emit_id_lambda(&mut b10, r10)?;
    let vfn10 = emit_affine_lambda(&mut b10, r10, 2, 1)?;
    let (rn10, rv10) = b10.emit_prim(
        r10,
        PrimOp::Reindex,
        &[ps10[0], id10, vfn10],
        f_arr_int(),
        sp(),
    )?;
    let (_, fl10) = b10.emit_const(r10, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
    let add10 = emit_bin_lambda(&mut b10, r10, PrimOp::Add, ZirType::Int)?;
    let (_, z10) = b10.emit_const(r10, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (sn10, sv10) = b10.emit_prim(
        r10,
        PrimOp::PrefixScan,
        &[rv10, fl10, add10, z10],
        f_int(),
        sp(),
    )?;
    b10.set_region_results(r10, &[sv10])?;
    let mut before10 = b10.finish();
    attach_reindex(&mut before10, rn10, true, &interner);

    let mut a10 = ModuleBuilder::new();
    let (af10, ar10, aps10) = a10.begin_function(
        interner.intern("l10"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    a10.set_entry(af10);
    let _ = emit_id_lambda(&mut a10, ar10)?;
    let avfn = emit_affine_lambda(&mut a10, ar10, 2, 1)?;
    let _ = a10.emit_const(ar10, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
    let aadd = emit_bin_lambda(&mut a10, ar10, PrimOp::Add, ZirType::Int)?;
    let (_, az10) = a10.emit_const(ar10, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (fb10, fps10) = a10.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(EdgeFact::default()),
            ParamSpec::new(EdgeFact::default()),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            })),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            })),
        ],
    )?;
    let (_, mapped) = a10.emit_apply(
        fb10,
        ApplyTarget::Indirect,
        &[fps10[2], fps10[1]],
        &[EdgeFact::default()],
        sp(),
    )?;
    let (_, stepped) = a10.emit_apply(
        fb10,
        ApplyTarget::Indirect,
        &[fps10[3], fps10[0], mapped[0]],
        &[EdgeFact::default()],
        sp(),
    )?;
    a10.set_region_results(fb10, &[stepped[0]])?;
    let (_, fused_lam) = a10.emit_lambda(
        ar10,
        fb10,
        2,
        1,
        &[avfn, aadd],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Unknown, ZirType::Unknown],
            results: vec![ZirType::Unknown],
        }),
        sp(),
    )?;
    let (_, afl_clear) = a10.emit_const(ar10, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, asv10) = a10.emit_prim(
        ar10,
        PrimOp::PrefixScan,
        &[aps10[0], afl_clear, fused_lam, az10],
        f_int(),
        sp(),
    )?;
    a10.set_region_results(ar10, &[asv10])?;
    check_single_step(
        &before10,
        &a10.finish(),
        AlgebraLawId::MapReduceFusion,
        vec![rn10.0, sn10.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 11: DeadPruning on Div(x, 3) + interval-proved nonzero Mod/Div
    let pos_iv = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval {
                lo: Some(Int::from(2)),
                hi: Some(Int::from(10)),
            }),
            ..DomainSummary::default()
        }),
        ..EdgeFact::default()
    };
    let neg_iv = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval {
                lo: Some(Int::from(-8)),
                hi: Some(Int::from(-3)),
            }),
            ..DomainSummary::default()
        }),
        ..EdgeFact::default()
    };
    let mut b11 = ModuleBuilder::new();
    let (f11, r11, ps11) = b11.begin_function(
        interner.intern("l11"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(pos_iv.clone()),
            ParamSpec::new(neg_iv.clone()),
        ],
        true,
        sp(),
    )?;
    b11.set_entry(f11);
    let (c3n, c3) = b11.emit_const(r11, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (d1n, _) = b11.emit_prim(r11, PrimOp::Div, &[ps11[0], c3], f_int(), sp())?;
    let (d2n, _) = b11.emit_prim(r11, PrimOp::Mod, &[ps11[0], ps11[1]], f_int(), sp())?;
    let (d3n, _) = b11.emit_prim(r11, PrimOp::Div, &[ps11[0], ps11[2]], f_int(), sp())?;
    b11.set_region_results(r11, &[ps11[0]])?;

    let b11_mod = b11.finish();
    let mut s1_b = ModuleBuilder::new();
    let (sf1, sr1, sps1) = s1_b.begin_function(
        interner.intern("l11"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(pos_iv.clone()),
            ParamSpec::new(neg_iv.clone()),
        ],
        true,
        sp(),
    )?;
    s1_b.set_entry(sf1);
    let (d2_s1, _) = s1_b.emit_prim(sr1, PrimOp::Mod, &[sps1[0], sps1[1]], f_int(), sp())?;
    let (_, _) = s1_b.emit_prim(sr1, PrimOp::Div, &[sps1[0], sps1[2]], f_int(), sp())?;
    s1_b.set_region_results(sr1, &[sps1[0]])?;
    let s1_mod = s1_b.finish();

    let mut s2_b = ModuleBuilder::new();
    let (sf2, sr2, sps2) = s2_b.begin_function(
        interner.intern("l11"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(pos_iv.clone()),
            ParamSpec::new(neg_iv.clone()),
        ],
        true,
        sp(),
    )?;
    s2_b.set_entry(sf2);
    let (d3_s2, _) = s2_b.emit_prim(sr2, PrimOp::Div, &[sps2[0], sps2[2]], f_int(), sp())?;
    s2_b.set_region_results(sr2, &[sps2[0]])?;
    let s2_mod = s2_b.finish();

    let mut a11 = ModuleBuilder::new();
    let (af11, ar11, aps11) = a11.begin_function(
        interner.intern("l11"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(pos_iv),
            ParamSpec::new(neg_iv),
        ],
        true,
        sp(),
    )?;
    a11.set_entry(af11);
    a11.set_region_results(ar11, &[aps11[0]])?;
    let a11_mod = a11.finish();
    let (hb11, hs1, hs2, ha11) = (
        alpha_hash_module(&b11_mod, &interner)?,
        alpha_hash_module(&s1_mod, &interner)?,
        alpha_hash_module(&s2_mod, &interner)?,
        alpha_hash_module(&a11_mod, &interner)?,
    );
    // Negative control: packing 3 distinct linear obligations into 1 witness MUST be rejected!
    assert!(matches!(
        replay_law_step(
            &b11_mod,
            &a11_mod,
            &RewriteStep {
                before: hb11,
                after: ha11,
                matched: vec![c3n.0, d1n.0, d2n.0, d3n.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: Some(nonzero_witness(3)),
                },
            },
            &interner,
            &ctx,
        ),
        Err(zed_verify::LawReplayError::LinearWitnessMismatch { .. })
    ));
    let l11_cert = VerifyCert {
        initial: hb11,
        final_addr: ha11,
        steps: vec![
            RewriteStep {
                before: hb11,
                after: hs1,
                matched: vec![c3n.0, d1n.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: Some(nonzero_witness(3)),
                },
            },
            RewriteStep {
                before: hs1,
                after: hs2,
                matched: vec![d2_s1.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: Some(nonzero_witness(2)),
                },
            },
            RewriteStep {
                before: hs2,
                after: ha11,
                matched: vec![d3_s2.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: Some(nonzero_witness(-3)),
                },
            },
        ],
    };
    assert_eq!(
        replay_law_cert(&b11_mod, &a11_mod, &l11_cert, &interner, &ctx)?,
        Grade::Proved
    );

    // Multi-step chain WITHOUT intermediate snapshots: IdentityReindex -> DeadPruning
    let mut mb = ModuleBuilder::new();
    let (mf, mr, mps) = mb.begin_function(
        interner.intern("chain"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    mb.set_entry(mf);
    let lam_m = emit_id_lambda(&mut mb, mr)?;
    let (rn_m, rv_m) = mb.emit_prim(mr, PrimOp::Reindex, &[mps[0], lam_m], f_map_int(), sp())?;
    mb.set_region_results(mr, &[rv_m])?;
    let mut m0 = mb.finish();
    attach_reindex(&mut m0, rn_m, false, &interner);

    let mut m1_b = ModuleBuilder::new();
    let (mf1, mr1, mps1) = m1_b.begin_function(
        interner.intern("chain"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    m1_b.set_entry(mf1);
    let _ = emit_id_lambda(&mut m1_b, mr1)?;
    m1_b.set_region_results(mr1, &[mps1[0]])?;
    let m1 = m1_b.finish();

    let mut m2_b = ModuleBuilder::new();
    let (mf2, mr2, mps2) = m2_b.begin_function(
        interner.intern("chain"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    m2_b.set_entry(mf2);
    m2_b.set_region_results(mr2, &[mps2[0]])?;
    let m2 = m2_b.finish();

    let h0 = alpha_hash_module(&m0, &interner)?;
    let h1 = alpha_hash_module(&m1, &interner)?;
    let h2 = alpha_hash_module(&m2, &interner)?;
    let cert = VerifyCert {
        initial: h0,
        final_addr: h2,
        steps: vec![
            RewriteStep {
                before: h0,
                after: h1,
                matched: vec![rn_m.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::IdentityReindex,
                    side: None,
                },
            },
            RewriteStep {
                before: h1,
                after: h2,
                matched: vec![0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: None,
                },
            },
        ],
    };
    let decoded = decode_verify_cert(&encode_verify_cert(&cert))?;
    assert_eq!(
        replay_law_cert(&m0, &m2, &decoded, &interner, &ctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_trace(&m0, &[&m1, &m2], &decoded, &interner, &ctx)?,
        Grade::Proved
    );
    let empty_cert = VerifyCert {
        initial: h2,
        final_addr: h2,
        steps: Vec::new(),
    };
    assert_eq!(
        replay_law_cert(&m2, &m2, &empty_cert, &interner, &ctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_trace(&m2, &[], &empty_cert, &interner, &ctx)?,
        Grade::Proved
    );
    Ok(())
}
