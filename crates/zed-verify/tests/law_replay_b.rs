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
    // Law 7: EmptyFold on scalar ArrayMake
    let mut b7 = ModuleBuilder::new();
    let (f7, r7, _) = b7.begin_function(interner.intern("l07"), &[], true, sp())?;
    b7.set_entry(f7);
    let (_, emp) = b7.emit_prim(r7, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, fl) = b7.emit_const(r7, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_bin_lambda(&mut b7, r7, PrimOp::Add, ZirType::Int)?;
    let (_, z) = b7.emit_const(r7, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    let (sn7, sv7) = b7.emit_prim(r7, PrimOp::PrefixScan, &[emp, fl, step, z], f_int(), sp())?;
    b7.set_region_results(r7, &[sv7])?;

    let mut a7 = ModuleBuilder::new();
    let (af7, ar7, _) = a7.begin_function(interner.intern("l07"), &[], true, sp())?;
    a7.set_entry(af7);
    let _ = a7.emit_prim(ar7, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let _ = a7.emit_const(ar7, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let _ = emit_bin_lambda(&mut a7, ar7, PrimOp::Add, ZirType::Int)?;
    let (_, az) = a7.emit_const(ar7, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    a7.set_region_results(ar7, &[az])?;
    check_single_step(
        &b7.finish(),
        &a7.finish(),
        AlgebraLawId::EmptyFold,
        vec![sn7.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 8a + 8b: SingletonFold exact identity simplification + single-trip Theta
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
        f_int(),
        sp(),
    )?;
    let (tb, tps) = b8.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, ffalse) = b8.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, one) = b8.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, inc) = b8.emit_prim(tb, PrimOp::Add, &[tps[0], one], f_int(), sp())?;
    b8.set_region_results(tb, &[ffalse, inc])?;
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
    let _ = a8.emit_const(ar8, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, aone) = a8.emit_const(ar8, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ainc) = a8.emit_prim(ar8, PrimOp::Add, &[aps8[0], aone], f_int(), sp())?;
    a8.set_region_results(ar8, &[ainc])?;
    check_single_step(
        &b8.finish(),
        &a8.finish(),
        AlgebraLawId::SingletonFold,
        vec![sn8.0, tn8.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 9: FoldDisjointUnion (Int Add over ArrayConcat + relaxed f64 Add + disjoint/idempotent SetUnion)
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
    let (_, fl9) = b9.emit_const(r9, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let add9 = emit_bin_lambda(&mut b9, r9, PrimOp::Add, ZirType::Int)?;
    let (_, z9) = b9.emit_const(r9, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (sn9, sv9) = b9.emit_prim(
        r9,
        PrimOp::PrefixScan,
        &[cat9, fl9, add9, z9],
        f_int(),
        sp(),
    )?;
    b9.set_region_results(r9, &[sv9])?;

    let mut a9 = ModuleBuilder::new();
    let (af9, ar9, aps9) = a9.begin_function(
        interner.intern("l09"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    a9.set_entry(af9);
    let (_, afl9) = a9.emit_const(ar9, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let aadd9 = emit_bin_lambda(&mut a9, ar9, PrimOp::Add, ZirType::Int)?;
    let (_, az9) = a9.emit_const(ar9, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, fa) = a9.emit_prim(
        ar9,
        PrimOp::PrefixScan,
        &[aps9[0], afl9, aadd9, az9],
        f_int(),
        sp(),
    )?;
    let (_, fb) = a9.emit_prim(
        ar9,
        PrimOp::PrefixScan,
        &[aps9[1], afl9, aadd9, az9],
        f_int(),
        sp(),
    )?;
    let (_, comb) = a9.emit_prim(ar9, PrimOp::Add, &[fa, fb], f_int(), sp())?;
    a9.set_region_results(ar9, &[comb])?;
    check_single_step(
        &b9.finish(),
        &a9.finish(),
        AlgebraLawId::FoldDisjointUnion,
        vec![un9.0, sn9.0],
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
    let (_, flf) = bf.emit_const(rf, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let addf = emit_bin_lambda(&mut bf, rf, PrimOp::Add, ZirType::F64)?;
    let (_, zf) = bf.emit_const(rf, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
    let (snf, svf) = bf.emit_prim(
        rf,
        PrimOp::PrefixScan,
        &[catf, flf, addf, zf],
        f_f64(),
        sp(),
    )?;
    bf.set_region_results(rf, &[svf])?;

    let mut af_b = ModuleBuilder::new();
    let (aff, arf, apsf) = af_b.begin_function(
        interner.intern("l09_f64"),
        &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_arr_f64())],
        true,
        sp(),
    )?;
    af_b.set_entry(aff);
    let (_, aflf) = af_b.emit_const(arf, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let aaddf = emit_bin_lambda(&mut af_b, arf, PrimOp::Add, ZirType::F64)?;
    let (_, azf) = af_b.emit_const(arf, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
    let (_, ffa) = af_b.emit_prim(
        arf,
        PrimOp::PrefixScan,
        &[apsf[0], aflf, aaddf, azf],
        f_f64(),
        sp(),
    )?;
    let (_, ffb) = af_b.emit_prim(
        arf,
        PrimOp::PrefixScan,
        &[apsf[1], aflf, aaddf, azf],
        f_f64(),
        sp(),
    )?;
    let (_, combf) = af_b.emit_prim(arf, PrimOp::Add, &[ffa, ffb], f_f64(), sp())?;
    af_b.set_region_results(arf, &[combf])?;
    check_single_step(
        &bf.finish(),
        &af_b.finish(),
        AlgebraLawId::FoldDisjointUnion,
        vec![unf.0, snf.0],
        None,
        &interner,
        &LawReplayContext::strict().with_determinism_relaxed(true),
    )?;

    // Disjoint SetMake SetUnion + idempotent Bool And SetUnion
    let mut bs = ModuleBuilder::new();
    let (fs, rs, ps_s) = bs.begin_function(
        interner.intern("l09_s"),
        &[ParamSpec::new(f_set_bool()), ParamSpec::new(f_set_bool())],
        true,
        sp(),
    )?;
    bs.set_entry(fs);
    let (_, c1) = bs.emit_const(rs, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c2) = bs.emit_const(rs, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, s1) = bs.emit_prim(rs, PrimOp::SetMake, &[c1], f_set_int(), sp())?;
    let (_, s2) = bs.emit_prim(rs, PrimOp::SetMake, &[c2], f_set_int(), sp())?;
    let (su_i, su_v) = bs.emit_prim(rs, PrimOp::SetUnion, &[s1, s2], f_set_int(), sp())?;
    let (_, fls) = bs.emit_const(rs, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let adds = emit_bin_lambda(&mut bs, rs, PrimOp::Add, ZirType::Int)?;
    let (_, zs) = bs.emit_const(rs, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (sn_i, sv_i) = bs.emit_prim(
        rs,
        PrimOp::PrefixScan,
        &[su_v, fls, adds, zs],
        f_int(),
        sp(),
    )?;
    let (su_b, su_bv) = bs.emit_prim(
        rs,
        PrimOp::SetUnion,
        &[ps_s[0], ps_s[1]],
        f_set_bool(),
        sp(),
    )?;
    let ands = emit_bin_lambda(&mut bs, rs, PrimOp::And, ZirType::Bool)?;
    let (_, bt) = bs.emit_const(rs, ConstVal::Bool(true), f_bool(), sp())?;
    let (sn_b, sv_b) = bs.emit_prim(
        rs,
        PrimOp::PrefixScan,
        &[su_bv, fls, ands, bt],
        f_bool(),
        sp(),
    )?;
    let (_, tup_s) = bs.emit_prim(
        rs,
        PrimOp::TupleMake,
        &[sv_i, sv_b],
        EdgeFact::default(),
        sp(),
    )?;
    bs.set_region_results(rs, &[tup_s])?;

    let mut as_b = ModuleBuilder::new();
    let (afs, ars, aps_s) = as_b.begin_function(
        interner.intern("l09_s"),
        &[ParamSpec::new(f_set_bool()), ParamSpec::new(f_set_bool())],
        true,
        sp(),
    )?;
    as_b.set_entry(afs);
    let (_, ac1) = as_b.emit_const(ars, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, ac2) = as_b.emit_const(ars, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, as1) = as_b.emit_prim(ars, PrimOp::SetMake, &[ac1], f_set_int(), sp())?;
    let (_, as2) = as_b.emit_prim(ars, PrimOp::SetMake, &[ac2], f_set_int(), sp())?;
    let (_, afls) = as_b.emit_const(ars, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let aadds = emit_bin_lambda(&mut as_b, ars, PrimOp::Add, ZirType::Int)?;
    let (_, azs) = as_b.emit_const(ars, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, fsa) = as_b.emit_prim(
        ars,
        PrimOp::PrefixScan,
        &[as1, afls, aadds, azs],
        f_int(),
        sp(),
    )?;
    let (_, fsb) = as_b.emit_prim(
        ars,
        PrimOp::PrefixScan,
        &[as2, afls, aadds, azs],
        f_int(),
        sp(),
    )?;
    let (_, c_i) = as_b.emit_prim(ars, PrimOp::Add, &[fsa, fsb], f_int(), sp())?;
    let aands = emit_bin_lambda(&mut as_b, ars, PrimOp::And, ZirType::Bool)?;
    let (_, abt) = as_b.emit_const(ars, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, fba) = as_b.emit_prim(
        ars,
        PrimOp::PrefixScan,
        &[aps_s[0], afls, aands, abt],
        f_bool(),
        sp(),
    )?;
    let (_, fbb) = as_b.emit_prim(
        ars,
        PrimOp::PrefixScan,
        &[aps_s[1], afls, aands, abt],
        f_bool(),
        sp(),
    )?;
    let (_, c_b) = as_b.emit_prim(ars, PrimOp::And, &[fba, fbb], f_bool(), sp())?;
    let (_, atup_s) = as_b.emit_prim(
        ars,
        PrimOp::TupleMake,
        &[c_i, c_b],
        EdgeFact::default(),
        sp(),
    )?;
    as_b.set_region_results(ars, &[atup_s])?;
    check_single_step(
        &bs.finish(),
        &as_b.finish(),
        AlgebraLawId::FoldDisjointUnion,
        vec![su_i.0, sn_i.0, su_b.0, sn_b.0],
        None,
        &interner,
        &ctx,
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
