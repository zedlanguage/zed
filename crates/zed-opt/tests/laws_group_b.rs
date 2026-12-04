//! Comprehensive verification of Group A (Laws 1–6) and Group B (Laws 7–11)
//! of the 28-law RVSDG algebraic rewrite engine, including `VerifyCert` chaining,
//! binary codec round-trip, Farkas linear-witness replay, and strict negative controls.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_opt::{LawConfig, LawPassResult, apply_law};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, decode_verify_cert, encode_verify_cert, replay_linear_witnesses,
    validate_verify_cert,
};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeId, NodeKind, NodeRemapInfo, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert, alpha_hash_module, validate_module,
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

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    inv: ZirEdgeInvertibility,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: inv,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_id_lambda(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    let (_, lam) = b.emit_lambda(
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
    )?;
    Ok(lam)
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
    let (_, lam) = b.emit_lambda(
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
    )?;
    Ok(lam)
}

fn emit_binop_lambda(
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
    let (_, lam) = b.emit_lambda(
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
    )?;
    Ok(lam)
}

fn attach_reindex_remap(
    module: &mut ZirModule,
    node: NodeId,
    has_val_fn: bool,
    cert: ZirInjectivityCert,
) {
    module.remaps.push(NodeRemapInfo {
        node,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn,
        },
        cert: Some(cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
}

fn verify_law_fired(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> Result<LawPassResult, Box<dyn Error>> {
    validate_module(before)?;
    let before_hash = alpha_hash_module(before, interner)?;
    let res = apply_law(before, interner, law, config)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    let after_hash = alpha_hash_module(&res.module, interner)?;
    assert_eq!(res.cert.initial, before_hash);
    assert_eq!(res.cert.final_addr, after_hash);
    assert!(
        !res.cert.steps.is_empty(),
        "expected law {law:?} to fire at least once"
    );
    assert!(res.stats.per_law[usize::from(law.number() - 1)] >= 1);
    let encoded = encode_verify_cert(&res.cert);
    let decoded = decode_verify_cert(&encoded)?;
    assert_eq!(decoded, res.cert);
    let _ = replay_linear_witnesses(&res.cert)?;
    Ok(res)
}

fn verify_law_refused(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> TestResult {
    validate_module(before)?;
    let res = apply_law(before, interner, law, config)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert!(
        res.cert.steps.is_empty(),
        "negative control: expected law {law:?} to refuse firing, got {} steps",
        res.cert.steps.len()
    );
    assert_eq!(res.cert.initial, res.cert.final_addr);
    Ok(())
}

fn count_prim(module: &ZirModule, op: PrimOp) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| n.kind == NodeKind::Prim(op))
        .count()
}

#[test]
fn law07_empty_fold_scalar_and_collection() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("empty_fold"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, empty) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, flags) = b.emit_const(root, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_binop_lambda(&mut b, root, PrimOp::Add, ZirType::Int)?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::PrefixScan,
        &[empty, flags, step, z],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(root, &[out])?;
    let module = b.finish();
    let res = verify_law_fired(
        &module,
        &interner,
        AlgebraLawId::EmptyFold,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::PrefixScan), 0);

    // Also test empty RangeMake(5, 5) with collection scan output
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("empty_rng"), &[], true, sp())?;
    b2.set_entry(f2);
    let (_, five) = b2.emit_const(r2, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, rng) = b2.emit_prim(
        r2,
        PrimOp::RangeMake { inclusive: false },
        &[five, five],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, fl2) = b2.emit_const(r2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let st2 = emit_binop_lambda(&mut b2, r2, PrimOp::Add, ZirType::Int)?;
    let (_, out2) = b2.emit_prim(r2, PrimOp::PrefixScan, &[rng, fl2, st2], f_arr_int(), sp())?;
    b2.set_region_results(r2, &[out2])?;
    let res2 = verify_law_fired(
        &b2.finish(),
        &interner,
        AlgebraLawId::EmptyFold,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res2.module, PrimOp::PrefixScan), 0);
    Ok(())
}

#[test]
fn law08_singleton_fold_and_single_trip_theta_plus_float_guard() -> TestResult {
    let mut interner = Interner::new();
    // Exact Int Add with identity 0 simplifies directly to x (0 Apply emitted)
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("sing_int"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, arr) = b.emit_prim(root, PrimOp::ArrayMake, &[ps[0]], f_arr_int(), sp())?;
    let (_, flags) = b.emit_const(root, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
    let step = emit_binop_lambda(&mut b, root, PrimOp::Add, ZirType::Int)?;
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::PrefixScan,
        &[arr, flags, step, zero],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(root, &[out])?;
    let res = verify_law_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::SingletonFold,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::PrefixScan), 0);
    assert!(
        !res.module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Apply { .. }))
    );

    // IEEE f64 MUST emit Add(-0.0, x) and NEVER skip the op
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let mut bf = ModuleBuilder::new();
    let (ff, rf, pf) = bf.begin_function(
        interner.intern("sing_f64"),
        &[ParamSpec::new(f_f64.clone())],
        true,
        sp(),
    )?;
    bf.set_entry(ff);
    let (_, arrf) = bf.emit_prim(rf, PrimOp::ArrayMake, &[pf[0]], f_arr_f64.clone(), sp())?;
    let (_, flf) = bf.emit_const(rf, ConstVal::Int(Int::from(16 | (11 << 5))), f_int(), sp())?;
    let stepf = emit_binop_lambda(&mut bf, rf, PrimOp::Add, ZirType::F64)?;
    let (_, neg0) = bf.emit_const(rf, ConstVal::F64(CanonF64::new(-0.0)), f_f64, sp())?;
    let (_, outf) = bf.emit_prim(
        rf,
        PrimOp::PrefixScan,
        &[arrf, flf, stepf, neg0],
        f_arr_f64,
        sp(),
    )?;
    bf.set_region_results(rf, &[outf])?;
    let resf = verify_law_fired(
        &bf.finish(),
        &interner,
        AlgebraLawId::SingletonFold,
        &LawConfig::release(),
    )?;
    assert!(
        resf.module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::Add)))
    );

    // Single-trip Theta (continue == false) inlines body once
    let mut bt = ModuleBuilder::new();
    let (ft, rt, pt) = bt.begin_function(
        interner.intern("sing_theta"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bt.set_entry(ft);
    let (tbody, tp) = bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, one) = bt.emit_const(tbody, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, inc) = bt.emit_prim(tbody, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, done) = bt.emit_const(tbody, ConstVal::Bool(false), f_bool(), sp())?;
    bt.set_region_results(tbody, &[done, inc])?;
    let (_, to) = bt.emit_theta(rt, tbody, &[pt[0]], &[f_int()], sp())?;
    bt.set_region_results(rt, &[to[0]])?;
    let rest = verify_law_fired(
        &bt.finish(),
        &interner,
        AlgebraLawId::SingletonFold,
        &LawConfig::release(),
    )?;
    assert!(
        !rest
            .module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
    );
    Ok(())
}

#[test]
fn law09_fold_disjoint_union_exact_ok_and_f64_f32_refused() -> TestResult {
    let mut interner = Interner::new();
    let emit_gt_fold = |b: &mut ModuleBuilder,
                        root: RegionId,
                        cat: ValueId,
                        z: ValueId,
                        op: PrimOp,
                        ty: ZirType|
     -> Result<ValueId, zed_zir::ZirError> {
        let af = EdgeFact::typed(ZirType::Array(Box::new(ty.clone())));
        let tf = EdgeFact::typed(ty);
        let (_, len_v) = b.emit_prim(root, PrimOp::ArrayLen, &[cat], f_int(), sp())?;
        let (_, z0) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cond) = b.emit_prim(root, PrimOp::Lt, &[z0, len_v], f_bool(), sp())?;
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
        Ok(b.emit_gamma(root, cond, &[cat, z], &[be, bl], &[tf], sp())?
            .1[0])
    };
    // Positive: exact Int Add canonical Gamma+Theta fold over ArrayConcat
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("fold_union_int"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, cat) = b.emit_prim(
        root,
        PrimOp::ArrayConcat,
        &[ps[0], ps[1]],
        f_arr_int(),
        sp(),
    )?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let out = emit_gt_fold(&mut b, root, cat, z, PrimOp::Add, ZirType::Int)?;
    b.set_region_results(root, &[out])?;
    let res = verify_law_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::FoldDisjointUnion,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Add), 5); // 2 inner loops x 2 Adds + 1 outer combine
    assert_eq!(
        res.module
            .nodes
            .iter_enumerated()
            .filter(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
            .count(),
        2
    );

    // Negative control 1: IEEE f64 MUST refuse!
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let mut bf = ModuleBuilder::new();
    let (ff, rf, pf) = bf.begin_function(
        interner.intern("fold_union_f64"),
        &[
            ParamSpec::new(f_arr_f64.clone()),
            ParamSpec::new(f_arr_f64.clone()),
        ],
        true,
        sp(),
    )?;
    bf.set_entry(ff);
    let (_, catf) = bf.emit_prim(rf, PrimOp::ArrayConcat, &[pf[0], pf[1]], f_arr_f64, sp())?;
    let (_, zf) = bf.emit_const(rf, ConstVal::F64(CanonF64::new(-0.0)), f_f64, sp())?;
    let outf = emit_gt_fold(&mut bf, rf, catf, zf, PrimOp::Add, ZirType::F64)?;
    bf.set_region_results(rf, &[outf])?;
    verify_law_refused(
        &bf.finish(),
        &interner,
        AlgebraLawId::FoldDisjointUnion,
        &LawConfig::release(),
    )?;

    // Negative control 2: IEEE f32 MUST refuse!
    let f_f32 = EdgeFact::typed(ZirType::F32);
    let f_arr_f32 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F32)));
    let mut bf3 = ModuleBuilder::new();
    let (ff3, rf3, pf3) = bf3.begin_function(
        interner.intern("fold_union_f32"),
        &[
            ParamSpec::new(f_arr_f32.clone()),
            ParamSpec::new(f_arr_f32.clone()),
        ],
        true,
        sp(),
    )?;
    bf3.set_entry(ff3);
    let (_, cat3) = bf3.emit_prim(rf3, PrimOp::ArrayConcat, &[pf3[0], pf3[1]], f_arr_f32, sp())?;
    let (_, z3) = bf3.emit_const(rf3, ConstVal::F32(CanonF32::new(-0.0)), f_f32, sp())?;
    let out3 = emit_gt_fold(&mut bf3, rf3, cat3, z3, PrimOp::Add, ZirType::F32)?;
    bf3.set_region_results(rf3, &[out3])?;
    verify_law_refused(
        &bf3.finish(),
        &interner,
        AlgebraLawId::FoldDisjointUnion,
        &LawConfig::release(),
    )
}

#[test]
fn law10_map_reduce_fusion() -> TestResult {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("mr_fuse"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let id_k = emit_id_lambda(&mut b, root)?;
    let g_v = emit_affine_lambda(&mut b, root, 2, 1)?;
    let (rn, mapped) = b.emit_prim(
        root,
        PrimOp::Reindex,
        &[ps[0], id_k, g_v],
        f_arr_int(),
        sp(),
    )?;
    let (_, flags) = b.emit_const(root, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_binop_lambda(&mut b, root, PrimOp::Add, ZirType::Int)?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::PrefixScan,
        &[mapped, flags, step, z],
        f_int(),
        sp(),
    )?;
    b.set_region_results(root, &[out])?;
    let mut module = b.finish();
    attach_reindex_remap(
        &mut module,
        rn,
        true,
        make_cert(
            &interner,
            ZirCatalogEntry::Identity,
            ZirEdgeInvertibility::Bijective,
            ZirWitnessDetail::Identity,
        ),
    );
    let res = verify_law_fired(
        &module,
        &interner,
        AlgebraLawId::MapReduceFusion,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Reindex), 0);
    assert_eq!(count_prim(&res.module, PrimOp::PrefixScan), 1);
    Ok(())
}

#[test]
fn law11_dead_pruning_with_farkas_witness_and_purity_negative_controls() -> TestResult {
    let mut interner = Interner::new();
    // Positive: dead pure chain + dead Div by proven-nonzero IntInterval emits Farkas LinearWitness!
    let mut b = ModuleBuilder::new();
    let pos_fact = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::closed(
            Int::from(1),
            Int::from(100),
        ))),
        purity: Purity::Pure,
        ..EdgeFact::typed(ZirType::Int)
    };
    let (fid, root, ps) = b.begin_function(
        interner.intern("dce_ok"),
        &[ParamSpec::new(f_int()), ParamSpec::new(pos_fact)],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, dead1) = b.emit_prim(root, PrimOp::Add, &[ps[0], ps[1]], f_int(), sp())?;
    let (_, _dead2) = b.emit_prim(root, PrimOp::Div, &[dead1, ps[1]], f_int(), sp())?;
    b.set_region_results(root, &[ps[0]])?;
    let res = verify_law_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Add), 0);
    assert_eq!(count_prim(&res.module, PrimOp::Div), 0);
    let replayed = replay_linear_witnesses(&res.cert)?;
    assert_eq!(
        replayed, 1,
        "dead Div with nonzero proof must attach replayable Farkas witness"
    );

    // Negative control 1: unproven Div (may fail #divByZero) MUST NOT be pruned!
    let mut b_div = ModuleBuilder::new();
    let (fd, rd, pd) = b_div.begin_function(
        interner.intern("dce_unproven_div"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b_div.set_entry(fd);
    let (_, _) = b_div.emit_prim(rd, PrimOp::Div, &[pd[0], pd[1]], f_int(), sp())?;
    b_div.set_region_results(rd, &[pd[0]])?;
    verify_law_refused(
        &b_div.finish(),
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;

    // Negative control 2: PortCall MUST NEVER be pruned!
    let port_sym = interner.intern("log");
    let st_fact = EdgeFact::typed(ZirType::State(port_sym));
    let mut b_port = ModuleBuilder::new();
    let (fp, rp, pp) = b_port.begin_function(
        interner.intern("dce_port"),
        &[ParamSpec::new(st_fact.clone()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b_port.set_entry(fp);
    let (_, _) = b_port.emit_port_call(
        rp,
        port_sym,
        PortOp::Push,
        &[pp[0], pp[1]],
        &[EdgeFact {
            purity: Purity::Impure,
            ..st_fact
        }],
        sp(),
    )?;
    b_port.set_region_results(rp, &[pp[1]])?;
    verify_law_refused(
        &b_port.finish(),
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;

    // Negative control 3: ArrayGet (may fail #outOfBounds) MUST NOT be pruned!
    let mut b_get = ModuleBuilder::new();
    let (fg, rg, pg) = b_get.begin_function(
        interner.intern("dce_get"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b_get.set_entry(fg);
    let (_, _) = b_get.emit_prim(rg, PrimOp::ArrayGet, &[pg[0], pg[1]], f_int(), sp())?;
    b_get.set_region_results(rg, &[pg[1]])?;
    verify_law_refused(
        &b_get.finish(),
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )
}

#[test]
fn r4_law9_negative_gamma_theta_shapes_refused() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("law9_neg");
    let cfg = LawConfig::default();
    let f_str = EdgeFact::typed(ZirType::Str);
    let f_arr_str = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    for case in 0..8u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(f_arr_str.clone()),
                ParamSpec::new(f_bool()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, s_empty) = b.emit_const(rid, ConstVal::Str(String::new()), f_str.clone(), sp())?;
        let (_, u) = b.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], f_arr_int(), sp())?;
        let (_, len_u) = b.emit_prim(rid, PrimOp::ArrayLen, &[u], f_int(), sp())?;
        let (_, cond_ok) = b.emit_prim(rid, PrimOp::Lt, &[c0, len_u], f_bool(), sp())?;
        let (_, u_str) = b.emit_prim(
            rid,
            PrimOp::ArrayConcat,
            &[ps[2], ps[2]],
            f_arr_str.clone(),
            sp(),
        )?;
        let (_, len_s) = b.emit_prim(rid, PrimOp::ArrayLen, &[u_str], f_int(), sp())?;
        let (_, cond_s) = b.emit_prim(rid, PrimOp::Lt, &[c0, len_s], f_bool(), sp())?;
        let bp_specs = if case == 0 {
            vec![ParamSpec::new(f_int())]
        } else if case == 7 {
            vec![
                ParamSpec::new(f_arr_str.clone()),
                ParamSpec::new(f_str.clone()),
            ]
        } else {
            vec![ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())]
        };
        let (br_e, pe) = b.create_region(RegionKind::GammaBranch, &bp_specs)?;
        b.set_region_results(br_e, &[pe[pe.len() - 1]])?;
        let (br_l, pl) = b.create_region(RegionKind::GammaBranch, &bp_specs)?;
        if case == 0 {
            b.set_region_results(br_l, &[pl[0]])?;
            let (_, g) = b.emit_gamma(rid, ps[3], &[c0], &[br_e, br_l], &[f_int()], sp())?;
            b.set_region_results(rid, &[g[0]])?;
        } else if case == 3 {
            b.set_region_results(br_l, &[pl[1]])?;
            let (_, g) = b.emit_gamma(rid, cond_ok, &[u, c0], &[br_e, br_l], &[f_int()], sp())?;
            b.set_region_results(rid, &[g[0]])?;
        } else if case == 4 {
            let (_, ll) = b.emit_prim(br_l, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
            let (_, l0) = b.emit_const(br_l, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, bad) = b.emit_prim(br_l, PrimOp::Add, &[ll, l0], f_int(), sp())?;
            b.set_region_results(br_l, &[bad])?;
            let (_, g) = b.emit_gamma(rid, cond_ok, &[u, c0], &[br_e, br_l], &[f_int()], sp())?;
            b.set_region_results(rid, &[g[0]])?;
        } else {
            let elem_f = if case == 7 { f_str.clone() } else { f_int() };
            let (_, ll) = b.emit_prim(br_l, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
            let (_, l0) = b.emit_const(br_l, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(elem_f.clone())],
            )?;
            let (_, el) =
                b.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], elem_f.clone(), sp())?;
            let comb_op = if case == 5 { PrimOp::Sub } else { PrimOp::Add };
            let (_, ac) = b.emit_prim(tb, comb_op, &[tp[1], el], elem_f.clone(), sp())?;
            let (_, o1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, i1) = b.emit_prim(tb, PrimOp::Add, &[tp[0], o1], f_int(), sp())?;
            if case == 6 {
                b.set_region_results(tb, &[ps[3], i1, ac])?;
            } else {
                let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[i1, ll], f_bool(), sp())?;
                b.set_region_results(tb, &[tc, i1, ac])?;
            }
            let (_, to) = b.emit_theta(br_l, tb, &[l0, pl[1]], &[f_int(), elem_f.clone()], sp())?;
            b.set_region_results(br_l, &[to[1]])?;
            let (g_cond, g_src, g_z) = match case {
                1 => (cond_ok, ps[0], c0),
                2 => (ps[3], u, c0),
                7 => (cond_s, u_str, s_empty),
                _ => (cond_ok, u, c0),
            };
            let (_, g) =
                b.emit_gamma(rid, g_cond, &[g_src, g_z], &[br_e, br_l], &[elem_f], sp())?;
            b.set_region_results(rid, &[g[0]])?;
        }
        verify_law_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &cfg,
        )?;
    }
    Ok(())
}

#[test]
fn r4_const_key_all_variants_lookup_through_fam_cov() -> TestResult {
    use zed_num::{CanonF32, CanonF64, Rat};
    let mut interner = Interner::new();
    let atom_sym = interner.intern("k_atom");
    let mut b = ModuleBuilder::new();
    let (f, r, _) = b.begin_function(interner.intern("ck"), &[], true, sp())?;
    b.set_entry(f);
    let (_, v0) = b.emit_const(r, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    let mut pairs = Vec::new();
    for (cv, ef) in [
        (ConstVal::Unit, EdgeFact::typed(ZirType::Unit)),
        (ConstVal::Bool(true), f_bool()),
        (ConstVal::Int(Int::from(7)), f_int()),
        (ConstVal::Rat(Rat::zero()), EdgeFact::typed(ZirType::Rat)),
        (
            ConstVal::F64(CanonF64::new(1.5)),
            EdgeFact::typed(ZirType::F64),
        ),
        (
            ConstVal::F32(CanonF32::new(2.5)),
            EdgeFact::typed(ZirType::F32),
        ),
        (
            ConstVal::Str("hi".to_string()),
            EdgeFact::typed(ZirType::Str),
        ),
        (ConstVal::Bytes(vec![1, 2]), EdgeFact::typed(ZirType::Bytes)),
        (
            ConstVal::Atom(atom_sym),
            EdgeFact::typed(ZirType::Atom(Some(atom_sym))),
        ),
    ] {
        let (_, kv) = b.emit_const(r, cv, ef, sp())?;
        pairs.push(kv);
        pairs.push(v0);
    }
    let m_ty = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Unknown),
        Box::new(ZirType::Int),
    ));
    let (_, mv) = b.emit_prim(r, PrimOp::MapMake, &pairs, m_ty, sp())?;
    let (_, got) = b.emit_prim(r, PrimOp::MapGet, &[mv, pairs[0]], f_int(), sp())?;
    b.set_region_results(r, &[got])?;
    let res = apply_law(
        &b.finish(),
        &interner,
        AlgebraLawId::LookupThroughFam,
        &LawConfig::default(),
    )?;
    assert_eq!(res.cert.steps.len(), 1);

    // Cover opt/group_b1.rs non-Array src & opt/group_b2.rs non-monoid lambda under SingletonFold.
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("b1_b2_edge"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (_, c0) = b2.emit_const(r2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, fl16) = b2.emit_const(r2, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, s1) = b2.emit_prim(r2, PrimOp::ArrayMake, &[p2[1]], f_arr_int(), sp())?;
    let (sr, sp_sub) = b2.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, sub_r) = b2.emit_prim(sr, PrimOp::Sub, &[sp_sub[0], sp_sub[1]], f_int(), sp())?;
    b2.set_region_results(sr, &[sub_r])?;
    let (_, sub_l) = b2.emit_lambda(
        r2,
        sr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (_, sc_sub) = b2.emit_prim(
        r2,
        PrimOp::PrefixScan,
        &[s1, fl16, sub_l, c0],
        f_arr_int(),
        sp(),
    )?;
    let (be, pe) = b2.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b2.set_region_results(be, &[pe[1]])?;
    let (bl, pl) = b2.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b2.set_region_results(bl, &[pl[1]])?;
    let (_, gm_non_arr) = b2.emit_gamma(r2, p2[0], &[p2[1], c0], &[be, bl], &[f_int()], sp())?;
    b2.set_region_results(r2, &[sc_sub, gm_non_arr[0]])?;
    let m2 = b2.finish();
    verify_law_refused(
        &m2,
        &interner,
        AlgebraLawId::FoldDisjointUnion,
        &LawConfig::default(),
    )?;
    let r_sg = apply_law(
        &m2,
        &interner,
        AlgebraLawId::SingletonFold,
        &LawConfig::default(),
    )?;
    assert_eq!(r_sg.cert.steps.len(), 1);
    Ok(())
}
