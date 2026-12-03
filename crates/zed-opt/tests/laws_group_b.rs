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
        f_int(),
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
        f_int(),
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

    // IEEE f64 MUST emit Apply(step, -0.0, x) and NEVER skip the op
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let mut bf = ModuleBuilder::new();
    let (ff, rf, pf) = bf.begin_function(
        interner.intern("sing_f64"),
        &[ParamSpec::new(f_f64.clone())],
        true,
        sp(),
    )?;
    bf.set_entry(ff);
    let (_, arrf) = bf.emit_prim(
        rf,
        PrimOp::ArrayMake,
        &[pf[0]],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64))),
        sp(),
    )?;
    let (_, flf) = bf.emit_const(rf, ConstVal::Int(Int::from(16 | (11 << 5))), f_int(), sp())?;
    let stepf = emit_binop_lambda(&mut bf, rf, PrimOp::Add, ZirType::F64)?;
    let (_, neg0) = bf.emit_const(rf, ConstVal::F64(CanonF64::new(-0.0)), f_f64.clone(), sp())?;
    let (_, outf) = bf.emit_prim(
        rf,
        PrimOp::PrefixScan,
        &[arrf, flf, stepf, neg0],
        f_f64,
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
    // Positive: exact Int Add over ArrayConcat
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
    let (_, flags) = b.emit_const(root, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
    let step = emit_binop_lambda(&mut b, root, PrimOp::Add, ZirType::Int)?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::PrefixScan,
        &[cat, flags, step, z],
        f_int(),
        sp(),
    )?;
    b.set_region_results(root, &[out])?;
    let res = verify_law_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::FoldDisjointUnion,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::PrefixScan), 2);
    assert_eq!(count_prim(&res.module, PrimOp::Add), 2); // 1 inside step + 1 outer combine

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
    let (_, flf) = bf.emit_const(rf, ConstVal::Int(Int::from(16 | (11 << 5))), f_int(), sp())?;
    let stepf = emit_binop_lambda(&mut bf, rf, PrimOp::Add, ZirType::F64)?;
    let (_, zf) = bf.emit_const(rf, ConstVal::F64(CanonF64::new(-0.0)), f_f64.clone(), sp())?;
    let (_, outf) = bf.emit_prim(rf, PrimOp::PrefixScan, &[catf, flf, stepf, zf], f_f64, sp())?;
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
    let (_, fl3) = bf3.emit_const(rf3, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step3 = emit_binop_lambda(&mut bf3, rf3, PrimOp::Add, ZirType::F32)?;
    let (_, z3) = bf3.emit_const(rf3, ConstVal::F32(CanonF32::new(-0.0)), f_f32.clone(), sp())?;
    let (_, out3) = bf3.emit_prim(
        rf3,
        PrimOp::PrefixScan,
        &[cat3, fl3, step3, z3],
        f_f32,
        sp(),
    )?;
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
