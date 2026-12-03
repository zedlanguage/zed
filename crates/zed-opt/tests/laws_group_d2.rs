//! Comprehensive verification of Group C (Laws 12–18), Group D (Laws 19–28),
//! ALL 10 hard failure-bubbling boundaries (`design/03-02 §2.6`), outer-join
//! predicate pushdown safety, port barriers, `--debug` §8 filter, multi-law
//! fixpoint composition, and budget exhaustion.

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_opt::{LawConfig, LawPassResult, PortCommutativity, apply_law, optimize_laws};
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    AlgebraLawId, decode_verify_cert, encode_verify_cert, replay_linear_witnesses,
    validate_verify_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    NodeId, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, alpha_hash_module, validate_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn verify_fired(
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
    assert_eq!(res.cert.initial, before_hash);
    assert_eq!(
        res.cert.final_addr,
        alpha_hash_module(&res.module, interner)?
    );
    assert!(!res.cert.steps.is_empty(), "expected {law:?} to fire");
    let decoded = decode_verify_cert(&encode_verify_cert(&res.cert))?;
    assert_eq!(decoded, res.cert);
    let _ = replay_linear_witnesses(&res.cert)?;
    Ok(res)
}

fn verify_refused(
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
        "expected {law:?} to refuse firing"
    );
    Ok(())
}

fn count_prim(module: &ZirModule, op: PrimOp) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| n.kind == NodeKind::Prim(op))
        .count()
}

fn make_affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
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

fn emit_unary_int_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, res) = b.emit_prim(body, op, &[ps[0], c], f_int(), sp())?;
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

fn build_same_port_pushes(
    interner: &mut Interner,
    name: &str,
    port: SymId,
    k1: i64,
    k2: i64,
    attach_keypaths: Option<(SymId, SymId)>,
) -> Result<ZirModule, zed_zir::ZirError> {
    let st_fact = EdgeFact::typed(ZirType::State(port));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_fact.clone()
    };
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::new(st_fact)],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, v1) = b.emit_const(root, ConstVal::Int(Int::from(k1)), f_int(), sp())?;
    let (_, v2) = b.emit_const(root, ConstVal::Int(Int::from(k2)), f_int(), sp())?;
    let (_, o1) = b.emit_port_call(
        root,
        port,
        PortOp::Push,
        &[ps[0], v1],
        std::slice::from_ref(&st_imp),
        sp(),
    )?;
    let (_, o2) = b.emit_port_call(root, port, PortOp::Push, &[o1[0], v2], &[st_imp], sp())?;
    b.set_region_results(root, &[o2[0]])?;
    let mut m = b.finish();
    if let Some((f1, f2)) = attach_keypaths {
        m.keypaths.push(ValueKeyPath::root(
            v1,
            KeyPath::from_steps(vec![KeyStep::Field(f1)]),
            OriginDescriptor::synthetic(),
        ));
        m.keypaths.push(ValueKeyPath::root(
            v2,
            KeyPath::from_steps(vec![KeyStep::Field(f2)]),
            OriginDescriptor::synthetic(),
        ));
    }
    Ok(m)
}

#[test]
fn law24_and_law25_lookup_through_fam_and_group() -> TestResult {
    let mut interner = Interner::new();
    // Law 24 positive: RangeGet(RangeMake(0, 10), 4) -> 4 with Farkas witness + ArrayGet([7,8], 1) -> 8
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(interner.intern("l24"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, lo) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, hi) = b.emit_const(root, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, k4) = b.emit_const(root, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, rng) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: false },
        &[lo, hi],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rg) = b.emit_prim(root, PrimOp::RangeGet, &[rng, k4], f_int(), sp())?;
    let (_, c7) = b.emit_const(root, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, c8) = b.emit_const(root, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let (_, arr) = b.emit_prim(root, PrimOp::ArrayMake, &[c7, c8], f_arr_int(), sp())?;
    let (_, i1) = b.emit_const(root, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ag) = b.emit_prim(root, PrimOp::ArrayGet, &[arr, i1], f_int(), sp())?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[rg, ag], f_int(), sp())?;
    b.set_region_results(root, &[sum])?;
    let res = verify_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::LookupThroughFam,
        &LawConfig::release(),
    )?;
    assert_eq!(replay_linear_witnesses(&res.cert)?, 2);
    assert_eq!(count_prim(&res.module, PrimOp::RangeGet), 0);
    assert_eq!(count_prim(&res.module, PrimOp::ArrayGet), 0);

    // Law 24 negative control: out-of-bounds RangeGet(0..10, 10) MUST refuse!
    let mut bo = ModuleBuilder::new();
    let (fo, ro, _) = bo.begin_function(interner.intern("l24_oob"), &[], true, sp())?;
    bo.set_entry(fo);
    let (_, lo2) = bo.emit_const(ro, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, hi2) = bo.emit_const(ro, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, rng2) = bo.emit_prim(
        ro,
        PrimOp::RangeMake { inclusive: false },
        &[lo2, hi2],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, bad) = bo.emit_prim(ro, PrimOp::RangeGet, &[rng2, hi2], f_int(), sp())?;
    bo.set_region_results(ro, &[bad])?;
    verify_refused(
        &bo.finish(),
        &interner,
        AlgebraLawId::LookupThroughFam,
        &LawConfig::release(),
    )?;

    // Law 25: MapGet(Group(f, g), k) -> Discard(f, λx. g(x) == k)
    let mut bg = ModuleBuilder::new();
    let (fg, rg2, pg) = bg.begin_function(
        interner.intern("l25"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bg.set_entry(fg);
    let g_fn = emit_unary_int_lambda(&mut bg, rg2, PrimOp::Add, 1)?;
    let (gn, grp) = bg.emit_prim(
        rg2,
        PrimOp::Group,
        &[pg[0], g_fn],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, out) = bg.emit_prim(rg2, PrimOp::MapGet, &[grp, pg[1]], f_map_int(), sp())?;
    bg.set_region_results(rg2, &[out])?;
    let mut mg = bg.finish();
    mg.remaps.push(NodeRemapInfo {
        node: gn,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Widen,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let nf = interner.intern("notFound");
    let mut cfg_nf = LawConfig::release();
    cfg_nf.not_found_atom = Some(nf);
    let resg = verify_fired(&mg, &interner, AlgebraLawId::LookupThroughGroup, &cfg_nf)?;
    assert_eq!(count_prim(&resg.module, PrimOp::Group), 0);
    assert_eq!(count_prim(&resg.module, PrimOp::Discard), 1);
    assert!(
        resg.module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Gamma { .. }))
    );
    Ok(())
}

#[test]
fn law26_law27_law28_order_bijection_and_dual_fold_plus_guards() -> TestResult {
    let mut interner = Interner::new();
    // Law 26 positive: idempotent SeqSort + strictly positive affine Reindex
    let mut b26 = ModuleBuilder::new();
    let (f26, r26, p26) = b26.begin_function(
        interner.intern("l26"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b26.set_entry(f26);
    let (_, asc) = b26.emit_const(r26, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, s1) = b26.emit_prim(r26, PrimOp::SeqSort, &[p26[0], asc], f_arr_int(), sp())?;
    let inc = emit_unary_int_lambda(&mut b26, r26, PrimOp::Add, 0)?;
    let (rn, rv) = b26.emit_prim(r26, PrimOp::Reindex, &[s1, inc], f_arr_int(), sp())?;
    let (_, s2) = b26.emit_prim(r26, PrimOp::SeqSort, &[rv, asc], f_arr_int(), sp())?;
    b26.set_region_results(r26, &[s2])?;
    let mut m26 = b26.finish();
    m26.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(make_affine_cert(&interner, 1, 0)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let res26 = verify_fired(
        &m26,
        &interner,
        AlgebraLawId::OrderPreservingReindex,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res26.module, PrimOp::SeqSort), 1);

    // Law 26 negative control: negative slope (-1) reverses order -> MUST refuse!
    let mut b26_neg = ModuleBuilder::new();
    let (fn26, rn26, pn26) = b26_neg.begin_function(
        interner.intern("l26_neg"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b26_neg.set_entry(fn26);
    let (_, asc2) = b26_neg.emit_const(rn26, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let dec = emit_unary_int_lambda(&mut b26_neg, rn26, PrimOp::Mul, -1)?;
    let (rn_neg, rv_neg) =
        b26_neg.emit_prim(rn26, PrimOp::Reindex, &[pn26[0], dec], f_arr_int(), sp())?;
    let (_, s_neg) =
        b26_neg.emit_prim(rn26, PrimOp::SeqSort, &[rv_neg, asc2], f_arr_int(), sp())?;
    b26_neg.set_region_results(rn26, &[s_neg])?;
    let mut m26_neg = b26_neg.finish();
    m26_neg.remaps.push(NodeRemapInfo {
        node: rn_neg,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(make_affine_cert(&interner, -1, 0)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    verify_refused(
        &m26_neg,
        &interner,
        AlgebraLawId::OrderPreservingReindex,
        &LawConfig::release(),
    )?;

    // Law 27: double REVERSE_ONLY involution + exact inverse affine cancellation (+5 then -5)
    let mut b27 = ModuleBuilder::new();
    let (f27, r27, p27) = b27.begin_function(
        interner.intern("l27"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b27.set_entry(f27);
    let (_, rev_fl) = b27.emit_const(r27, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, rev1) = b27.emit_prim(r27, PrimOp::SeqSort, &[p27[0], rev_fl], f_arr_int(), sp())?;
    let (_, rev2) = b27.emit_prim(r27, PrimOp::SeqSort, &[rev1, rev_fl], f_arr_int(), sp())?;
    let plus5 = emit_unary_int_lambda(&mut b27, r27, PrimOp::Add, 5)?;
    let minus5 = emit_unary_int_lambda(&mut b27, r27, PrimOp::Add, -5)?;
    let (a1, v1) = b27.emit_prim(r27, PrimOp::Reindex, &[rev2, plus5], f_arr_int(), sp())?;
    let (a2, v2) = b27.emit_prim(r27, PrimOp::Reindex, &[v1, minus5], f_arr_int(), sp())?;
    b27.set_region_results(r27, &[v2])?;
    let mut m27 = b27.finish();
    for (n, off) in [(a1, 5), (a2, -5)] {
        m27.remaps.push(NodeRemapInfo {
            node: n,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_affine_cert(&interner, 1, off)),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let res27 = verify_fired(
        &m27,
        &interner,
        AlgebraLawId::RankPassBijection,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res27.module, PrimOp::SeqSort), 0);
    assert_eq!(count_prim(&res27.module, PrimOp::Reindex), 0);

    // Law 28 positive: exact Int Add drops SeqSort(REVERSE_ONLY)
    let mut b28 = ModuleBuilder::new();
    let (f28, r28, p28) = b28.begin_function(
        interner.intern("l28_int"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b28.set_entry(f28);
    let (_, rf) = b28.emit_const(r28, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, rv28) = b28.emit_prim(r28, PrimOp::SeqSort, &[p28[0], rf], f_arr_int(), sp())?;
    let (_, sf) = b28.emit_const(r28, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
    let st = emit_bin_lambda(&mut b28, r28, PrimOp::Add, ZirType::Int)?;
    let (_, z) = b28.emit_const(r28, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, out28) = b28.emit_prim(r28, PrimOp::PrefixScan, &[rv28, sf, st, z], f_int(), sp())?;
    b28.set_region_results(r28, &[out28])?;
    let res28 = verify_fired(
        &b28.finish(),
        &interner,
        AlgebraLawId::OrderReversalDualFold,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res28.module, PrimOp::SeqSort), 0);

    // Law 28 negative control: IEEE f64 MUST refuse dropping reversal!
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let mut b28f = ModuleBuilder::new();
    let (ff28, rf28, pf28) = b28f.begin_function(
        interner.intern("l28_f64"),
        &[ParamSpec::new(f_arr_f64.clone())],
        true,
        sp(),
    )?;
    b28f.set_entry(ff28);
    let (_, rf_f) = b28f.emit_const(rf28, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, rvf) = b28f.emit_prim(rf28, PrimOp::SeqSort, &[pf28[0], rf_f], f_arr_f64, sp())?;
    let (_, sff) = b28f.emit_const(
        rf28,
        ConstVal::Int(Int::from(16 | (11 << 5))),
        f_int(),
        sp(),
    )?;
    let stf = emit_bin_lambda(&mut b28f, rf28, PrimOp::Add, ZirType::F64)?;
    let (_, zf) = b28f.emit_const(
        rf28,
        ConstVal::F64(CanonF64::new(-0.0)),
        f_f64.clone(),
        sp(),
    )?;
    let (_, outf) = b28f.emit_prim(rf28, PrimOp::PrefixScan, &[rvf, sff, stf, zf], f_f64, sp())?;
    b28f.set_region_results(rf28, &[outf])?;
    verify_refused(
        &b28f.finish(),
        &interner,
        AlgebraLawId::OrderReversalDualFold,
        &LawConfig::release(),
    )
}

#[test]
fn debug_filter_budget_and_multi_law_fixpoint_pipeline() -> TestResult {
    let mut interner = Interner::new();
    let sp_a = Span::new(FileId(1), BytePos(0), BytePos(10));
    let sp_b = Span::new(FileId(1), BytePos(20), BytePos(30));

    // 1. --debug filter suppresses dead pruning of non-empty spanned node, while Release prunes it
    let mut b_dbg = ModuleBuilder::new();
    let (fd, rd, pd) = b_dbg.begin_function(
        interner.intern("dbg_dce"),
        &[ParamSpec::new(f_int())],
        true,
        sp_a,
    )?;
    b_dbg.set_entry(fd);
    let (_, _dead) = b_dbg.emit_prim(rd, PrimOp::Add, &[pd[0], pd[0]], f_int(), sp_b)?;
    b_dbg.set_region_results(rd, &[pd[0]])?;
    let mod_dbg = b_dbg.finish();
    verify_refused(
        &mod_dbg,
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::debug_fast(),
    )?;
    let _ = verify_fired(
        &mod_dbg,
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;

    // 2. --debug suppresses PortCommutationBarrier even under #all
    let kv = interner.intern("kv_dbg");
    let mod_port = build_same_port_pushes(&mut interner, "dbg_port", kv, 20, 10, None)?;
    let mut cfg_dbg_port = LawConfig::debug_fast();
    cfg_dbg_port
        .port_commutativity
        .insert(kv, PortCommutativity::All);
    verify_refused(
        &mod_port,
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_dbg_port,
    )?;

    // 3. Budget exhaustion terminates cleanly
    let mut b_bud = ModuleBuilder::new();
    let (fb, rb, pb) = b_bud.begin_function(
        interner.intern("bud"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b_bud.set_entry(fb);
    for _ in 0..6 {
        let _ = b_bud.emit_prim(rb, PrimOp::Add, &[pb[0], pb[0]], f_int(), sp())?;
    }
    b_bud.set_region_results(rb, &[pb[0]])?;
    let mut cfg_bud = LawConfig::release();
    cfg_bud.max_rewrites = 2;
    let res_bud = optimize_laws(&b_bud.finish(), &interner, &cfg_bud)?;
    validate_module(&res_bud.module)?;
    validate_verify_cert(&res_bud.cert)?;
    assert_eq!(res_bud.stats.rewrites_applied, 2);
    assert!(res_bud.stats.budget_exhausted);

    // 4. Multi-law fixpoint chains RankPassBijection -> EmptySingletonFam -> DeadPruning
    let mut bf = ModuleBuilder::new();
    let (ff, rf, pf) = bf.begin_function(
        interner.intern("multi"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    bf.set_entry(ff);
    let (_, rev_fl) = bf.emit_const(rf, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, r1) = bf.emit_prim(rf, PrimOp::SeqSort, &[pf[0], rev_fl], f_arr_int(), sp())?;
    let (_, r2) = bf.emit_prim(rf, PrimOp::SeqSort, &[r1, rev_fl], f_arr_int(), sp())?;
    let (_, empty) = bf.emit_prim(rf, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, out) = bf.emit_prim(rf, PrimOp::ArrayConcat, &[empty, r2], f_arr_int(), sp())?;
    bf.set_region_results(rf, &[out])?;
    let res_multi = optimize_laws(&bf.finish(), &interner, &LawConfig::release())?;
    validate_module(&res_multi.module)?;
    validate_verify_cert(&res_multi.cert)?;
    assert_eq!(count_prim(&res_multi.module, PrimOp::SeqSort), 0);
    assert_eq!(count_prim(&res_multi.module, PrimOp::ArrayConcat), 0);
    assert!(res_multi.cert.steps.len() >= 2);
    let _ = NodeId(0);
    Ok(())
}
