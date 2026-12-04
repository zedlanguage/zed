//! Round 2 soundness, ABI, and IR-integrity regression suite — Part A (Items 1–5).

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_opt::{LawConfig, LawPassResult, apply_law};
use zed_span::Span;
use zed_verify::{AlgebraLawId, validate_verify_cert};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeId, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, RegionId,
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
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_atom(sym: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(sym)))
}
fn f_union(ts: Vec<ZirType>) -> EdgeFact {
    EdgeFact::typed(ZirType::Union(ts))
}

fn assert_refused(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> TestResult {
    validate_module(before)?;
    let before_hash = alpha_hash_module(before, interner)?;
    let res = apply_law(before, interner, law, config)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert!(
        res.cert.steps.is_empty(),
        "expected {law:?} to refuse, got {} steps",
        res.cert.steps.len()
    );
    assert_eq!(alpha_hash_module(&res.module, interner)?, before_hash);
    Ok(())
}

fn assert_fired(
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
    assert!(!res.cert.steps.is_empty(), "expected {law:?} to fire");
    assert_eq!(res.cert.initial, before_hash);
    assert_eq!(
        res.cert.final_addr,
        alpha_hash_module(&res.module, interner)?
    );
    Ok(res)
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

fn reindex_info(
    node: NodeId,
    interner: &Interner,
    slope: i64,
    offset: i64,
    has_val_fn: bool,
) -> NodeRemapInfo {
    NodeRemapInfo {
        node,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn,
        },
        cert: Some(make_affine_cert(interner, slope, offset)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    }
}

fn emit_id_fn(b: &mut ModuleBuilder, rid: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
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

fn emit_affine_fn(
    b: &mut ModuleBuilder,
    rid: RegionId,
    a: i64,
    c: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, ca) = b.emit_const(lr, ConstVal::Int(Int::from(a)), f_int(), sp())?;
    let (_, cc) = b.emit_const(lr, ConstVal::Int(Int::from(c)), f_int(), sp())?;
    let (_, mul) = b.emit_prim(lr, PrimOp::Mul, &[lp[0], ca], f_int(), sp())?;
    let (_, add) = b.emit_prim(lr, PrimOp::Add, &[mul, cc], f_int(), sp())?;
    b.set_region_results(lr, &[add])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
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
    rid: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    let ef = EdgeFact::typed(ty.clone());
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(ef.clone()), ParamSpec::new(ef.clone())],
    )?;
    let (_, res) = b.emit_prim(lr, op, &[lp[0], lp[1]], ef, sp())?;
    b.set_region_results(lr, &[res])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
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

// ============================================================================
// Item 1: Law 17 ElseRecovery param order [caught_atom, ...inputs]
// ============================================================================

#[test]
fn item1_else_recovery_preserves_atom_first_param_order() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let e_tag = interner.intern("boom");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    let (_, e_atom) = b.emit_const(eb, ConstVal::Atom(e_tag), f_atom(e_tag), sp())?;
    b.set_region_results(eb, &[e_atom])?;
    let (hr, hp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_atom(e_tag)), ParamSpec::new(f_int())],
    )?;
    let (_, is_boom) = b.emit_prim(hr, PrimOp::AtomIs(e_tag), &[hp[0]], f_bool(), sp())?;
    let (_, c10) = b.emit_const(hr, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, added) = b.emit_prim(hr, PrimOp::Add, &[hp[1], c10], f_int(), sp())?;
    let (b_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(b_f, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(b_f, &[c0])?;
    let (b_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut reg_fact = f_int();
    reg_fact.alias = AliasClass::Region(b_t);
    let (_, tagged) = b.emit_prim(b_t, PrimOp::Add, &[added, c10], reg_fact, sp())?;
    b.set_region_results(b_t, &[tagged])?;
    let (_, g_out) = b.emit_gamma(hr, is_boom, &[], &[b_f, b_t], &[f_int()], sp())?;
    b.set_region_results(hr, &[g_out[0]])?;
    let (_, out) = b.emit_else_handle(
        rid,
        eb,
        &[ElseArm {
            atom: e_tag,
            handler: hr,
        }],
        None,
        &[ps[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(rid, &[out[0]])?;
    let res = assert_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::ElseRecovery,
        &LawConfig::release(),
    )?;
    assert!(
        !res.module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::ElseHandle { .. }))
    );
    // Also confirms clone_region_tree remapped AliasClass::Region(b_t) to a live region!
    for ef in &res.module.edge_facts {
        if let AliasClass::Region(r) = ef.alias {
            assert!(res.module.regions.get(r).is_some());
        }
    }
    Ok(())
}

// ============================================================================
// Item 2: Law 16 FailureBubbling #errs multi-failure merge soundness
// ============================================================================

#[test]
fn item2_failure_bubbling_same_vs_distinct_and_impure_siblings() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let e1 = interner.intern("e1");
    let e2 = interner.intern("e2");
    let cfg = LawConfig::release();

    // Positive: Add(#e1, #e1) fires (identical bare atom).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, a1) = b.emit_const(rid, ConstVal::Atom(e1), f_atom(e1), sp())?;
        let (_, a2) = b.emit_const(rid, ConstVal::Atom(e1), f_atom(e1), sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[a1, a2], f_atom(e1), sp())?;
        b.set_region_results(rid, &[sum])?;
        assert_fired(&b.finish(), &interner, AlgebraLawId::FailureBubbling, &cfg)?;
    }

    // Negative 1: Add(#e1, #e2) refused (runtime merges into #errs).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, a1) = b.emit_const(rid, ConstVal::Atom(e1), f_atom(e1), sp())?;
        let (_, a2) = b.emit_const(rid, ConstVal::Atom(e2), f_atom(e2), sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[a1, a2], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[sum])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::FailureBubbling, &cfg)?;
    }

    // Negative 2: Add(#e1, x: Int | #e2) refused (x admits atom).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_union(vec![
                ZirType::Int,
                ZirType::Atom(Some(e2)),
            ]))],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, a1) = b.emit_const(rid, ConstVal::Atom(e1), f_atom(e1), sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[a1, ps[0]], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[sum])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::FailureBubbling, &cfg)?;
    }

    // Negative 3: Add(ArrayGet(a, i), #e1) refused (ArrayGet may fail with #oob).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, elem) = b.emit_prim(rid, PrimOp::ArrayGet, &[ps[0], ps[1]], f_int(), sp())?;
        let (_, a1) = b.emit_const(rid, ConstVal::Atom(e1), f_atom(e1), sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[elem, a1], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[sum])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::FailureBubbling, &cfg)?;
    }
    Ok(())
}

// ============================================================================
// Item 3: Law 21 JoinEquivalence exact wrapping, non-atom, canonical range, SeqMake
// ============================================================================

#[test]
fn item3_join_equivalence_exact_shapes_and_negative_controls() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let e = interner.intern("err");
    let cfg = LawConfig::release();

    // Negative: right-outer (4|16), full-outer (1|4|16), sym-diff (1|16), and right-anti
    // with nonzero ra (16 | (1 << 8)) must refuse Join3(∅, R) -> R.
    for bad_flags in [4i64 | 16, 1 | 4 | 16, 1 | 16, 16 | (1 << 8)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(bad_flags)), f_int(), sp())?;
        let (_, j) = b.emit_prim(rid, PrimOp::Join3, &[empty, ps[0], fl], f_map_int(), sp())?;
        b.set_region_results(rid, &[j])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
    }

    // Negative: left-outer (1|4), full-outer (1|4|16), sym-diff (1|16), and left-anti
    // with nonzero la (1 | (1 << 6)) must refuse Join3(L, ∅) -> L.
    for bad_flags in [1i64 | 4, 1 | 4 | 16, 1 | 16, 1 | (1 << 6)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(bad_flags)), f_int(), sp())?;
        let (_, j) = b.emit_prim(rid, PrimOp::Join3, &[ps[0], empty, fl], f_map_int(), sp())?;
        b.set_region_results(rid, &[j])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
    }

    // Negative: Join3(∅, r_atom, 16) refused when r_atom admits atom.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_union(vec![
                ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
                ZirType::Atom(Some(e)),
            ]))],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (_, j) = b.emit_prim(rid, PrimOp::Join3, &[empty, ps[0], fl], f_map_int(), sp())?;
        b.set_region_results(rid, &[j])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
    }

    // Negative: JoinDiff(x, x, 0) and JoinNWay(6, x, x) refused when x admits atom.
    for op in [PrimOp::JoinDiff, PrimOp::JoinNWay] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_union(vec![
                ZirType::Array(Box::new(ZirType::Int)),
                ZirType::Atom(Some(e)),
            ]))],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let out = if op == PrimOp::JoinDiff {
            let (_, m0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            b.emit_prim(rid, op, &[ps[0], ps[0], m0], f_map_int(), sp())?
                .1
        } else {
            let (_, m6) = b.emit_const(rid, ConstVal::Int(Int::from(6)), f_int(), sp())?;
            b.emit_prim(rid, op, &[m6, ps[0], ps[0]], f_arr_int(), sp())?
                .1
        };
        b.set_region_results(rid, &[out])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
    }

    // Negative: JoinNWay(4, p, p) refused on uncanonicalized seq param p.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, m4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, j) = b.emit_prim(
            rid,
            PrimOp::JoinNWay,
            &[m4, ps[0], ps[0]],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[j])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
    }

    // Negative: JoinDiff(int, int, 0) refused (not Map/Set).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, m0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, jd) = b.emit_prim(
            rid,
            PrimOp::JoinDiff,
            &[ps[0], ps[0], m0],
            f_map_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[jd])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
    }

    // Positive: JoinNWay(4, SeqMake([]), SeqMake([])) and JoinNWay(4/5, JoinNWay(4, a, b), same).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, emp) = b.emit_prim(rid, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
        let (_, m4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, j) = b.emit_prim(rid, PrimOp::JoinNWay, &[m4, emp, emp], f_arr_int(), sp())?;
        b.set_region_results(rid, &[j])?;
        assert_fired(&b.finish(), &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
    }
    for outer_mode in [4i64, 5] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, m4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, canon) = b.emit_prim(
            rid,
            PrimOp::JoinNWay,
            &[m4, ps[0], ps[1]],
            f_arr_int(),
            sp(),
        )?;
        let (_, mo) = b.emit_const(rid, ConstVal::Int(Int::from(outer_mode)), f_int(), sp())?;
        let (_, j) = b.emit_prim(
            rid,
            PrimOp::JoinNWay,
            &[mo, canon, canon],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[j])?;
        assert_fired(&b.finish(), &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
    }

    // Positive: JoinNWay(6, a, a) emits PrimOp::SeqMake (NOT ArrayMake).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, m6) = b.emit_const(rid, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (_, j) = b.emit_prim(
            rid,
            PrimOp::JoinNWay,
            &[m6, ps[0], ps[0]],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[j])?;
        let res = assert_fired(&b.finish(), &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
        assert!(
            res.module
                .nodes
                .iter_enumerated()
                .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::SeqMake)))
        );
        assert!(
            !res.module
                .nodes
                .iter_enumerated()
                .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::ArrayMake)))
        );
    }
    Ok(())
}

// ============================================================================
// Item 4: Laws 8 & 9 (SetUnion disjointness/idempotence + SingletonFold float/fact)
// ============================================================================

#[test]
fn item4_set_union_disjointness_and_singleton_scan_float_guard() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let cfg = LawConfig::release();

    // Negative: dynamic SetUnion(s1, s2) with non-idempotent Add -> refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_set_int()), ParamSpec::new(f_set_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, u) = b.emit_prim(rid, PrimOp::SetUnion, &[ps[0], ps[1]], f_set_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, fold) =
            b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, step, zero], f_int(), sp())?;
        b.set_region_results(rid, &[fold])?;
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &cfg,
        )?;
    }

    // Negative: overlapping SetMake({1,2}, {2,3}) with Add -> refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, s1) = b.emit_prim(rid, PrimOp::SetMake, &[c1, c2], f_set_int(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::SetMake, &[c2, c3], f_set_int(), sp())?;
        let (_, u) = b.emit_prim(rid, PrimOp::SetUnion, &[s1, s2], f_set_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, fold) =
            b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, step, zero], f_int(), sp())?;
        b.set_region_results(rid, &[fold])?;
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &cfg,
        )?;
    }

    // Negative: non-const SetMake({p, 1}) and nested SetUnion(SetUnion(a, b), {1}) with Add refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, s1) = b.emit_prim(rid, PrimOp::SetMake, &[ps[0], c1], f_set_int(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::SetMake, &[c2], f_set_int(), sp())?;
        let (_, u) = b.emit_prim(rid, PrimOp::SetUnion, &[s1, s2], f_set_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, fold) =
            b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, step, zero], f_int(), sp())?;
        b.set_region_results(rid, &[fold])?;
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &cfg,
        )?;
    }
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_set_int()), ParamSpec::new(f_set_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, u0) = b.emit_prim(rid, PrimOp::SetUnion, &[ps[0], ps[1]], f_set_int(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::SetMake, &[c1], f_set_int(), sp())?;
        let (_, u) = b.emit_prim(rid, PrimOp::SetUnion, &[u0, s2], f_set_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, fold) =
            b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, step, zero], f_int(), sp())?;
        b.set_region_results(rid, &[fold])?;
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &cfg,
        )?;
    }

    // Negative: scalar PrefixScan on SetUnion (even statically disjoint or BitOr) MUST refuse!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, c4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, s1) = b.emit_prim(rid, PrimOp::SetMake, &[c1, c2], f_set_int(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::SetMake, &[c3, c4], f_set_int(), sp())?;
        let (_, u) = b.emit_prim(rid, PrimOp::SetUnion, &[s1, s2], f_set_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, fold) =
            b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, step, zero], f_int(), sp())?;
        b.set_region_results(rid, &[fold])?;
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &cfg,
        )?;
    }
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_set_int()), ParamSpec::new(f_set_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, u) = b.emit_prim(rid, PrimOp::SetUnion, &[ps[0], ps[1]], f_set_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::BitOr, ZirType::Int)?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, fold) =
            b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, step, zero], f_int(), sp())?;
        b.set_region_results(rid, &[fold])?;
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &cfg,
        )?;
    }

    // Law 8 SingletonFold: collection-returning inclusive scan on [x: f64] MUST keep Apply(Add, 0.0, x).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_f64())], true, sp())?;
        b.set_entry(fid);
        let f_arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
        let (_, single) = b.emit_prim(rid, PrimOp::ArrayMake, &[ps[0]], f_arr_f64.clone(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, ZirType::F64)?;
        let (_, zero) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[single, fl, step, zero],
            f_arr_f64,
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let res = assert_fired(&b.finish(), &interner, AlgebraLawId::SingletonFold, &cfg)?;
        assert!(
            res.module
                .nodes
                .iter_enumerated()
                .any(|(_, n)| matches!(n.kind, NodeKind::Apply { .. }))
        );
    }

    // Law 8 SingletonFold: collection-returning inclusive scan on SeqMake([x: int]) simplifies.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, single) = b.emit_prim(rid, PrimOp::SeqMake, &[ps[0]], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[single, fl, step, zero],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let res = assert_fired(&b.finish(), &interner, AlgebraLawId::SingletonFold, &cfg)?;
        assert!(
            res.module
                .nodes
                .iter_enumerated()
                .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::SeqMake)))
        );
    }

    // Law 7 EmptyFold on SeqMake([]) (collection scan -> SeqMake) and Law 8 no-init singleton fold/exclusive.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, empty_seq) = b.emit_prim(rid, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
        let (_, fl0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
        let (_, s_emp) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[empty_seq, fl0, step],
            f_arr_int(),
            sp(),
        )?;
        let (_, single) = b.emit_prim(rid, PrimOp::ArrayMake, &[ps[0]], f_arr_int(), sp())?;
        let (_, s_no_init) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[single, fl0, step],
            f_arr_int(),
            sp(),
        )?;
        let (_, fl_ex) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, s_ex_no_init) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[single, fl_ex, step],
            f_arr_int(),
            sp(),
        )?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[s_emp, s_no_init, s_ex_no_init],
            EdgeFact::default(),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let m = b.finish();
        assert_fired(&m, &interner, AlgebraLawId::EmptyFold, &cfg)?;
        assert_fired(&m, &interner, AlgebraLawId::SingletonFold, &cfg)?;
    }
    Ok(())
}

// ============================================================================
// Item 5: AliasClass::Region remapping, MapMake no-orphan refusal, path compression
// ============================================================================

#[test]
fn item5_alias_region_remap_partial_const_map_and_subst_chain() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let cfg = LawConfig::release();

    // 1. Dead earlier region pruned while live node references live region + dead region.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (dead_r, dead_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(dead_r, &[dead_p[0]])?;
        let _dead_lam = b.emit_lambda(
            rid,
            dead_r,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (live_r, live_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let mut live_fact = f_int();
        live_fact.alias = AliasClass::Region(live_r);
        let (_, add1) = b.emit_prim(
            live_r,
            PrimOp::Add,
            &[live_p[0], live_p[0]],
            live_fact,
            sp(),
        )?;
        b.set_region_results(live_r, &[add1])?;
        let (_, live_lam) = b.emit_lambda(
            rid,
            live_r,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let mut stale_fact = f_int();
        stale_fact.alias = AliasClass::Region(dead_r);
        let (_, kept) = b.emit_prim(rid, PrimOp::Add, &[ps[0], ps[0]], stale_fact, sp())?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[live_lam, kept],
            EdgeFact::default(),
            sp(),
        )?;
        // Also emit a dead value referenced as keypath source + DynamicKey to cover metadata pruning.
        let (_, dead_src) = b.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        let (_, dead_key) = b.emit_const(rid, ConstVal::Int(Int::from(8)), f_int(), sp())?;
        b.set_region_results(rid, &[tup])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: kept,
            source: Some(ps[0]),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(dead_key)]),
            origin: OriginDescriptor::synthetic(),
        });
        m.keypaths.push(ValueKeyPath {
            value: tup,
            source: Some(dead_src),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![]),
            origin: OriginDescriptor::synthetic(),
        });
        let res = assert_fired(&m, &interner, AlgebraLawId::DeadPruning, &cfg)?;
        for ef in &res.module.edge_facts {
            if let AliasClass::Region(r) = ef.alias {
                assert!(res.module.regions.get(r).is_some());
            }
        }
        assert!(
            res.module
                .edge_facts
                .iter()
                .any(|ef| matches!(ef.alias, AliasClass::Region(_)))
        );
    }

    // 2. Partial-const MapMake under Law 3 refuses cleanly with ZERO orphan nodes.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, v2) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, map) = b.emit_prim(
            rid,
            PrimOp::MapMake,
            &[k1, v1, ps[0], v2],
            f_map_int(),
            sp(),
        )?;
        let kfn = emit_affine_fn(&mut b, rid, 2, 1)?;
        let (rnid, out) = b.emit_prim(rid, PrimOp::Reindex, &[map, kfn], f_map_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(reindex_info(rnid, &interner, 2, 1, false));
        let node_count_before = m.nodes.len();
        let res = apply_law(&m, &interner, AlgebraLawId::FamReindexFusion, &cfg)?;
        validate_module(&res.module)?;
        assert!(res.cert.steps.is_empty());
        assert_eq!(res.module.nodes.len(), node_count_before);
    }

    // 3. Multi-hop substitution chain exercises flatten_substitutions path compression.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let id_fn = emit_id_fn(&mut b, rid)?;
        let (n1, s1) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_fn], f_map_int(), sp())?;
        let (n2, s2) = b.emit_prim(rid, PrimOp::Reindex, &[s1, id_fn], f_map_int(), sp())?;
        let (n3, s3) = b.emit_prim(rid, PrimOp::Reindex, &[s2, id_fn], f_map_int(), sp())?;
        b.set_region_results(rid, &[s3])?;
        let mut m = b.finish();
        for nid in [n1, n2, n3] {
            m.remaps.push(reindex_info(nid, &interner, 1, 0, false));
        }
        let res = assert_fired(&m, &interner, AlgebraLawId::IdentityReindex, &cfg)?;
        let func = res.module.funcs.get(fid).ok_or("missing func")?;
        let body = res.module.regions.get(func.body).ok_or("missing body")?;
        assert_eq!(body.results[0], body.params[0]);
    }

    // 4. LoadParam(1) inside 2-arg predicate MUST disqualify is_key_only_binary_pred (Laws 5 & 22).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, j) = b.emit_prim(rid, PrimOp::Join3, &[ps[0], ps[1], fl], f_map_int(), sp())?;
        let (lr, _) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, v_load) = b.emit_load_param(lr, 1, f_int(), sp())?;
        let (_, c5) = b.emit_const(lr, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, cmp) = b.emit_prim(lr, PrimOp::Gt, &[v_load, c5], f_bool(), sp())?;
        b.set_region_results(lr, &[cmp])?;
        let (_, pred_lp1) = b.emit_lambda(
            rid,
            lr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn1, d1) = b.emit_prim(rid, PrimOp::Discard, &[j, pred_lp1], f_map_int(), sp())?;
        let kfn = emit_affine_fn(&mut b, rid, 2, 1)?;
        let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], kfn], f_map_int(), sp())?;
        let (dn2, d2) = b.emit_prim(rid, PrimOp::Discard, &[reidx, pred_lp1], f_map_int(), sp())?;
        let (_, tup) = b.emit_prim(rid, PrimOp::TupleMake, &[d1, d2], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[tup])?;
        let mut m = b.finish();
        m.remaps.push(reindex_info(rn, &interner, 2, 1, false));
        for dn in [dn1, dn2] {
            m.remaps.push(NodeRemapInfo {
                node: dn,
                op: ZirRemapOp::Discard { top_down: false },
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        assert_refused(&m, &interner, AlgebraLawId::PredicatePushdown, &cfg)?;
        assert_refused(&m, &interner, AlgebraLawId::DiscardReindexCommutation, &cfg)?;
    }
    Ok(())
}
