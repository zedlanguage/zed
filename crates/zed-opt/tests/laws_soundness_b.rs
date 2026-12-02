//! Round 2 soundness, ABI, and negative-control regression suite — Part B (Items 6–10).

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{LawConfig, LawPassResult, PortCommutativity, apply_law};
use zed_span::Span;
use zed_verify::{AlgebraLawId, validate_verify_cert};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeId, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp,
    Purity, RegionId, RegionKind, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
    validate_module,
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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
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

fn discard_info(node: NodeId, top_down: bool, policy: EmptyLevelPolicy) -> NodeRemapInfo {
    NodeRemapInfo {
        node,
        op: ZirRemapOp::Discard { top_down },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: policy,
        may_collide: false,
    }
}

fn emit_pred_gt(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arity: usize,
    use_arg: usize,
    threshold: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let specs = vec![ParamSpec::new(f_int()); arity];
    let (lr, lp) = b.create_region(RegionKind::Lambda, &specs)?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(threshold)), f_int(), sp())?;
    let (_, cmp) = b.emit_prim(lr, PrimOp::Gt, &[lp[use_arg], c], f_bool(), sp())?;
    b.set_region_results(lr, &[cmp])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
        u32::try_from(arity)?,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int; arity],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    Ok(lam)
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
// Item 6: Laws 13 & 18 (FixFusion pre/post-inc & nested capture; Gamma non-strict)
// ============================================================================

#[test]
fn item6_fix_fusion_and_conditional_commuting_negative_controls() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let cfg = LawConfig::release();

    // 1. FixFusion negative: pre-increment (i < 5) vs post-increment (next_i < 5) refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let make_loop =
            |b: &mut ModuleBuilder, post_inc: bool| -> Result<RegionId, Box<dyn Error>> {
                let (tb, tp) = b.create_region(
                    RegionKind::ThetaBody,
                    &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                )?;
                let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
                let (_, lim) = b.emit_const(tb, ConstVal::Int(Int::from(5)), f_int(), sp())?;
                let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
                let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], tp[0]], f_int(), sp())?;
                let lhs = if post_inc { ni } else { tp[0] };
                let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[lhs, lim], f_bool(), sp())?;
                b.set_region_results(tb, &[cond, ni, na])?;
                Ok(tb)
            };
        let tb1 = make_loop(&mut b, true)?;
        let tb2 = make_loop(&mut b, false)?;
        let (_, o1) = b.emit_theta(rid, tb1, &[c0, c0], &[f_int(), f_int()], sp())?;
        let (_, o2) = b.emit_theta(rid, tb2, &[c0, c0], &[f_int(), f_int()], sp())?;
        let (_, res) = b.emit_prim(rid, PrimOp::Add, &[o1[1], o2[1]], f_int(), sp())?;
        b.set_region_results(rid, &[res])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::FixFusion, &cfg)?;
    }

    // 2. FixFusion negative: nested Gamma in b2 lexically captures out1[1] -> refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb1, tp1) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, one1) = b.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, lim1) = b.emit_const(tb1, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, ni1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], one1], f_int(), sp())?;
        let (_, na1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[1], tp1[0]], f_int(), sp())?;
        let (_, cond1) = b.emit_prim(tb1, PrimOp::Lt, &[ni1, lim1], f_bool(), sp())?;
        b.set_region_results(tb1, &[cond1, ni1, na1])?;
        let (_, o1) = b.emit_theta(rid, tb1, &[c0, c0], &[f_int(), f_int()], sp())?;

        let (tb2, tp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, lim2) = b.emit_const(tb2, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], f_int(), sp())?;
        let (_, flag) = b.emit_const(tb2, ConstVal::Bool(true), f_bool(), sp())?;
        let (gf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gf, &[tp2[1]])?;
        let (gt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cap) = b.emit_prim(gt, PrimOp::Add, &[tp2[1], o1[1]], f_int(), sp())?;
        b.set_region_results(gt, &[cap])?;
        let (_, na2) = b.emit_gamma(tb2, flag, &[], &[gf, gt], &[f_int()], sp())?;
        let (_, cond2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, lim2], f_bool(), sp())?;
        b.set_region_results(tb2, &[cond2, ni2, na2[0]])?;
        let (_, o2) = b.emit_theta(rid, tb2, &[c0, c0], &[f_int(), f_int()], sp())?;
        b.set_region_results(rid, &[o2[1]])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::FixFusion, &cfg)?;
    }

    // 2b. FixFusion negative: nested ElseHandle arm in b2 captures out1[1] -> refused.
    {
        let e = interner.intern("e");
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb1, tp1) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, one1) = b.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, lim1) = b.emit_const(tb1, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, ni1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], one1], f_int(), sp())?;
        let (_, na1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[1], tp1[0]], f_int(), sp())?;
        let (_, cond1) = b.emit_prim(tb1, PrimOp::Lt, &[ni1, lim1], f_bool(), sp())?;
        b.set_region_results(tb1, &[cond1, ni1, na1])?;
        let (_, o1) = b.emit_theta(rid, tb1, &[c0, c0], &[f_int(), f_int()], sp())?;

        let (tb2, tp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, lim2) = b.emit_const(tb2, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], f_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        b.set_region_results(eb, &[tp2[1]])?;
        let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_atom(e))])?;
        let (_, cap) = b.emit_prim(eh, PrimOp::Add, &[tp2[1], o1[1]], f_int(), sp())?;
        b.set_region_results(eh, &[cap])?;
        let (_, na2) = b.emit_else_handle(
            tb2,
            eb,
            &[ElseArm {
                atom: e,
                handler: eh,
            }],
            None,
            &[],
            &[f_int()],
            sp(),
        )?;
        let (_, cond2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, lim2], f_bool(), sp())?;
        b.set_region_results(tb2, &[cond2, ni2, na2[0]])?;
        let (_, o2) = b.emit_theta(rid, tb2, &[c0, c0], &[f_int(), f_int()], sp())?;
        b.set_region_results(rid, &[o2[1]])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::FixFusion, &cfg)?;
    }

    // 3. ConditionalCommuting negative: non-strict IsAnyAtom, TupleMake, Eq refused.
    for op in [PrimOp::IsAnyAtom, PrimOp::TupleMake, PrimOp::Eq] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_bool())], true, sp())?;
        b.set_entry(fid);
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c1) = b.emit_const(bf, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.set_region_results(bf, &[c1])?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c2) = b.emit_const(bt, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        b.set_region_results(bt, &[c2])?;
        let (_, g) = b.emit_gamma(rid, ps[0], &[], &[bf, bt], &[f_int()], sp())?;
        let out = if op == PrimOp::IsAnyAtom {
            b.emit_prim(rid, op, &[g[0]], f_bool(), sp())?.1
        } else {
            let (_, k) = b.emit_const(rid, ConstVal::Int(Int::from(9)), f_int(), sp())?;
            b.emit_prim(rid, op, &[g[0], k], EdgeFact::default(), sp())?
                .1
        };
        b.set_region_results(rid, &[out])?;
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::ConditionalCommuting,
            &cfg,
        )?;
    }
    Ok(())
}

// ============================================================================
// Item 7: Exhaustive PrimOp purity whitelist & iterative compound is_float_type
// ============================================================================

#[test]
fn item7_impure_prims_never_pruned_and_compound_float_types_guarded() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let cfg = LawConfig::release();

    for (op, nargs) in [
        (PrimOp::Pow, 2usize),
        (PrimOp::Shl, 2),
        (PrimOp::Shr, 2),
        (PrimOp::BytesMake, 1),
        (PrimOp::ArraySlice, 3),
        (PrimOp::SeqChunkBy, 2),
        (PrimOp::JoinNWay, 3),
    ] {
        let mut b = ModuleBuilder::new();
        let specs = vec![ParamSpec::new(EdgeFact::default()); nargs];
        let (fid, rid, ps) = b.begin_function(f, &specs, true, sp())?;
        b.set_entry(fid);
        let _dead = b.emit_prim(rid, op, &ps, EdgeFact::default(), sp())?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(rid, &[c0])?;
        assert_refused(&b.finish(), &interner, AlgebraLawId::DeadPruning, &cfg)?;
    }

    let fld = interner.intern("x");
    for float_ty in [
        ZirType::Tuple(vec![ZirType::Int, ZirType::F64]),
        ZirType::Record(vec![(fld, ZirType::F32)]),
        ZirType::Map(Box::new(ZirType::F64), Box::new(ZirType::Int)),
        ZirType::Set(Box::new(ZirType::F64)),
    ] {
        let ef = EdgeFact::typed(float_ty.clone());
        let f_arr = EdgeFact::typed(ZirType::Array(Box::new(float_ty.clone())));
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr.clone()),
                ParamSpec::new(f_arr.clone()),
                ParamSpec::new(ef.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, cat) = b.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], f_arr, sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, float_ty)?;
        let (_, fold) = b.emit_prim(rid, PrimOp::PrefixScan, &[cat, fl, step, ps[2]], ef, sp())?;
        b.set_region_results(rid, &[fold])?;
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &cfg,
        )?;
    }
    Ok(())
}

// ============================================================================
// Item 8: Runtime Discard calling convention across Laws 4, 5, 20, 22
// ============================================================================

#[test]
fn item8_discard_calling_convention_laws_4_5_20_22() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let e = interner.intern("err");
    let cfg = LawConfig::release();

    // Law 4 positive: 2-arg (k, v) discard fusion produces a 2-arg predicate.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let p1 = emit_pred_gt(&mut b, rid, 2, 0, 1)?;
        let p2 = emit_pred_gt(&mut b, rid, 2, 1, 5)?;
        let (n1, d1) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], p1], f_map_int(), sp())?;
        let (n2, d2) = b.emit_prim(rid, PrimOp::Discard, &[d1, p2], f_map_int(), sp())?;
        b.set_region_results(rid, &[d2])?;
        let mut m = b.finish();
        m.remaps
            .push(discard_info(n1, true, EmptyLevelPolicy::DropExplicit));
        m.remaps
            .push(discard_info(n2, true, EmptyLevelPolicy::DropExplicit));
        let res = assert_fired(&m, &interner, AlgebraLawId::DiscardIdentityFusion, &cfg)?;
        let has_2arg = res.module.nodes.iter_enumerated().any(|(_, n)| {
            matches!(
                n.kind,
                NodeKind::Lambda {
                    param_count: 2,
                    result_count: 1,
                    ..
                }
            )
        });
        assert!(has_2arg);
    }

    // Law 4 negative controls: mismatched top_down, policy, or arity refused.
    for (td2, pol2, ar2) in [
        (false, EmptyLevelPolicy::DropExplicit, 1usize),
        (true, EmptyLevelPolicy::PreserveEmpty, 1),
        (true, EmptyLevelPolicy::DropExplicit, 2),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let p1 = emit_pred_gt(&mut b, rid, 1, 0, 1)?;
        let p2 = emit_pred_gt(&mut b, rid, ar2, 0, 5)?;
        let (n1, d1) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], p1], f_map_int(), sp())?;
        let (n2, d2) = b.emit_prim(rid, PrimOp::Discard, &[d1, p2], f_map_int(), sp())?;
        b.set_region_results(rid, &[d2])?;
        let mut m = b.finish();
        m.remaps
            .push(discard_info(n1, true, EmptyLevelPolicy::DropExplicit));
        m.remaps.push(discard_info(n2, td2, pol2));
        assert_refused(&m, &interner, AlgebraLawId::DiscardIdentityFusion, &cfg)?;
    }

    // Law 5: 2-arg key-only ok, 1-arg value ok (+/- pure val_fn), failing val_fn refused, 2-arg val refused.
    for (pred_arity, with_val_fn, failing_val_fn, pred_uses_val) in [
        (2usize, false, false, false),
        (1, false, false, false),
        (1, true, false, false),
        (1, true, true, false),
        (2, false, false, true),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let kfn = emit_affine_fn(&mut b, rid, 2, 1)?;
        let mut r_in = vec![ps[0], kfn];
        if with_val_fn {
            let vfn = if failing_val_fn {
                let (lr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                let (_, ea) = b.emit_const(lr, ConstVal::Atom(e), f_atom(e), sp())?;
                b.set_region_results(lr, &[ea])?;
                b.emit_lambda(rid, lr, 1, 1, &[], EdgeFact::default(), sp())?
                    .1
            } else {
                emit_affine_fn(&mut b, rid, 3, 0)?
            };
            r_in.push(vfn);
        }
        let (rnid, reidx) = b.emit_prim(rid, PrimOp::Reindex, &r_in, f_map_int(), sp())?;
        let p = emit_pred_gt(&mut b, rid, pred_arity, usize::from(pred_uses_val), 5)?;
        let (dnid, disc) = b.emit_prim(rid, PrimOp::Discard, &[reidx, p], f_map_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps
            .push(reindex_info(rnid, &interner, 2, 1, with_val_fn));
        m.remaps
            .push(discard_info(dnid, false, EmptyLevelPolicy::PreserveEmpty));
        if failing_val_fn || pred_uses_val {
            assert_refused(&m, &interner, AlgebraLawId::DiscardReindexCommutation, &cfg)?;
        } else {
            assert_fired(&m, &interner, AlgebraLawId::DiscardReindexCommutation, &cfg)?;
        }
    }

    // Law 20: MapMake([(1, 100), (200, 2)]) under 1-arg value pred vs 2-arg key/val preds.
    for (arity, arg_idx, expected_k, expected_v) in [
        (1usize, 0usize, 1i64, 100i64),
        (2, 0, 200, 2),
        (2, 1, 1, 100),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(100)), f_int(), sp())?;
        let (_, k2) = b.emit_const(rid, ConstVal::Int(Int::from(200)), f_int(), sp())?;
        let (_, v2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, map) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1, k2, v2], f_map_int(), sp())?;
        let p = emit_pred_gt(&mut b, rid, arity, arg_idx, 50)?;
        let (dnid, disc) = b.emit_prim(rid, PrimOp::Discard, &[map, p], f_map_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps
            .push(discard_info(dnid, false, EmptyLevelPolicy::PreserveEmpty));
        let res = assert_fired(&m, &interner, AlgebraLawId::DiscardFamFusion, &cfg)?;
        let mm_id = res
            .module
            .nodes
            .iter_enumerated()
            .find_map(|(id, n)| matches!(n.kind, NodeKind::Prim(PrimOp::MapMake)).then_some(id))
            .ok_or("expected fused MapMake")?;
        let in_slice = res.module.node_inputs(mm_id).ok_or("mm inputs")?;
        assert_eq!(in_slice.len(), 2);
        let val_const = |vid: ValueId| -> Option<&ConstVal> {
            let cid = res.module.nodes.iter_enumerated().find_map(|(nid, n)| {
                let outs = res.module.node_outputs(nid)?;
                if outs.contains(&vid)
                    && let NodeKind::Const(cid) = n.kind
                {
                    return Some(cid);
                }
                None
            })?;
            res.module.consts.get(cid)
        };
        assert_eq!(
            val_const(in_slice[0]),
            Some(&ConstVal::Int(Int::from(expected_k)))
        );
        assert_eq!(
            val_const(in_slice[1]),
            Some(&ConstVal::Int(Int::from(expected_v)))
        );
    }

    // Law 20 negative controls: 2-arg pred on ArrayMake refused; non-int value under int cmp refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, arr) = b.emit_prim(
            rid,
            PrimOp::ArrayMake,
            &[c1],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp(),
        )?;
        let p2 = emit_pred_gt(&mut b, rid, 2, 0, 0)?;
        let (dn, disc) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[arr, p2],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp(),
        )?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps
            .push(discard_info(dn, false, EmptyLevelPolicy::PreserveEmpty));
        assert_refused(&m, &interner, AlgebraLawId::DiscardFamFusion, &cfg)?;
    }
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, vb) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
        let (_, map) = b.emit_prim(rid, PrimOp::MapMake, &[k1, vb], f_map_int(), sp())?;
        let p1 = emit_pred_gt(&mut b, rid, 1, 0, 0)?;
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[map, p1], f_map_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps
            .push(discard_info(dn, false, EmptyLevelPolicy::PreserveEmpty));
        assert_refused(&m, &interner, AlgebraLawId::DiscardFamFusion, &cfg)?;
    }

    // Law 22: left_semi pushes 1-arg pred to L ONLY; non-semi inner Join3 refuses 1-arg pred.
    for (flags, should_fire) in [(4i64 | (2 << 10), true), (4i64, false)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let (_, j) = b.emit_prim(rid, PrimOp::Join3, &[ps[0], ps[1], fl], f_map_int(), sp())?;
        let p1 = emit_pred_gt(&mut b, rid, 1, 0, 10)?;
        let (dnid, d) = b.emit_prim(rid, PrimOp::Discard, &[j, p1], f_map_int(), sp())?;
        b.set_region_results(rid, &[d])?;
        let mut m = b.finish();
        m.remaps
            .push(discard_info(dnid, false, EmptyLevelPolicy::PreserveEmpty));
        if should_fire {
            let res = assert_fired(&m, &interner, AlgebraLawId::PredicatePushdown, &cfg)?;
            let disc_count = res
                .module
                .nodes
                .iter_enumerated()
                .filter(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::Discard)))
                .count();
            assert_eq!(disc_count, 1, "left_semi must push Discard to L only");
        } else {
            assert_refused(&m, &interner, AlgebraLawId::PredicatePushdown, &cfg)?;
        }
    }
    Ok(())
}

// ============================================================================
// Items 9 & 10: Laws 23, 24, 25, 28 soundness + budget_exhausted
// ============================================================================

#[test]
fn item9_and_10_laws_23_24_25_28_and_budget_exhausted() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let e = interner.intern("err");
    let port = interner.intern("io");
    let fld = interner.intern("k");
    let cfg = LawConfig::release();

    let run_l23 = |mode: u8| -> TestResult {
        let st_fact = EdgeFact::typed(ZirType::State(port));
        let st_imp = EdgeFact {
            purity: Purity::Impure,
            ..st_fact.clone()
        };
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(st_fact),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, v2) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (s1, s2) = match mode {
            0 => (
                Some(KeyStep::DynamicKey(ps[1])),
                Some(KeyStep::DynamicKey(ps[2])),
            ),
            1 => (Some(KeyStep::DynamicKey(c1)), Some(KeyStep::Field(fld))),
            2 => (Some(KeyStep::Field(fld)), Some(KeyStep::DynamicKey(c1))),
            3 => (None, None),
            _ => (Some(KeyStep::DynamicKey(c1)), Some(KeyStep::DynamicKey(c2))),
        };
        let (_, o1) = b.emit_port_call(
            rid,
            port,
            PortOp::Push,
            &[ps[0], v1],
            std::slice::from_ref(&st_imp),
            sp(),
        )?;
        let (_, o2) = b.emit_port_call(rid, port, PortOp::Push, &[o1[0], v2], &[st_imp], sp())?;
        b.set_region_results(rid, &[o2[0]])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath::root(
            v1,
            KeyPath::from_steps(s1.into_iter().collect()),
            OriginDescriptor::synthetic(),
        ));
        m.keypaths.push(ValueKeyPath::root(
            v2,
            KeyPath::from_steps(s2.into_iter().collect()),
            OriginDescriptor::synthetic(),
        ));
        let mut l23_cfg = LawConfig::release();
        l23_cfg
            .port_commutativity
            .insert(port, PortCommutativity::Keypath);
        if mode < 4 {
            assert_refused(
                &m,
                &interner,
                AlgebraLawId::PortCommutationBarrier,
                &l23_cfg,
            )
        } else {
            assert_fired(
                &m,
                &interner,
                AlgebraLawId::PortCommutationBarrier,
                &l23_cfg,
            )
            .map(|_| ())
        }
    };
    for mode in 0..=4 {
        run_l23(mode)?;
    }

    // Law 23 extra: DistinctKeys with non-const tuple payload + cross-port None/Keypath refused.
    {
        let st_fact = EdgeFact::typed(ZirType::State(port));
        let st_imp = EdgeFact {
            purity: Purity::Impure,
            ..st_fact.clone()
        };
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(st_fact), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, t1) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[ps[1], c0],
            EdgeFact::default(),
            sp(),
        )?;
        let (_, t2) = b.emit_prim(rid, PrimOp::TupleMake, &[c0, c0], EdgeFact::default(), sp())?;
        let (_, o1) = b.emit_port_call(
            rid,
            port,
            PortOp::Push,
            &[ps[0], t1],
            std::slice::from_ref(&st_imp),
            sp(),
        )?;
        let (_, o2) = b.emit_port_call(rid, port, PortOp::Push, &[o1[0], t2], &[st_imp], sp())?;
        b.set_region_results(rid, &[o2[0]])?;
        let mut dk_cfg = LawConfig::release();
        dk_cfg
            .port_commutativity
            .insert(port, PortCommutativity::DistinctKeys);
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::PortCommutationBarrier,
            &dk_cfg,
        )?;
    }

    // Law 10 & Law 20 extra branch coverage: non-const Ge pred + failing val_fn MapReduceFusion.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(50)), f_int(), sp())?;
        let (_, map) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1], f_map_int(), sp())?;
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c50) = b.emit_const(lr, ConstVal::Int(Int::from(50)), f_int(), sp())?;
        let (_, ge) = b.emit_prim(lr, PrimOp::Ge, &[lp[0], c50], f_bool(), sp())?;
        b.set_region_results(lr, &[ge])?;
        let (_, pge) = b.emit_lambda(
            rid,
            lr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[map, pge], f_map_int(), sp())?;
        // Also MapReduceFusion negative with non-const / failing val_fn.
        let kfn = emit_id_fn(&mut b, rid)?;
        let (vr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, ea) = b.emit_const(vr, ConstVal::Atom(e), f_atom(e), sp())?;
        b.set_region_results(vr, &[ea])?;
        let (_, bad_v) = b.emit_lambda(rid, vr, 1, 1, &[], EdgeFact::default(), sp())?;
        let (rn, reidx) =
            b.emit_prim(rid, PrimOp::Reindex, &[disc, kfn, bad_v], f_map_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[reidx, fl, step, ps[0]],
            f_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let mut m = b.finish();
        m.remaps
            .push(discard_info(dn, false, EmptyLevelPolicy::PreserveEmpty));
        m.remaps.push(reindex_info(rn, &interner, 1, 0, true));
        assert_fired(&m, &interner, AlgebraLawId::DiscardFamFusion, &cfg)?;
        assert_refused(&m, &interner, AlgebraLawId::MapReduceFusion, &cfg)?;
    }

    // Law 24 negative: MapGet(Reindex(m, id, λv: Unknown. 42), k) refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let kfn = emit_id_fn(&mut b, rid)?;
        let (vr, _) =
            b.create_region(RegionKind::Lambda, &[ParamSpec::new(EdgeFact::default())])?;
        let (_, c42) = b.emit_const(vr, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        b.set_region_results(vr, &[c42])?;
        let (_, vfn) = b.emit_lambda(rid, vr, 1, 1, &[], EdgeFact::default(), sp())?;
        let (rnid, reidx) =
            b.emit_prim(rid, PrimOp::Reindex, &[ps[0], kfn, vfn], f_map_int(), sp())?;
        let (_, got) = b.emit_prim(rid, PrimOp::MapGet, &[reidx, ps[1]], f_int(), sp())?;
        b.set_region_results(rid, &[got])?;
        let mut m = b.finish();
        m.remaps.push(reindex_info(rnid, &interner, 1, 0, true));
        assert_refused(&m, &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
    }

    // Law 25 negative: MapGet(Group(m, g), k) with atom-admitting out_fact refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let gfn = emit_id_fn(&mut b, rid)?;
        let f_grp = EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Array(Box::new(ZirType::Int))),
        ));
        let (gnid, grp) = b.emit_prim(rid, PrimOp::Group, &[ps[0], gfn], f_grp, sp())?;
        let (_, got) = b.emit_prim(
            rid,
            PrimOp::MapGet,
            &[grp, ps[1]],
            f_union(vec![
                ZirType::Array(Box::new(ZirType::Int)),
                ZirType::Atom(Some(e)),
            ]),
            sp(),
        )?;
        b.set_region_results(rid, &[got])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: gnid,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        assert_refused(&m, &interner, AlgebraLawId::LookupThroughGroup, &cfg)?;
    }

    // Law 28 negative: And/Or over Array(Bool | #err) refused.
    for op in [PrimOp::And, PrimOp::Or] {
        let mut b = ModuleBuilder::new();
        let f_arr_u = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Union(vec![
            ZirType::Bool,
            ZirType::Atom(Some(e)),
        ]))));
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_u.clone())], true, sp())?;
        b.set_entry(fid);
        let (_, rev_fl) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, rev) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[0], rev_fl], f_arr_u, sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let step = emit_binop_lambda(&mut b, rid, op, ZirType::Bool)?;
        let (_, init) = b.emit_const(rid, ConstVal::Bool(op == PrimOp::And), f_bool(), sp())?;
        let (_, fold) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[rev, fl, step, init],
            f_bool(),
            sp(),
        )?;
        b.set_region_results(rid, &[fold])?;
        assert_refused(
            &b.finish(),
            &interner,
            AlgebraLawId::OrderReversalDualFold,
            &cfg,
        )?;
    }

    // Item 10: apply_law budget exhaustion sets stats.budget_exhausted == true.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let id_fn = emit_id_fn(&mut b, rid)?;
        let (n1, a) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_fn], f_map_int(), sp())?;
        let (n2, c) = b.emit_prim(rid, PrimOp::Reindex, &[ps[1], id_fn], f_map_int(), sp())?;
        let (_, tup) = b.emit_prim(rid, PrimOp::TupleMake, &[a, c], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[tup])?;
        let mut m = b.finish();
        m.remaps.push(reindex_info(n1, &interner, 1, 0, false));
        m.remaps.push(reindex_info(n2, &interner, 1, 0, false));
        let limited = LawConfig {
            max_passes: 1,
            max_rewrites: 1,
            ..LawConfig::release()
        };
        let res = apply_law(&m, &interner, AlgebraLawId::IdentityReindex, &limited)?;
        validate_module(&res.module)?;
        assert_eq!(res.stats.rewrites_applied, 1);
        assert!(res.stats.budget_exhausted);
    }
    Ok(())
}
