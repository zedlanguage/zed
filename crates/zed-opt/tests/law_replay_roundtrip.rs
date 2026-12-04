//! Permanent cross-crate end-to-end integration suite verifying that EVERY law
//! (`AlgebraLawId` `1..=28`) and multi-step fixpoint pipeline emitted by
//! `zed_opt::{apply_law, optimize_laws}` round-trips through binary codec
//! (`encode_verify_cert`/`decode_verify_cert`) and passes independent TCB
//! verification (`zed_verify::replay_law_cert` == `Ok(Grade::Proved)`), plus
//! strict negative controls for all 4 TCB-surfaced soundness tightenings
//! (Laws 19, 20, 23, 28).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{LawConfig, PortCommutativity, apply_law, optimize_laws};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Grade, LawReplayContext, PortCommutePolicy, decode_verify_cert,
    encode_verify_cert, replay_law_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeRemapInfo, ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;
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
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn begin_entry(
    b: &mut ModuleBuilder,
    f: SymId,
    params: &[EdgeFact],
) -> Result<(RegionId, Vec<ValueId>), Box<dyn Error>> {
    let specs: Vec<ParamSpec> = params.iter().cloned().map(ParamSpec::new).collect();
    let (fid, rid, ps) = b.begin_function(f, &specs, true, sp())?;
    b.set_entry(fid);
    Ok((rid, ps))
}

fn c_int(b: &mut ModuleBuilder, rid: RegionId, n: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(
        b.emit_const(rid, ConstVal::Int(Int::from(n)), f_int(), sp())?
            .1,
    )
}

fn to_replay_ctx(cfg: &LawConfig) -> LawReplayContext {
    let mut ctx = LawReplayContext::strict();
    ctx.max_unfold_nodes = cfg.max_unfold_nodes;
    ctx.not_found_atom = cfg.not_found_atom;
    for (&port, &pol) in &cfg.port_commutativity {
        let p = match pol {
            PortCommutativity::None => PortCommutePolicy::None,
            PortCommutativity::All => PortCommutePolicy::All,
            PortCommutativity::Interchangeable => PortCommutePolicy::Interchangeable,
            PortCommutativity::DistinctKeys => PortCommutePolicy::DistinctKeys,
            PortCommutativity::Keypath => PortCommutePolicy::Keypath,
        };
        ctx = ctx.with_port_policy(port, p);
    }
    ctx
}

fn check_roundtrip_law(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    cfg: &LawConfig,
    covered: &mut BTreeSet<AlgebraLawId>,
) -> TestRes {
    validate_module(before)?;
    let res = apply_law(before, interner, law, cfg)?;
    validate_module(&res.module)?;
    assert!(!res.cert.steps.is_empty(), "expected {law:?} to fire");
    let decoded = decode_verify_cert(&encode_verify_cert(&res.cert))?;
    assert_eq!(decoded, res.cert);
    let grade = replay_law_cert(before, &res.module, &decoded, interner, &to_replay_ctx(cfg))?;
    assert_eq!(grade, Grade::Proved);
    covered.insert(law);
    Ok(())
}

fn assert_both_refuse(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    cfg: &LawConfig,
) -> TestRes {
    validate_module(before)?;
    let h0 = alpha_hash_module(before, interner)?;
    let single = apply_law(before, interner, law, cfg)?;
    assert!(
        single.cert.steps.is_empty(),
        "apply_law({law:?}) must refuse"
    );
    assert_eq!(alpha_hash_module(&single.module, interner)?, h0);
    let mut only_cfg = cfg.clone();
    only_cfg.enabled_mask = 1u32 << (law as u32 - 1);
    let opt = optimize_laws(before, interner, &only_cfg)?;
    assert!(
        opt.cert.steps.is_empty(),
        "optimize_laws({law:?}) must refuse"
    );
    assert_eq!(alpha_hash_module(&opt.module, interner)?, h0);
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

fn reindex_meta(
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
        cert: Some(affine_cert(interner, slope, offset)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    }
}

fn discard_meta(node: NodeId) -> NodeRemapInfo {
    NodeRemapInfo {
        node,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    }
}

fn fn_type(params: Vec<ZirType>, results: Vec<ZirType>) -> EdgeFact {
    EdgeFact::typed(ZirType::Function { params, results })
}

fn emit_id_fn(b: &mut ModuleBuilder, rid: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let ty = fn_type(vec![ZirType::Int], vec![ZirType::Int]);
    Ok(b.emit_lambda(rid, lr, 1, 1, &[], ty, sp())?.1)
}

fn emit_affine_fn(
    b: &mut ModuleBuilder,
    rid: RegionId,
    slope: i64,
    offset: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (s, o) = (c_int(b, lr, slope)?, c_int(b, lr, offset)?);
    let (_, m) = b.emit_prim(lr, PrimOp::Mul, &[lp[0], s], f_int(), sp())?;
    let (_, a) = b.emit_prim(lr, PrimOp::Add, &[m, o], f_int(), sp())?;
    b.set_region_results(lr, &[a])?;
    let ty = fn_type(vec![ZirType::Int], vec![ZirType::Int]);
    Ok(b.emit_lambda(rid, lr, 1, 1, &[], ty, sp())?.1)
}

fn emit_pred_gt(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arity: usize,
    arg_idx: usize,
    k: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &vec![ParamSpec::new(f_int()); arity])?;
    let ck = c_int(b, lr, k)?;
    let (_, cmp) = b.emit_prim(lr, PrimOp::Gt, &[lp[arg_idx], ck], f_bool(), sp())?;
    b.set_region_results(lr, &[cmp])?;
    let ty = fn_type(vec![ZirType::Int; arity], vec![ZirType::Bool]);
    let ar = u32::try_from(arity)?;
    Ok(b.emit_lambda(rid, lr, ar, 1, &[], ty, sp())?.1)
}

fn emit_binop_fn(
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
    let (_, r) = b.emit_prim(lr, op, &[lp[0], lp[1]], ef, sp())?;
    b.set_region_results(lr, &[r])?;
    let ft = fn_type(vec![ty.clone(), ty.clone()], vec![ty]);
    Ok(b.emit_lambda(rid, lr, 2, 1, &[], ft, sp())?.1)
}

fn emit_int_fold(
    b: &mut ModuleBuilder,
    rid: RegionId,
    coll: ValueId,
    flags: i64,
    op: PrimOp,
    init: i64,
    out_fact: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    let (fl, step, z) = (
        c_int(b, rid, flags)?,
        emit_binop_fn(b, rid, op, ZirType::Int)?,
        c_int(b, rid, init)?,
    );
    Ok(b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[coll, fl, step, z],
        out_fact,
        sp(),
    )?
    .1)
}

fn emit_gamma_theta_int_fold(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr: ValueId,
    op: PrimOp,
    init: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
    let (c0, z) = (c_int(b, rid, 0)?, c_int(b, rid, init)?);
    let (_, cond) = b.emit_prim(rid, PrimOp::Lt, &[c0, len_v], f_bool(), sp())?;
    let ps = [ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())];
    let (br_e, pe) = b.create_region(RegionKind::GammaBranch, &ps)?;
    b.set_region_results(br_e, &[pe[1]])?;
    let (br_l, pl) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, ll) = b.emit_prim(br_l, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
    let l0 = c_int(b, br_l, 0)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], f_int(), sp())?;
    let (_, ac) = b.emit_prim(tb, op, &[tp[1], el], f_int(), sp())?;
    let o1 = c_int(b, tb, 1)?;
    let (_, i1) = b.emit_prim(tb, PrimOp::Add, &[tp[0], o1], f_int(), sp())?;
    let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[i1, ll], f_bool(), sp())?;
    b.set_region_results(tb, &[tc, i1, ac])?;
    let (_, to) = b.emit_theta(br_l, tb, &[l0, pl[1]], &[f_int(), f_int()], sp())?;
    b.set_region_results(br_l, &[to[1]])?;
    Ok(
        b.emit_gamma(rid, cond, &[arr, z], &[br_e, br_l], &[f_int()], sp())?
            .1[0],
    )
}

fn roundtrip_group_a(
    interner: &mut Interner,
    cfg: &LawConfig,
    cov: &mut BTreeSet<AlgebraLawId>,
) -> TestRes {
    let f = interner.intern("f");
    // Law 1: IdentityReindex
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_map_int()])?;
        let id = emit_id_fn(&mut b, rid)?;
        let (rn, out) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id], f_map_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(reindex_meta(rn, interner, 1, 0, false));
        check_roundtrip_law(&m, interner, AlgebraLawId::IdentityReindex, cfg, cov)?;
    }
    // Law 2: ReindexFusion
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_map_int()])?;
        let (r1, r2) = (
            emit_affine_fn(&mut b, rid, 2, 1)?,
            emit_affine_fn(&mut b, rid, 3, 2)?,
        );
        let (n1, v1) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], r1], f_map_int(), sp())?;
        let (n2, v2) = b.emit_prim(rid, PrimOp::Reindex, &[v1, r2], f_map_int(), sp())?;
        b.set_region_results(rid, &[v2])?;
        let mut m = b.finish();
        m.remaps.push(reindex_meta(n1, interner, 2, 1, false));
        m.remaps.push(reindex_meta(n2, interner, 3, 2, false));
        check_roundtrip_law(&m, interner, AlgebraLawId::ReindexFusion, cfg, cov)?;
    }
    // Law 3: FamReindexFusion
    {
        let mut b = ModuleBuilder::new();
        let (rid, _) = begin_entry(&mut b, f, &[])?;
        let (k1, v1) = (c_int(&mut b, rid, 2)?, c_int(&mut b, rid, 9)?);
        let (_, mm) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1], f_map_int(), sp())?;
        let r1 = emit_affine_fn(&mut b, rid, 2, 1)?;
        let (rn, out) = b.emit_prim(rid, PrimOp::Reindex, &[mm, r1], f_map_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(reindex_meta(rn, interner, 2, 1, false));
        check_roundtrip_law(&m, interner, AlgebraLawId::FamReindexFusion, cfg, cov)?;
    }
    // Law 4: DiscardIdentityFusion
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_map_int()])?;
        let (p1, p2) = (
            emit_pred_gt(&mut b, rid, 2, 0, 1)?,
            emit_pred_gt(&mut b, rid, 2, 1, 5)?,
        );
        let (n1, d1) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], p1], f_map_int(), sp())?;
        let (n2, d2) = b.emit_prim(rid, PrimOp::Discard, &[d1, p2], f_map_int(), sp())?;
        b.set_region_results(rid, &[d2])?;
        let mut m = b.finish();
        m.remaps.extend([discard_meta(n1), discard_meta(n2)]);
        check_roundtrip_law(&m, interner, AlgebraLawId::DiscardIdentityFusion, cfg, cov)?;
    }
    // Law 5: DiscardReindexCommutation
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_map_int()])?;
        let r1 = emit_affine_fn(&mut b, rid, 2, 1)?;
        let (rn, rv) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], r1], f_map_int(), sp())?;
        let p = emit_pred_gt(&mut b, rid, 2, 0, 3)?;
        let (dn, dv) = b.emit_prim(rid, PrimOp::Discard, &[rv, p], f_map_int(), sp())?;
        b.set_region_results(rid, &[dv])?;
        let mut m = b.finish();
        m.remaps.push(reindex_meta(rn, interner, 2, 1, false));
        m.remaps.push(discard_meta(dn));
        check_roundtrip_law(
            &m,
            interner,
            AlgebraLawId::DiscardReindexCommutation,
            cfg,
            cov,
        )?;
    }
    // Law 6: DisjointUnionDistribution
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, cat) = b.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], f_arr_int(), sp())?;
        let p = emit_pred_gt(&mut b, rid, 1, 0, 0)?;
        let (dn, out) = b.emit_prim(rid, PrimOp::Discard, &[cat, p], f_arr_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(discard_meta(dn));
        check_roundtrip_law(
            &m,
            interner,
            AlgebraLawId::DisjointUnionDistribution,
            cfg,
            cov,
        )?;
    }
    Ok(())
}

fn roundtrip_group_b(
    interner: &mut Interner,
    cfg: &LawConfig,
    cov: &mut BTreeSet<AlgebraLawId>,
) -> TestRes {
    let f = interner.intern("f");
    // Law 7: EmptyFold
    {
        let mut b = ModuleBuilder::new();
        let (rid, _) = begin_entry(&mut b, f, &[])?;
        let (_, emp) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let out = emit_int_fold(&mut b, rid, emp, 16, PrimOp::Add, 0, f_arr_int())?;
        b.set_region_results(rid, &[out])?;
        check_roundtrip_law(&b.finish(), interner, AlgebraLawId::EmptyFold, cfg, cov)?;
    }
    // Law 8: SingletonFold
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_int()])?;
        let (_, sng) = b.emit_prim(rid, PrimOp::ArrayMake, &[ps[0]], f_arr_int(), sp())?;
        let out = emit_int_fold(&mut b, rid, sng, 16, PrimOp::Add, 0, f_arr_int())?;
        b.set_region_results(rid, &[out])?;
        check_roundtrip_law(&b.finish(), interner, AlgebraLawId::SingletonFold, cfg, cov)?;
    }
    // Law 9: FoldDisjointUnion (canonical Gamma+Theta array fold over ArrayConcat)
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_arr_int(), f_arr_int()])?;
        let (_, cat) = b.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], f_arr_int(), sp())?;
        let out = emit_gamma_theta_int_fold(&mut b, rid, cat, PrimOp::Add, 0)?;
        b.set_region_results(rid, &[out])?;
        check_roundtrip_law(
            &b.finish(),
            interner,
            AlgebraLawId::FoldDisjointUnion,
            cfg,
            cov,
        )?;
    }
    // Law 10: MapReduceFusion
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_arr_int()])?;
        let (id, vf) = (emit_id_fn(&mut b, rid)?, emit_affine_fn(&mut b, rid, 2, 0)?);
        let (rn, rv) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id, vf], f_arr_int(), sp())?;
        let out = emit_int_fold(&mut b, rid, rv, 16, PrimOp::Add, 0, f_arr_int())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(reindex_meta(rn, interner, 1, 0, true));
        check_roundtrip_law(&m, interner, AlgebraLawId::MapReduceFusion, cfg, cov)?;
    }
    // Law 11: DeadPruning
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_int()])?;
        let c1 = c_int(&mut b, rid, 1)?;
        let _dead = b.emit_prim(rid, PrimOp::Add, &[ps[0], c1], f_int(), sp())?;
        b.set_region_results(rid, &[ps[0]])?;
        check_roundtrip_law(&b.finish(), interner, AlgebraLawId::DeadPruning, cfg, cov)?;
    }
    Ok(())
}

fn make_theta_body(b: &mut ModuleBuilder, op: PrimOp) -> Result<RegionId, Box<dyn Error>> {
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (one, lim) = (c_int(b, tb, 1)?, c_int(b, tb, 5)?);
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, op, &[tp[1], ni], f_int(), sp())?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[ni, lim], f_bool(), sp())?;
    b.set_region_results(tb, &[cond, ni, na])?;
    Ok(tb)
}

fn roundtrip_group_c(
    interner: &mut Interner,
    cfg: &LawConfig,
    cov: &mut BTreeSet<AlgebraLawId>,
) -> TestRes {
    let f = interner.intern("f");
    let err = interner.intern("boom");
    let f_err = EdgeFact::typed(ZirType::Atom(Some(err)));
    // Law 12: FixUnfolding
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_int()])?;
        let c0 = c_int(&mut b, rid, 0)?;
        let tb = make_theta_body(&mut b, PrimOp::Add)?;
        let (_, to) = b.emit_theta(rid, tb, &[c0, ps[0]], &[f_int(), f_int()], sp())?;
        b.set_region_results(rid, &[to[1]])?;
        check_roundtrip_law(&b.finish(), interner, AlgebraLawId::FixUnfolding, cfg, cov)?;
    }
    // Law 13: FixFusion
    {
        let mut b = ModuleBuilder::new();
        let (rid, _) = begin_entry(&mut b, f, &[])?;
        let c0 = c_int(&mut b, rid, 0)?;
        let (tb1, tb2) = (
            make_theta_body(&mut b, PrimOp::Add)?,
            make_theta_body(&mut b, PrimOp::Mul)?,
        );
        let (_, o1) = b.emit_theta(rid, tb1, &[c0, c0], &[f_int(), f_int()], sp())?;
        let (_, o2) = b.emit_theta(rid, tb2, &[c0, c0], &[f_int(), f_int()], sp())?;
        let (_, s) = b.emit_prim(rid, PrimOp::Add, &[o1[1], o2[1]], f_int(), sp())?;
        b.set_region_results(rid, &[s])?;
        check_roundtrip_law(&b.finish(), interner, AlgebraLawId::FixFusion, cfg, cov)?;
    }
    // Law 14: GenUnfoldingPeel
    {
        let mut b = ModuleBuilder::new();
        let (rid, _) = begin_entry(&mut b, f, &[])?;
        let (lo, hi) = (c_int(&mut b, rid, 1)?, c_int(&mut b, rid, 4)?);
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[lo, hi],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let out = emit_int_fold(&mut b, rid, rng, 16, PrimOp::Add, 0, f_arr_int())?;
        b.set_region_results(rid, &[out])?;
        check_roundtrip_law(
            &b.finish(),
            interner,
            AlgebraLawId::GenUnfoldingPeel,
            cfg,
            cov,
        )?;
    }
    // Law 15: GenKeyOnlySplit
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (kf, vf) = (
            emit_affine_fn(&mut b, rid, 1, 1)?,
            emit_affine_fn(&mut b, rid, 2, 0)?,
        );
        let (rn, rv) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], kf, vf], f_arr_int(), sp())?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[rv], f_int(), sp())?;
        b.set_region_results(rid, &[len])?;
        let mut m = b.finish();
        m.remaps.push(reindex_meta(rn, interner, 1, 1, true));
        check_roundtrip_law(&m, interner, AlgebraLawId::GenKeyOnlySplit, cfg, cov)?;
    }
    // Law 16: FailureBubbling
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, a) = b.emit_const(rid, ConstVal::Atom(err), f_err.clone(), sp())?;
        let c = c_int(&mut b, rid, 5)?;
        let (_, s) = b.emit_prim(rid, PrimOp::Add, &[a, c], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[s])?;
        check_roundtrip_law(
            &b.finish(),
            interner,
            AlgebraLawId::FailureBubbling,
            cfg,
            cov,
        )?;
    }
    // Law 17: ElseRecovery
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_int()])?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
        let (_, a) = b.emit_const(eb, ConstVal::Atom(err), f_err.clone(), sp())?;
        b.set_region_results(eb, &[a])?;
        let (eh, hp) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(f_err), ParamSpec::new(f_int())],
        )?;
        let c1 = c_int(&mut b, eh, 1)?;
        let (_, s) = b.emit_prim(eh, PrimOp::Add, &[hp[1], c1], f_int(), sp())?;
        b.set_region_results(eh, &[s])?;
        let arm = [ElseArm {
            atom: err,
            handler: eh,
        }];
        let (_, out) = b.emit_else_handle(rid, eb, &arm, None, &[ps[0]], &[f_int()], sp())?;
        b.set_region_results(rid, &[out[0]])?;
        check_roundtrip_law(&b.finish(), interner, AlgebraLawId::ElseRecovery, cfg, cov)?;
    }
    // Law 18: ConditionalCommuting
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_bool()])?;
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let c1 = c_int(&mut b, bf, 1)?;
        b.set_region_results(bf, &[c1])?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let c2 = c_int(&mut b, bt, 2)?;
        b.set_region_results(bt, &[c2])?;
        let (_, g) = b.emit_gamma(rid, ps[0], &[], &[bf, bt], &[f_int()], sp())?;
        let c5 = c_int(&mut b, rid, 5)?;
        let (_, out) = b.emit_prim(rid, PrimOp::Add, &[g[0], c5], f_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        check_roundtrip_law(
            &b.finish(),
            interner,
            AlgebraLawId::ConditionalCommuting,
            cfg,
            cov,
        )?;
    }
    Ok(())
}

fn roundtrip_group_d(
    interner: &mut Interner,
    cfg: &LawConfig,
    cov: &mut BTreeSet<AlgebraLawId>,
) -> TestRes {
    let (f, port) = (interner.intern("f"), interner.intern("io"));
    // Law 19: EmptySingletonFam
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_arr_int()])?;
        let (_, emp) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, out) = b.emit_prim(rid, PrimOp::ArrayConcat, &[emp, ps[0]], f_arr_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        check_roundtrip_law(
            &b.finish(),
            interner,
            AlgebraLawId::EmptySingletonFam,
            cfg,
            cov,
        )?;
    }
    // Law 20: DiscardFamFusion
    {
        let mut b = ModuleBuilder::new();
        let (rid, _) = begin_entry(&mut b, f, &[])?;
        let (k1, v1) = (c_int(&mut b, rid, 1)?, c_int(&mut b, rid, 100)?);
        let (k2, v2) = (c_int(&mut b, rid, 2)?, c_int(&mut b, rid, 5)?);
        let (_, mm) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1, k2, v2], f_map_int(), sp())?;
        let p = emit_pred_gt(&mut b, rid, 1, 0, 50)?;
        let (dn, out) = b.emit_prim(rid, PrimOp::Discard, &[mm, p], f_map_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(discard_meta(dn));
        check_roundtrip_law(&m, interner, AlgebraLawId::DiscardFamFusion, cfg, cov)?;
    }
    // Law 21: JoinEquivalence
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_map_int()])?;
        let (_, emp) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let fl = c_int(&mut b, rid, 16)?;
        let (_, out) = b.emit_prim(rid, PrimOp::Join3, &[emp, ps[0], fl], f_map_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        check_roundtrip_law(
            &b.finish(),
            interner,
            AlgebraLawId::JoinEquivalence,
            cfg,
            cov,
        )?;
    }
    // Law 22: PredicatePushdown
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_map_int(), f_map_int()])?;
        let fl = c_int(&mut b, rid, 4)?;
        let (_, j) = b.emit_prim(rid, PrimOp::Join3, &[ps[0], ps[1], fl], f_map_int(), sp())?;
        let p = emit_pred_gt(&mut b, rid, 2, 0, 10)?;
        let (dn, out) = b.emit_prim(rid, PrimOp::Discard, &[j, p], f_map_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(discard_meta(dn));
        check_roundtrip_law(&m, interner, AlgebraLawId::PredicatePushdown, cfg, cov)?;
    }
    // Law 23: PortCommutationBarrier
    {
        let st_f = EdgeFact::typed(ZirType::State(port));
        let st_i = EdgeFact {
            purity: Purity::Impure,
            ..st_f.clone()
        };
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[st_f])?;
        let (v1, v2) = (c_int(&mut b, rid, 9)?, c_int(&mut b, rid, 2)?);
        let (_, o1) = b.emit_port_call(
            rid,
            port,
            PortOp::Push,
            &[ps[0], v1],
            std::slice::from_ref(&st_i),
            sp(),
        )?;
        let (_, o2) = b.emit_port_call(rid, port, PortOp::Push, &[o1[0], v2], &[st_i], sp())?;
        b.set_region_results(rid, &[o2[0]])?;
        let mut p_cfg = cfg.clone();
        p_cfg
            .port_commutativity
            .insert(port, PortCommutativity::DistinctKeys);
        check_roundtrip_law(
            &b.finish(),
            interner,
            AlgebraLawId::PortCommutationBarrier,
            &p_cfg,
            cov,
        )?;
    }
    // Law 24: LookupThroughFam
    {
        let mut b = ModuleBuilder::new();
        let (rid, _) = begin_entry(&mut b, f, &[])?;
        let (lo, hi, k) = (
            c_int(&mut b, rid, 0)?,
            c_int(&mut b, rid, 10)?,
            c_int(&mut b, rid, 4)?,
        );
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[lo, hi],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (_, out) = b.emit_prim(rid, PrimOp::RangeGet, &[rng, k], f_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        check_roundtrip_law(
            &b.finish(),
            interner,
            AlgebraLawId::LookupThroughFam,
            cfg,
            cov,
        )?;
    }
    // Law 25: LookupThroughGroup
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_map_int(), f_int()])?;
        let gf = emit_id_fn(&mut b, rid)?;
        let f_grp = EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Array(Box::new(ZirType::Int))),
        ));
        let (gn, grp) = b.emit_prim(rid, PrimOp::Group, &[ps[0], gf], f_grp, sp())?;
        let (_, out) = b.emit_prim(rid, PrimOp::MapGet, &[grp, ps[1]], f_arr_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: gn,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let nf = interner.intern("notFound");
        let mut cfg_nf = cfg.clone();
        cfg_nf.not_found_atom = Some(nf);
        check_roundtrip_law(&m, interner, AlgebraLawId::LookupThroughGroup, &cfg_nf, cov)?;
    }
    // Laws 26 & 27: OrderPreservingReindex & RankPassBijection
    for (law, sort_flag) in [
        (AlgebraLawId::OrderPreservingReindex, 0i64),
        (AlgebraLawId::RankPassBijection, 2),
    ] {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_arr_int()])?;
        let fl = c_int(&mut b, rid, sort_flag)?;
        let (_, s1) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[0], fl], f_arr_int(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::SeqSort, &[s1, fl], f_arr_int(), sp())?;
        b.set_region_results(rid, &[s2])?;
        check_roundtrip_law(&b.finish(), interner, law, cfg, cov)?;
    }
    // Law 28: OrderReversalDualFold
    {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, &[f_arr_int()])?;
        let rfl = c_int(&mut b, rid, 2)?;
        let (_, rev) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[0], rfl], f_arr_int(), sp())?;
        let out = emit_int_fold(&mut b, rid, rev, 16 | (1 << 5), PrimOp::Add, 0, f_int())?;
        b.set_region_results(rid, &[out])?;
        check_roundtrip_law(
            &b.finish(),
            interner,
            AlgebraLawId::OrderReversalDualFold,
            cfg,
            cov,
        )?;
    }
    Ok(())
}

#[test]
fn roundtrip_all_28_laws_and_multi_step_pipeline_via_tcb_replay() -> TestRes {
    let mut interner = Interner::new();
    let cfg = LawConfig::release();
    let mut covered = BTreeSet::new();
    roundtrip_group_a(&mut interner, &cfg, &mut covered)?;
    roundtrip_group_b(&mut interner, &cfg, &mut covered)?;
    roundtrip_group_c(&mut interner, &cfg, &mut covered)?;
    roundtrip_group_d(&mut interner, &cfg, &mut covered)?;
    assert_eq!(covered.len(), 28, "must verify all 28 laws end-to-end");

    // Multi-step fixpoint pipeline: IdentityReindex + FamReindexFusion + DiscardFamFusion + DeadPruning
    let f = interner.intern("pipeline");
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (k1, v1) = (c_int(&mut b, rid, 1)?, c_int(&mut b, rid, 100)?);
    let (k2, v2) = (c_int(&mut b, rid, 2)?, c_int(&mut b, rid, 5)?);
    let (_, mm) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1, k2, v2], f_map_int(), sp())?;
    let id = emit_id_fn(&mut b, rid)?;
    let (rn1, rv1) = b.emit_prim(rid, PrimOp::Reindex, &[mm, id], f_map_int(), sp())?;
    let r2 = emit_affine_fn(&mut b, rid, 2, 1)?;
    let (rn2, rv2) = b.emit_prim(rid, PrimOp::Reindex, &[rv1, r2], f_map_int(), sp())?;
    let p = emit_pred_gt(&mut b, rid, 1, 0, 50)?;
    let (dn, dv) = b.emit_prim(rid, PrimOp::Discard, &[rv2, p], f_map_int(), sp())?;
    let _dead = b.emit_prim(rid, PrimOp::Add, &[k1, k2], f_int(), sp())?;
    b.set_region_results(rid, &[dv])?;
    let mut before = b.finish();
    before
        .remaps
        .push(reindex_meta(rn1, &interner, 1, 0, false));
    before
        .remaps
        .push(reindex_meta(rn2, &interner, 2, 1, false));
    before.remaps.push(discard_meta(dn));

    let res = optimize_laws(&before, &interner, &cfg)?;
    assert!(res.cert.steps.len() >= 3);
    let decoded = decode_verify_cert(&encode_verify_cert(&res.cert))?;
    assert_eq!(decoded, res.cert);
    let grade = replay_law_cert(
        &before,
        &res.module,
        &decoded,
        &interner,
        &to_replay_ctx(&cfg),
    )?;
    assert_eq!(grade, Grade::Proved);
    Ok(())
}

fn build_cross_port_module(
    interner: &mut Interner,
    p1: SymId,
    p2: SymId,
) -> Result<ZirModule, Box<dyn Error>> {
    let f = interner.intern("cross_port");
    let st1 = EdgeFact::typed(ZirType::State(p1));
    let st2 = EdgeFact::typed(ZirType::State(p2));
    let st1_i = EdgeFact {
        purity: Purity::Impure,
        ..st1.clone()
    };
    let st2_i = EdgeFact {
        purity: Purity::Impure,
        ..st2.clone()
    };
    let mut b = ModuleBuilder::new();
    let (rid, ps) = begin_entry(&mut b, f, &[st1, st2])?;
    let (v1, v2) = (c_int(&mut b, rid, 9)?, c_int(&mut b, rid, 1)?);
    let (_, o1) = b.emit_port_call(rid, p1, PortOp::Push, &[ps[0], v1], &[st1_i], sp())?;
    let (_, o2) = b.emit_port_call(rid, p2, PortOp::Push, &[ps[1], v2], &[st2_i], sp())?;
    b.set_region_results(rid, &[o1[0], o2[0]])?;
    Ok(b.finish())
}

#[test]
fn tcb_tightened_negative_controls_for_laws_19_20_23_28() -> TestRes {
    use PortCommutativity as PC;
    let mut interner = Interner::new();
    let f = interner.intern("neg");
    let err = interner.intern("err");
    let cfg = LawConfig::release();

    // 1. Law 23 cross-port policy monotonicity: p_hi > p_lo is genuinely out of order;
    //    (All, All) and (All, Interchangeable) commute & replay, while weaker pairs refuse.
    let (p_lo, p_hi) = (interner.intern("port_a"), interner.intern("port_z"));
    let cross_mod = build_cross_port_module(&mut interner, p_hi, p_lo)?;
    let mut cov = BTreeSet::new();
    for (pa, pb) in [(PC::All, PC::All), (PC::All, PC::Interchangeable)] {
        let mut pcfg = cfg.clone();
        pcfg.port_commutativity.insert(p_hi, pa);
        pcfg.port_commutativity.insert(p_lo, pb);
        check_roundtrip_law(
            &cross_mod,
            &interner,
            AlgebraLawId::PortCommutationBarrier,
            &pcfg,
            &mut cov,
        )?;
    }
    for (pa, pb) in [
        (PC::Interchangeable, PC::DistinctKeys),
        (PC::Interchangeable, PC::Keypath),
        (PC::All, PC::DistinctKeys),
        (PC::All, PC::Keypath),
        (PC::DistinctKeys, PC::Interchangeable),
    ] {
        let mut pcfg = cfg.clone();
        pcfg.port_commutativity.insert(p_hi, pa);
        pcfg.port_commutativity.insert(p_lo, pb);
        assert_both_refuse(
            &cross_mod,
            &interner,
            AlgebraLawId::PortCommutationBarrier,
            &pcfg,
        )?;
    }

    // 2. Law 19: reject cross-kind empty collection AND mismatched surviving operand type.
    for (concat_op, empty_op, empty_fact, rhs_fact) in [
        (
            PrimOp::ArrayConcat,
            PrimOp::MapMake,
            f_map_int(),
            f_arr_int(),
        ),
        (
            PrimOp::ArrayConcat,
            PrimOp::SeqMake,
            f_arr_int(),
            f_arr_int(),
        ),
        (
            PrimOp::SeqConcat,
            PrimOp::ArrayMake,
            f_arr_int(),
            f_arr_int(),
        ),
        (
            PrimOp::SetUnion,
            PrimOp::ArrayMake,
            f_arr_int(),
            f_set_int(),
        ),
        (PrimOp::ArrayConcat, PrimOp::ArrayMake, f_arr_int(), f_int()),
        (PrimOp::SetUnion, PrimOp::SetMake, f_set_int(), f_int()),
    ] {
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, std::slice::from_ref(&rhs_fact))?;
        let (_, emp) = b.emit_prim(rid, empty_op, &[], empty_fact, sp())?;
        let (_, out) = b.emit_prim(rid, concat_op, &[emp, ps[0]], rhs_fact, sp())?;
        b.set_region_results(rid, &[out])?;
        assert_both_refuse(
            &b.finish(),
            &interner,
            AlgebraLawId::EmptySingletonFam,
            &cfg,
        )?;
    }

    // 3. Law 20: reject duplicate-key AND dynamic-key MapMake under value-dependent Cmp pred.
    for dynamic_key in [false, true] {
        let mut b = ModuleBuilder::new();
        let params: &[EdgeFact] = if dynamic_key { &[f_int()] } else { &[] };
        let (rid, ps) = begin_entry(&mut b, f, params)?;
        let (k1, k2) = if dynamic_key {
            (ps[0], c_int(&mut b, rid, 2)?)
        } else {
            let k = c_int(&mut b, rid, 1)?;
            (k, k)
        };
        let (v1, v2) = (c_int(&mut b, rid, 100)?, c_int(&mut b, rid, 10)?);
        let (_, mm) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1, k2, v2], f_map_int(), sp())?;
        let p = emit_pred_gt(&mut b, rid, 1, 0, 50)?;
        let (dn, out) = b.emit_prim(rid, PrimOp::Discard, &[mm, p], f_map_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(discard_meta(dn));
        assert_both_refuse(&m, &interner, AlgebraLawId::DiscardFamFusion, &cfg)?;
    }

    // 4. Law 28: reject OrderReversalDualFold on Add/Mul/BitOr with atom-admitting elements.
    for (op, init_val) in [(PrimOp::Add, 0i64), (PrimOp::Mul, 1), (PrimOp::BitOr, 0)] {
        let f_arr_u = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(err)),
        ]))));
        let mut b = ModuleBuilder::new();
        let (rid, ps) = begin_entry(&mut b, f, std::slice::from_ref(&f_arr_u))?;
        let rfl = c_int(&mut b, rid, 2)?;
        let (_, rev) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[0], rfl], f_arr_u, sp())?;
        let out = emit_int_fold(&mut b, rid, rev, 16, op, init_val, f_int())?;
        b.set_region_results(rid, &[out])?;
        assert_both_refuse(
            &b.finish(),
            &interner,
            AlgebraLawId::OrderReversalDualFold,
            &cfg,
        )?;
    }
    Ok(())
}
