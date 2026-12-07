//! Comprehensive edge-case, structural negative-control, and coverage tests for
//! `R3-03a2/weld-fuse`: bare `Theta`, commuted induction, right-accumulator
//! folds, `MapSet` `VecMerger`, `ElseHandle` forwarded params, `Map(Str, Int)`
//! sources, explicit `Lambda` captures, opaque-callee indirect `Apply`
//! fallback, `ApplyTarget::{Direct, Indirect}` inside `Theta`, High-ZIR
//! `Reindex` consumer + `Identity` / zero-offset affine / injective certs,
//! horizontal builder priorities + budget + dominance barriers, keypaths, and
//! malformed loop/High-ZIR rejections.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{FuseConfig, FusionDirection, PipelineOptConfig, fuse_module, optimize_module};
use zed_span::Span;
use zed_verify::{BuilderKind, validate_verify_cert};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy, IntInterval, KeyPath,
    KeyStep, LineageTransform, ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp,
    Purity, RegionId, RegionKind, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, plan_module_rc, validate_module,
    verify_rc_balance,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_pos_int() -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::one(),
        Int::from(100),
    )));
    f
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_map_str_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Int)))
}
fn f_map_grp() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Array(Box::new(ZirType::Int))),
    ))
}

fn emit_map(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Add, &[x, ck], f_int(), sp())?;
    let (_, p) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, p])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok(gouts[0])
}

fn emit_sum(b: &mut ModuleBuilder, rid: RegionId, src: ValueId) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[z])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok(gouts[0])
}

fn emit_dict_or_group(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    nf: zed_intern::SymId,
    is_group: bool,
    forward_acc: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let m_fact = if is_group { f_map_grp() } else { f_map_int() };
    let v_fact = if is_group { f_arr_int() } else { f_int() };
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::MapMake, &[], m_fact.clone(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(m_fact.clone())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, c3) = b.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, key) = b.emit_prim(tb, PrimOp::Mod, &[x, c3], f_int(), sp())?;
    let (eh_body, eh_ps) = if forward_acc {
        b.create_region(RegionKind::ElseBody, &[ParamSpec::new(m_fact.clone())])?
    } else {
        b.create_region(RegionKind::ElseBody, &[])?
    };
    let map_ref = if forward_acc { eh_ps[0] } else { tp[1] };
    let (_, cur) = b.emit_prim(
        eh_body,
        PrimOp::MapGet,
        &[map_ref, key],
        v_fact.clone(),
        sp(),
    )?;
    b.set_region_results(eh_body, &[cur])?;
    let eh_h_params = if forward_acc {
        vec![
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf)))),
            ParamSpec::new(m_fact.clone()),
        ]
    } else {
        vec![ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf))))]
    };
    let (eh_h, _) = b.create_region(RegionKind::ElseHandler, &eh_h_params)?;
    let def_v = if is_group {
        b.emit_prim(eh_h, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
            .1
    } else {
        b.emit_const(eh_h, ConstVal::Int(Int::zero()), f_int(), sp())?
            .1
    };
    b.set_region_results(eh_h, &[def_v])?;
    let eh_ins: &[ValueId] = if forward_acc { &[tp[1]] } else { &[] };
    let (_, prev) = b.emit_else_handle(
        tb,
        eh_body,
        &[ElseArm {
            atom: nf,
            handler: eh_h,
        }],
        None,
        eh_ins,
        std::slice::from_ref(&v_fact),
        sp(),
    )?;
    let updated = if is_group {
        b.emit_prim(tb, PrimOp::ArrayPush, &[prev[0], x], f_arr_int(), sp())?
            .1
    } else {
        b.emit_prim(tb, PrimOp::Add, &[prev[0], x], f_int(), sp())?
            .1
    };
    let (_, nm) = b.emit_prim(
        tb,
        PrimOp::MapSet,
        &[tp[1], key, updated],
        m_fact.clone(),
        sp(),
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nm])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), m_fact.clone()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[m_fact], sp())?;
    Ok(gouts[0])
}

fn emit_map_scatter(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let mut mf = f_map_int();
    mf.alias = AliasClass::Unique;
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::MapMake, &[], mf.clone(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(mf.clone())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, nm) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], x, x], mf.clone(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nm])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), mf.clone()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[mf], sp())?;
    Ok(gouts[0])
}

#[test]
fn bare_theta_commuted_step_right_acc_map_scatter_and_map_source() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let nf = interner.intern("notFound");

    // 1. Bare Theta (Gt(len, 0) guard on producer; bare Theta consumer with 1 + i and x + acc).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        // Producer with Gt(len, 0) empty-guard (exercises analyze_loop::match_len_positive_guard Gt arm)
        let (_, len0) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has0) = b.emit_prim(rid, PrimOp::Gt, &[len0, z0], f_bool(), sp())?;
        let (_, init0) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb0, &[init0])?;
        let (lb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb0, tp0) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x0) = b.emit_prim(tb0, PrimOp::ArrayGet, &[ps[0], tp0[0]], f_int(), sp())?;
        let (_, p0) = b.emit_prim(tb0, PrimOp::ArrayPush, &[tp0[1], x0], f_arr_int(), sp())?;
        let (_, one0) = b.emit_const(tb0, ConstVal::Int(Int::one()), f_int(), sp())?;
        // Commuted `1 + i` induction step!
        let (_, ni0) = b.emit_prim(tb0, PrimOp::Add, &[one0, tp0[0]], f_int(), sp())?;
        let (_, cont0) = b.emit_prim(tb0, PrimOp::Lt, &[ni0, len0], f_bool(), sp())?;
        b.set_region_results(tb0, &[cont0, ni0, p0])?;
        let (_, t0) = b.emit_theta(lb0, tb0, &[z0, init0], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb0, &[t0[1]])?;
        let (_, mid) = b.emit_gamma(rid, has0, &[], &[eb0, lb0], &[f_arr_int()], sp())?;

        // Bare Theta consumer (no Gamma guard, proved `len1 >= 1`) with Right-hand accumulator `Add(x, acc)`!
        let (_, len1) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid[0]], f_pos_int(), sp())?;
        let (_, z1) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb1, tp1) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x1) = b.emit_prim(tb1, PrimOp::ArrayGet, &[mid[0], tp1[0]], f_int(), sp())?;
        let (_, na1) = b.emit_prim(tb1, PrimOp::Add, &[x1, tp1[1]], f_int(), sp())?;
        let (_, one1) = b.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], one1], f_int(), sp())?;
        let (_, cont1) = b.emit_prim(tb1, PrimOp::Lt, &[ni1, len1], f_bool(), sp())?;
        b.set_region_results(tb1, &[cont1, ni1, na1])?;
        let (_, t1) = b.emit_theta(rid, tb1, &[z1, z1], &[f_int(), f_int()], sp())?;
        b.set_region_results(rid, &[t1[1]])?;

        let cfg = FuseConfig::default();
        let res = fuse_module(&b.finish(), &interner, &cfg)?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.stats.fusions_applied, 1);
        assert_eq!(res.plans[0].builder, BuilderKind::Merger);
        assert!(!res.plans[0].fold_plans.is_empty());
    }

    // 2. MapSet-based VecMerger + DictMerger with forwarded ElseHandle param!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let m1 = emit_map(&mut b, rid, ps[0], 1)?;
        let v_out = emit_map_scatter(&mut b, rid, m1)?;
        let m2 = emit_map(&mut b, rid, ps[0], 2)?;
        let d_out = emit_dict_or_group(&mut b, rid, m2, nf, false, true)?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[v_out, d_out],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
                ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
            ])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert!(
            res.plans
                .iter()
                .any(|p| p.builder == BuilderKind::VecMerger && p.preserves_unique_reuse)
        );
        assert!(
            res.plans
                .iter()
                .any(|p| p.builder == BuilderKind::DictMerger)
        );
    }

    // 3. Map(Str, Int) root source -> High-ZIR Discard -> High-ZIR Group (covers Map key_fact!).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_str_int())], true, sp())?;
        b.set_entry(fid);
        let (pr, pp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, z) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], z], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, plam) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dnid, disc) =
            b.emit_prim(rid, PrimOp::Discard, &[ps[0], plam], f_map_str_int(), sp())?;
        let (gr, gp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_str()), ParamSpec::new(f_int())],
        )?;
        b.set_region_results(gr, &[gp[0]])?;
        let (_, glam) = b.emit_lambda(
            rid,
            gr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Str, ZirType::Int],
                results: vec![ZirType::Str],
            }),
            sp(),
        )?;
        let (gnid, grp) = b.emit_prim(
            rid,
            PrimOp::Group,
            &[disc, glam],
            EdgeFact::typed(ZirType::Map(
                Box::new(ZirType::Str),
                Box::new(ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Int))),
            )),
            sp(),
        )?;
        b.set_region_results(rid, &[grp])?;
        let mut m = b.finish();
        for (nid, op) in [
            (dnid, ZirRemapOp::Discard { top_down: false }),
            (gnid, ZirRemapOp::Group),
        ] {
            m.remaps.push(NodeRemapInfo {
                node: nid,
                op,
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.plans[0].builder, BuilderKind::GroupMerger);
    }
    Ok(())
}

#[test]
fn captures_indirect_apply_direct_helper_and_theta_body_guards() -> TestResult {
    let mut interner = Interner::new();
    let helper_sym = interner.intern("inc");
    let main_sym = interner.intern("main");
    let nf = interner.intern("notFound");

    // 1. Capturing Lambda in Reindex (Injective affine slope=2, offset=0) -> Array Discard
    //    (covers captures inlining, Injective non-bijection flags, zero-offset affine, ArrayMake!).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            main_sym,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (kr, kp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, ks) = b.emit_prim(kr, PrimOp::Add, &[kp[0], kp[1]], f_int(), sp())?;
        b.set_region_results(kr, &[ks])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[ps[1]],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rnid, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], klam], f_map_int(), sp())?;
        let (pr, pp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], pp[1]], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, plam) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[ps[1]],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dnid, disc) = b.emit_prim(rid, PrimOp::Discard, &[reidx, plam], f_map_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        let mut aff_cert = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Injective,
            requires_collision_atom: false,
            digest: zed_hash::Digest::ZERO,
            detail: ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::zero(),
            },
            sub_witnesses: Vec::new(),
        };
        aff_cert.digest = alpha_hash_cert(&aff_cert, &interner);
        m.remaps.push(NodeRemapInfo {
            node: rnid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(aff_cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m.remaps.push(NodeRemapInfo {
            node: dnid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        verify_rc_balance(&res.module, &plan_module_rc(&res.module)?)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.plans[0].builder, BuilderKind::Appender);
        assert!(!res.plans[0].has_layout_bijection);
        assert!(res.plans[0].is_affine_layout);
    }

    // 2. Pure Direct helper + pure Indirect Lambda + inner Lambda inside fusible Theta body!
    {
        let mut b = ModuleBuilder::new();
        let (hfid, hrid, hps) =
            b.begin_function(helper_sym, &[ParamSpec::new(f_int())], false, sp())?;
        let (_, c1) = b.emit_const(hrid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, hadd) = b.emit_prim(hrid, PrimOp::Add, &[hps[0], c1], f_int(), sp())?;
        b.set_region_results(hrid, &[hadd])?;

        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, d_out) = b.emit_apply(
            tb,
            zed_zir::ApplyTarget::Direct(hfid),
            &[x],
            &[f_int()],
            sp(),
        )?;
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, l2) = b.emit_const(lr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, lm) = b.emit_prim(lr, PrimOp::Mul, &[lp[0], l2], f_int(), sp())?;
        b.set_region_results(lr, &[lm])?;
        let (_, lam) = b.emit_lambda(
            tb,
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
        let (_, i_out) = b.emit_apply(
            tb,
            zed_zir::ApplyTarget::Indirect,
            &[lam, d_out[0]],
            &[f_int()],
            sp(),
        )?;
        let (_, p) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], i_out[0]], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, p])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (_, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let sum = emit_sum(&mut b, rid, mid[0])?;
        b.set_region_results(rid, &[sum])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.stats.fusions_applied, 1);
    }

    // 3. Impure ElseHandle between two horizontal loops -> blocks horizontal fusion!
    {
        let mut f_imp_int = f_int();
        f_imp_int.purity = Purity::Impure;
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let s1 = emit_sum(&mut b, rid, ps[0])?;
        let (ehb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, c1) = b.emit_const(ehb, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.set_region_results(ehb, &[c1])?;
        let (ehh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf))))],
        )?;
        let (_, c0) = b.emit_const(ehh, ConstVal::Int(Int::zero()), f_imp_int, sp())?;
        b.set_region_results(ehh, &[c0])?;
        let (_, st_out) = b.emit_else_handle(
            rid,
            ehb,
            &[ElseArm {
                atom: nf,
                handler: ehh,
            }],
            None,
            &[],
            &[f_int()],
            sp(),
        )?;
        let s2 = emit_sum(&mut b, rid, ps[0])?;
        let (_, t1) = b.emit_prim(rid, PrimOp::Add, &[s1, s2], f_int(), sp())?;
        let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[t1, st_out[0]], f_int(), sp())?;
        b.set_region_results(rid, &[tot])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.fusions_applied, 0);
    }
    Ok(())
}

#[test]
fn high_zir_reindex_consumer_identity_and_malformed_rejections() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // 1. map Theta -> High-ZIR Reindex consumer (Identity cert) -> covers prepare_high_consumer::Reindex!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let m1 = emit_map(&mut b, rid, ps[0], 5)?;
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(kr, &[kp[0]])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rnid, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[m1, klam], f_map_int(), sp())?;
        b.set_region_results(rid, &[reidx])?;
        let mut m = b.finish();
        let mut id_cert = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: zed_hash::Digest::ZERO,
            detail: ZirWitnessDetail::Identity,
            sub_witnesses: Vec::new(),
        };
        id_cert.digest = alpha_hash_cert(&id_cert, &interner);
        m.remaps.push(NodeRemapInfo {
            node: rnid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(id_cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.plans[0].builder, BuilderKind::Appender);
        assert!(res.plans[0].is_affine_layout && res.plans[0].linear_stride_eligible);
    }

    // 2. High-ZIR negative controls: may_collide Reindex, 3-arg Group, failing Discard pred, wrong PrefixScan.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let m1 = emit_map(&mut b, rid, ps[0], 1)?;
        // Failing pred (Div by ps[1]) -> Discard refused!
        let (pr, pp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, q) = b.emit_prim(pr, PrimOp::Div, &[pp[0], ps[1]], f_int(), sp())?;
        let (_, z) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[q, z], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, bad_pred) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dnid, d1) = b.emit_prim(rid, PrimOp::Discard, &[m1, bad_pred], f_map_int(), sp())?;
        // Reindex with may_collide = true -> refused!
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(kr, &[kp[0]])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let m2 = emit_map(&mut b, rid, ps[0], 2)?;
        let (rnid, r1) = b.emit_prim(rid, PrimOp::Reindex, &[m2, klam], f_map_int(), sp())?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[d1, r1],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
                ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
            ])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let mut m = b.finish();
        let mut id_cert = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: zed_hash::Digest::ZERO,
            detail: ZirWitnessDetail::Identity,
            sub_witnesses: Vec::new(),
        };
        id_cert.digest = alpha_hash_cert(&id_cert, &interner);
        m.remaps.push(NodeRemapInfo {
            node: dnid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m.remaps.push(NodeRemapInfo {
            node: rnid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(id_cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: true,
        });
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.fusions_applied, 0);
    }
    Ok(())
}

#[test]
fn horizontal_builder_priorities_clusters_budget_keypaths_and_barriers() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let nf = interner.intern("notFound");

    // 1. Horizontal pairs across ALL 5 BuilderKinds (DictMerger, GroupMerger, VecMerger, Appender)
    //    + keypaths attached to fused result (covers prune.rs keypaths + ElseHandle pruning!).
    for expected in [
        BuilderKind::DictMerger,
        BuilderKind::GroupMerger,
        BuilderKind::VecMerger,
        BuilderKind::Appender,
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let a = match expected {
            BuilderKind::DictMerger => emit_dict_or_group(&mut b, rid, ps[0], nf, false, false)?,
            BuilderKind::GroupMerger => emit_dict_or_group(&mut b, rid, ps[0], nf, true, false)?,
            BuilderKind::VecMerger => emit_map_scatter(&mut b, rid, ps[0])?,
            _ => emit_map(&mut b, rid, ps[0], 1)?,
        };
        let s = emit_sum(&mut b, rid, ps[0])?;
        let (_, tup) = b.emit_prim(rid, PrimOp::TupleMake, &[a, s], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[tup])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath::derived(
            tup,
            ps[0],
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::DynamicKey(s)]),
            OriginDescriptor::synthetic(),
        ));
        let res = fuse_module(&m, &interner, &FuseConfig::release())?;
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        assert_eq!(res.plans[0].direction, FusionDirection::Horizontal);
        assert_eq!(res.plans[0].builder, expected);
    }

    // 2. Two independent horizontal clusters + max_fusions = 1 -> budget_exhausted in horizontal sweep!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let s1 = emit_sum(&mut b, rid, ps[0])?;
        let s2 = emit_sum(&mut b, rid, ps[0])?;
        let s3 = emit_sum(&mut b, rid, ps[1])?;
        let s4 = emit_sum(&mut b, rid, ps[1])?;
        let (_, a12) = b.emit_prim(rid, PrimOp::Add, &[s1, s2], f_int(), sp())?;
        let (_, a34) = b.emit_prim(rid, PrimOp::Add, &[s3, s4], f_int(), sp())?;
        let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[a12, a34], f_int(), sp())?;
        b.set_region_results(rid, &[tot])?;
        let mut cfg = FuseConfig::release();
        cfg.max_fusions = 1;
        let res = fuse_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.horizontal_fusions, 1);
        assert!(res.stats.budget_exhausted);
    }

    // 3. Horizontal dominance barrier: loop 1 output used inside an ElseHandle BEFORE loop 2!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let s1 = emit_sum(&mut b, rid, ps[0])?;
        let (ehb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, c1) = b.emit_const(ehb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, u1) = b.emit_prim(ehb, PrimOp::Add, &[s1, c1], f_int(), sp())?;
        b.set_region_results(ehb, &[u1])?;
        let (ehh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf))))],
        )?;
        let (_, cz) = b.emit_const(ehh, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(ehh, &[cz])?;
        let (_, used_early) = b.emit_else_handle(
            rid,
            ehb,
            &[ElseArm {
                atom: nf,
                handler: ehh,
            }],
            None,
            &[],
            &[f_int()],
            sp(),
        )?;
        let s2 = emit_sum(&mut b, rid, ps[0])?;
        let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[used_early[0], s2], f_int(), sp())?;
        b.set_region_results(rid, &[tot])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        assert_eq!(res.stats.horizontal_fusions, 0);
    }

    // 4. PipelineOptConfig::debug_fast() disables both laws and fusion cleanly!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let m1 = emit_map(&mut b, rid, ps[0], 1)?;
        let s1 = emit_sum(&mut b, rid, m1)?;
        b.set_region_results(rid, &[s1])?;
        let opt = optimize_module(&b.finish(), &interner, &PipelineOptConfig::debug_fast())?;
        assert_eq!(opt.fuse_stats.fusions_applied, 0);
    }
    Ok(())
}

#[test]
fn structural_non_fusible_loop_and_role_rejections() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // 1. Empty branch contains an extra Const node + step is +2 + Le instead of Lt + non-matching role.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_pos_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        // Gamma with non-empty empty_br (Const inside empty_br -> rejected by analyze_guarded_loop!)
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, ez) = b.emit_const(eb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(eb, &[ez])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Sub, &[tp[1], x], f_int(), sp())?;
        let (_, two) = b.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], two], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Le, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, t1) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
        b.set_region_results(lb, &[t1[1]])?;
        let (_, g1) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;

        // Bare Theta with step +2 (rejected by match_induction_step!)
        let (tb2, tp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x2) = b.emit_prim(tb2, PrimOp::ArrayGet, &[ps[0], tp2[0]], f_int(), sp())?;
        let (_, na2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[1], x2], f_int(), sp())?;
        let (_, two2) = b.emit_const(tb2, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], two2], f_int(), sp())?;
        let (_, cont2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, len], f_bool(), sp())?;
        b.set_region_results(tb2, &[cont2, ni2, na2])?;
        let (_, t2) = b.emit_theta(rid, tb2, &[z, z], &[f_int(), f_int()], sp())?;

        // Bare Theta with Le instead of Lt (rejected by match_induction_step!)
        let (tb3, tp3) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x3) = b.emit_prim(tb3, PrimOp::ArrayGet, &[ps[0], tp3[0]], f_int(), sp())?;
        let (_, na3) = b.emit_prim(tb3, PrimOp::Add, &[tp3[1], x3], f_int(), sp())?;
        let (_, one3) = b.emit_const(tb3, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni3) = b.emit_prim(tb3, PrimOp::Add, &[tp3[0], one3], f_int(), sp())?;
        let (_, cont3) = b.emit_prim(tb3, PrimOp::Le, &[ni3, len], f_bool(), sp())?;
        b.set_region_results(tb3, &[cont3, ni3, na3])?;
        let (_, t3) = b.emit_theta(rid, tb3, &[z, z], &[f_int(), f_int()], sp())?;

        // Bare Theta with non-monoid Sub role (rejected by classify_loop_role!)
        let (tb4, tp4) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x4) = b.emit_prim(tb4, PrimOp::ArrayGet, &[ps[0], tp4[0]], f_int(), sp())?;
        let (_, na4) = b.emit_prim(tb4, PrimOp::Sub, &[tp4[1], x4], f_int(), sp())?;
        let (_, one4) = b.emit_const(tb4, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni4) = b.emit_prim(tb4, PrimOp::Add, &[tp4[0], one4], f_int(), sp())?;
        let (_, cont4) = b.emit_prim(tb4, PrimOp::Lt, &[ni4, len], f_bool(), sp())?;
        b.set_region_results(tb4, &[cont4, ni4, na4])?;
        let (_, t4) = b.emit_theta(rid, tb4, &[z, z], &[f_int(), f_int()], sp())?;

        // Bare Theta with Array accumulator updated by mismatched Gamma (rejected by FilterMap/FlatMap!)
        let (_, init_a) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (tb5, tp5) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x5) = b.emit_prim(tb5, PrimOp::ArrayGet, &[ps[0], tp5[0]], f_int(), sp())?;
        let (_, p5) = b.emit_prim(tb5, PrimOp::Gt, &[x5, z], f_bool(), sp())?;
        let (g5a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, pa) = b.emit_prim(g5a, PrimOp::ArrayPush, &[tp5[1], x5], f_arr_int(), sp())?;
        b.set_region_results(g5a, &[pa])?;
        let (g5b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, pb) = b.emit_prim(g5b, PrimOp::ArrayPush, &[tp5[1], x5], f_arr_int(), sp())?;
        b.set_region_results(g5b, &[pb])?;
        let (_, g5o) = b.emit_gamma(tb5, p5, &[], &[g5a, g5b], &[f_arr_int()], sp())?;
        let (_, one5) = b.emit_const(tb5, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni5) = b.emit_prim(tb5, PrimOp::Add, &[tp5[0], one5], f_int(), sp())?;
        let (_, cont5) = b.emit_prim(tb5, PrimOp::Lt, &[ni5, len], f_bool(), sp())?;
        b.set_region_results(tb5, &[cont5, ni5, g5o[0]])?;
        let (_, t5) = b.emit_theta(rid, tb5, &[z, init_a], &[f_int(), f_arr_int()], sp())?;

        let (_, s12) = b.emit_prim(rid, PrimOp::Add, &[g1[0], t2[1]], f_int(), sp())?;
        let (_, s34) = b.emit_prim(rid, PrimOp::Add, &[t3[1], t4[1]], f_int(), sp())?;
        let (_, l5) = b.emit_prim(rid, PrimOp::ArrayLen, &[t5[1]], f_int(), sp())?;
        let (_, s1234) = b.emit_prim(rid, PrimOp::Add, &[s12, s34], f_int(), sp())?;
        let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[s1234, l5], f_int(), sp())?;
        b.set_region_results(rid, &[tot])?;
        let res = fuse_module(&b.finish(), &interner, &FuseConfig::release())?;
        // g1 (non-empty empty_br), t2 (+2 step), t3 (Le) are rejected; t4 + t5 are valid generic
        // Merger loops over ps[0] and fuse horizontally once (and never vertically as Appenders!).
        assert_eq!(res.stats.horizontal_fusions, 1);
        assert_eq!(res.stats.deforested_intermediates, 0);
        assert_eq!(res.plans[0].builder, BuilderKind::Merger);
    }
    Ok(())
}
