//! Auxiliary law-branch subcases: multi-port commutation, scan fast_op monoid
//! variants, default-arm `ElseHandle`, multi-way `Gamma`, and Group D subcases.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{LawConfig, PortCommutativity, apply_law};
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, validate_module,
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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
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

fn emit_id_lam(b: &mut ModuleBuilder, r: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    Ok(b.emit_lambda(
        r,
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

fn emit_const_bool_lam(
    b: &mut ModuleBuilder,
    r: RegionId,
    v: bool,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Bool(v), f_bool(), sp())?;
    b.set_region_results(body, &[c])?;
    Ok(b.emit_lambda(
        r,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?
    .1)
}

fn emit_cmp_lam(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, res) = b.emit_prim(body, op, &[ps[0], c], f_bool(), sp())?;
    b.set_region_results(body, &[res])?;
    Ok(b.emit_lambda(
        r,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?
    .1)
}

fn emit_bin_lam(
    b: &mut ModuleBuilder,
    r: RegionId,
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
        r,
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

#[test]
fn remaining_law_subcases_scans_joins_lookups_ports_and_sorts() -> TestResult {
    let mut interner = Interner::new();

    // 1. Different-port #all and #interchangeable commutation + TupleMake #distinctKeys (k1 < k2 already ordered)
    let p_a = interner.intern("port_a");
    let p_b = interner.intern("port_b"); // p_b > p_a
    let st_a = EdgeFact::typed(ZirType::State(p_a));
    let st_b = EdgeFact::typed(ZirType::State(p_b));
    let st_a_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_a.clone()
    };
    let st_b_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_b.clone()
    };
    let mut bp = ModuleBuilder::new();
    let (fp, rp, pp) = bp.begin_function(
        interner.intern("diff_ports"),
        &[
            ParamSpec::new(st_b),
            ParamSpec::new(st_a),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    bp.set_entry(fp);
    let (_, ob) = bp.emit_port_call(rp, p_b, PortOp::Push, &[pp[0], pp[2]], &[st_b_imp], sp())?;
    let (_, oa) = bp.emit_port_call(rp, p_a, PortOp::Push, &[pp[1], pp[2]], &[st_a_imp], sp())?;
    bp.set_region_results(rp, &[ob[0], oa[0]])?;
    let m_dp = bp.finish();
    let mut cfg_all = LawConfig::release();
    cfg_all
        .port_commutativity
        .insert(p_a, PortCommutativity::All);
    cfg_all
        .port_commutativity
        .insert(p_b, PortCommutativity::All);
    let res_dp = apply_law(
        &m_dp,
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_all,
    )?;
    validate_module(&res_dp.module)?;
    assert!(!res_dp.cert.steps.is_empty());

    let mut cfg_int = LawConfig::release();
    cfg_int
        .port_commutativity
        .insert(p_a, PortCommutativity::Interchangeable);
    cfg_int
        .port_commutativity
        .insert(p_b, PortCommutativity::All);
    let res_int = apply_law(
        &m_dp,
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_int,
    )?;
    assert!(!res_int.cert.steps.is_empty());

    // Tuple-keyed #distinctKeys with k1=10 < k2=20 (already ordered -> hits prove_distinct_ints k1 < k2!)
    let mut bt = ModuleBuilder::new();
    let st_k = EdgeFact::typed(ZirType::State(p_a));
    let st_k_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_k.clone()
    };
    let (ft, rt, pt) = bt.begin_function(
        interner.intern("tup_dk"),
        &[ParamSpec::new(st_k)],
        true,
        sp(),
    )?;
    bt.set_entry(ft);
    let (_, c10) = bt.emit_const(rt, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c20) = bt.emit_const(rt, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (_, t1) = bt.emit_prim(
        rt,
        PrimOp::TupleMake,
        &[c10, c10],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, t2) = bt.emit_prim(
        rt,
        PrimOp::TupleMake,
        &[c20, c20],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, o1) = bt.emit_port_call(
        rt,
        p_a,
        PortOp::Push,
        &[pt[0], t1],
        std::slice::from_ref(&st_k_imp),
        sp(),
    )?;
    let (_, o2) = bt.emit_port_call(rt, p_a, PortOp::Push, &[o1[0], t2], &[st_k_imp], sp())?;
    bt.set_region_results(rt, &[o2[0]])?;
    let mut cfg_dk = LawConfig::release();
    cfg_dk
        .port_commutativity
        .insert(p_a, PortCommutativity::DistinctKeys);
    let res_dk = apply_law(
        &bt.finish(),
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_dk,
    )?;
    assert!(res_dk.cert.steps.is_empty());

    // 2. Law 7/8/9 extra subcases: inclusive empty range, SeqMake([]), collection SingletonFold (excl, incl, no-init),
    //    and fast_op variants (Mul=2, BitAnd=5, BitOr=6, BitXor=7, BoolAnd=8, BoolOr=9, F64Mul=12 refused)
    let mut bs = ModuleBuilder::new();
    let (fs, rs, ps_s) = bs.begin_function(
        interner.intern("scan_subcases"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_arr_int()),
        ],
        true,
        sp(),
    )?;
    bs.set_entry(fs);
    let (_, seq0) = bs.emit_prim(rs, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, hi5) = bs.emit_const(rs, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, lo2) = bs.emit_const(rs, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, empty_inc) = bs.emit_prim(
        rs,
        PrimOp::RangeMake { inclusive: true },
        &[hi5, lo2],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, fl0) = bs.emit_const(rs, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, fl_excl) = bs.emit_const(rs, ConstVal::Int(Int::from(1 | 16)), f_int(), sp())?;
    let (_, fl_incl) = bs.emit_const(rs, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step_add = emit_bin_lam(&mut bs, rs, PrimOp::Add, ZirType::Int)?;
    let (_, z0) = bs.emit_const(rs, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, e1) = bs.emit_prim(
        rs,
        PrimOp::PrefixScan,
        &[seq0, fl0, step_add],
        f_arr_int(),
        sp(),
    )?;
    let (_, e2) = bs.emit_prim(
        rs,
        PrimOp::PrefixScan,
        &[empty_inc, fl_incl, step_add, z0],
        f_arr_int(),
        sp(),
    )?;
    let (_, s1) = bs.emit_prim(rs, PrimOp::ArrayMake, &[ps_s[0]], f_arr_int(), sp())?;
    let (_, sc_excl) = bs.emit_prim(
        rs,
        PrimOp::PrefixScan,
        &[s1, fl_excl, step_add, z0],
        f_arr_int(),
        sp(),
    )?;
    let (_, sc_incl) = bs.emit_prim(
        rs,
        PrimOp::PrefixScan,
        &[s1, fl_incl, step_add, z0],
        f_arr_int(),
        sp(),
    )?;
    let (_, sc_noinit) = bs.emit_prim(
        rs,
        PrimOp::PrefixScan,
        &[s1, fl0, step_add],
        f_arr_int(),
        sp(),
    )?;
    let (_, sc_scalar_noinit) =
        bs.emit_prim(rs, PrimOp::PrefixScan, &[s1, fl0, step_add], f_int(), sp())?;
    let (_, tup_s) = bs.emit_prim(
        rs,
        PrimOp::TupleMake,
        &[e1, e2, sc_excl, sc_incl, sc_noinit, sc_scalar_noinit],
        EdgeFact::default(),
        sp(),
    )?;
    bs.set_region_results(rs, &[tup_s])?;
    let m_s = bs.finish();
    let r_e = apply_law(
        &m_s,
        &interner,
        AlgebraLawId::EmptyFold,
        &LawConfig::release(),
    )?;
    assert_eq!(r_e.stats.rewrites_applied, 2);
    let r_sg = apply_law(
        &r_e.module,
        &interner,
        AlgebraLawId::SingletonFold,
        &LawConfig::release(),
    )?;
    // Scalar `sc_scalar_noinit` is refused; the 3 collection scans rewrite cleanly.
    assert_eq!(r_sg.stats.rewrites_applied, 3);

    // Test monoid variants in canonical Gamma+Theta FoldDisjointUnion (F64 Mul refused)
    for (ty, init_val, prim, expect_fire) in [
        (ZirType::Int, ConstVal::Int(Int::one()), PrimOp::Mul, true),
        (
            ZirType::Int,
            ConstVal::Int(Int::from(-1)),
            PrimOp::BitAnd,
            true,
        ),
        (
            ZirType::Int,
            ConstVal::Int(Int::zero()),
            PrimOp::BitOr,
            true,
        ),
        (
            ZirType::Int,
            ConstVal::Int(Int::zero()),
            PrimOp::BitXor,
            true,
        ),
        (ZirType::Bool, ConstVal::Bool(true), PrimOp::And, true),
        (ZirType::Bool, ConstVal::Bool(false), PrimOp::Or, true),
        (ZirType::Int, ConstVal::Int(Int::zero()), PrimOp::Add, true),
        (
            ZirType::F64,
            ConstVal::F64(CanonF64::new(1.0)),
            PrimOp::Mul,
            false,
        ),
    ] {
        let mut bm = ModuleBuilder::new();
        let af = EdgeFact::typed(ZirType::Array(Box::new(ty.clone())));
        let tf = EdgeFact::typed(ty);
        let (fm, rm, pm) = bm.begin_function(
            interner.intern("fop"),
            &[ParamSpec::new(af.clone()), ParamSpec::new(af.clone())],
            true,
            sp(),
        )?;
        bm.set_entry(fm);
        let (_, cat) = bm.emit_prim(rm, PrimOp::ArrayConcat, &[pm[0], pm[1]], af.clone(), sp())?;
        let (_, len_v) = bm.emit_prim(rm, PrimOp::ArrayLen, &[cat], f_int(), sp())?;
        let (_, z_i) = bm.emit_const(rm, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cond) = bm.emit_prim(rm, PrimOp::Lt, &[z_i, len_v], f_bool(), sp())?;
        let (_, iv) = bm.emit_const(rm, init_val, tf.clone(), sp())?;
        let (be, pe) = bm.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(af.clone()), ParamSpec::new(tf.clone())],
        )?;
        bm.set_region_results(be, &[pe[1]])?;
        let (bl, pl) = bm.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(af), ParamSpec::new(tf.clone())],
        )?;
        let (_, ll) = bm.emit_prim(bl, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
        let (_, l0) = bm.emit_const(bl, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = bm.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(tf.clone())],
        )?;
        let (_, el) = bm.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], tf.clone(), sp())?;
        let (_, ac) = bm.emit_prim(tb, prim, &[tp[1], el], tf.clone(), sp())?;
        let (_, o1) = bm.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, i1) = bm.emit_prim(tb, PrimOp::Add, &[tp[0], o1], f_int(), sp())?;
        let (_, tc) = bm.emit_prim(tb, PrimOp::Lt, &[i1, ll], f_bool(), sp())?;
        bm.set_region_results(tb, &[tc, i1, ac])?;
        let (_, to) = bm.emit_theta(bl, tb, &[l0, pl[1]], &[f_int(), tf.clone()], sp())?;
        bm.set_region_results(bl, &[to[1]])?;
        let (_, g) = bm.emit_gamma(rm, cond, &[cat, iv], &[be, bl], &[tf], sp())?;
        bm.set_region_results(rm, &[g[0]])?;
        let r = apply_law(
            &bm.finish(),
            &interner,
            AlgebraLawId::FoldDisjointUnion,
            &LawConfig::release(),
        )?;
        assert_eq!(!r.cert.steps.is_empty(), expect_fire);
    }

    // 3. Law 17 default_arm + Law 18 Int-selector multi-way Gamma
    let e_unmatched = interner.intern("otherErr");
    let mut bg = ModuleBuilder::new();
    let (fg, rg, _) =
        bg.begin_function(interner.intern("else_def_and_int_gamma"), &[], true, sp())?;
    bg.set_entry(fg);
    let (eb, _) = bg.create_region(RegionKind::ElseBody, &[])?;
    let (_, ae) = bg.emit_const(
        eb,
        ConstVal::Atom(e_unmatched),
        EdgeFact::typed(ZirType::Atom(Some(e_unmatched))),
        sp(),
    )?;
    bg.set_region_results(eb, &[ae])?;
    let (def_h, _) = bg.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
    )?;
    let (_, rec) = bg.emit_const(def_h, ConstVal::Int(Int::from(55)), f_int(), sp())?;
    bg.set_region_results(def_h, &[rec])?;
    let (_, eo) = bg.emit_else_handle(rg, eb, &[], Some(def_h), &[], &[f_int()], sp())?;
    let (_, sel99) = bg.emit_const(rg, ConstVal::Int(Int::from(99)), f_int(), sp())?;
    let (_, sel0) = bg.emit_const(rg, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (gb_a, _) = bg.create_region(RegionKind::GammaBranch, &[])?;
    let (_, va) = bg.emit_const(gb_a, ConstVal::Int(Int::one()), f_int(), sp())?;
    bg.set_region_results(gb_a, &[va])?;
    let (gb_b, _) = bg.create_region(RegionKind::GammaBranch, &[])?;
    let (_, vb) = bg.emit_const(gb_b, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    bg.set_region_results(gb_b, &[vb])?;
    let (gb_c, _) = bg.create_region(RegionKind::GammaBranch, &[])?;
    let (_, vc) = bg.emit_const(gb_c, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    bg.set_region_results(gb_c, &[vc])?;
    let (gb_d, _) = bg.create_region(RegionKind::GammaBranch, &[])?;
    let (_, vd) = bg.emit_const(gb_d, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    bg.set_region_results(gb_d, &[vd])?;
    let (_, g_def) = bg.emit_gamma(rg, sel99, &[], &[gb_a, gb_b], &[f_int()], sp())?;
    let (_, g_idx) = bg.emit_gamma(rg, sel0, &[], &[gb_c, gb_d], &[f_int()], sp())?;
    let (_, s_out) = bg.emit_prim(rg, PrimOp::Add, &[eo[0], g_def[0]], f_int(), sp())?;
    let (_, s_out2) = bg.emit_prim(rg, PrimOp::Add, &[s_out, g_idx[0]], f_int(), sp())?;
    bg.set_region_results(rg, &[s_out2])?;
    let m_g = bg.finish();
    let r17 = apply_law(
        &m_g,
        &interner,
        AlgebraLawId::ElseRecovery,
        &LawConfig::release(),
    )?;
    assert_eq!(r17.stats.rewrites_applied, 1);
    let r18 = apply_law(
        &r17.module,
        &interner,
        AlgebraLawId::ConditionalCommuting,
        &LawConfig::release(),
    )?;
    assert_eq!(r18.stats.rewrites_applied, 2);

    // 4. Law 19/20/21/24/26/27 extra subcases
    let mut bd = ModuleBuilder::new();
    let (fd, rd, pd) = bd.begin_function(
        interner.intern("d_extra"),
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_map_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))),
        ],
        true,
        sp(),
    )?;
    bd.set_entry(fd);
    let (_, c1) = bd.emit_const(rd, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c2) = bd.emit_const(rd, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, c3) = bd.emit_const(rd, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, m1) = bd.emit_prim(rd, PrimOp::MapMake, &[c1, c2], f_map_int(), sp())?;
    let (_, m2) = bd.emit_prim(rd, PrimOp::MapMake, &[c1, c2, c2, c3], f_map_int(), sp())?;
    let (_, mlen) = bd.emit_prim(rd, PrimOp::MapLen, &[m1], f_int(), sp())?;
    let (_, mget1) = bd.emit_prim(rd, PrimOp::MapGet, &[m1, c1], f_int(), sp())?;
    let (_, mget2) = bd.emit_prim(rd, PrimOp::MapGet, &[m2, c2], f_int(), sp())?;
    let (_, s0) = bd.emit_prim(
        rd,
        PrimOp::SetMake,
        &[],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, slen) = bd.emit_prim(rd, PrimOp::SetLen, &[s0], f_int(), sp())?;
    let (_, sunion) = bd.emit_prim(
        rd,
        PrimOp::SetUnion,
        &[s0, pd[2]],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, empty_a) = bd.emit_prim(rd, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, rcat) = bd.emit_prim(
        rd,
        PrimOp::ArrayConcat,
        &[pd[0], empty_a],
        f_arr_int(),
        sp(),
    )?;
    let (_, a3) = bd.emit_prim(rd, PrimOp::ArrayMake, &[c1, c2, c3], f_arr_int(), sp())?;
    let p_eq = emit_cmp_lam(&mut bd, rd, PrimOp::Eq, 2)?;
    let p_ne = emit_cmp_lam(&mut bd, rd, PrimOp::Ne, 2)?;
    let p_lt = emit_cmp_lam(&mut bd, rd, PrimOp::Lt, 2)?;
    let p_le = emit_cmp_lam(&mut bd, rd, PrimOp::Le, 2)?;
    let p_ge = emit_cmp_lam(&mut bd, rd, PrimOp::Ge, 2)?;
    let p_false = emit_const_bool_lam(&mut bd, rd, false)?;
    let (da1, da1v) = bd.emit_prim(rd, PrimOp::Discard, &[a3, p_eq], f_map_int(), sp())?;
    let (da2, da2v) = bd.emit_prim(rd, PrimOp::Discard, &[a3, p_ne], f_map_int(), sp())?;
    let (da3, da3v) = bd.emit_prim(rd, PrimOp::Discard, &[a3, p_lt], f_map_int(), sp())?;
    let (da4, da4v) = bd.emit_prim(rd, PrimOp::Discard, &[a3, p_le], f_map_int(), sp())?;
    let (da5, da5v) = bd.emit_prim(rd, PrimOp::Discard, &[a3, p_ge], f_map_int(), sp())?;
    let (da6, da6v) = bd.emit_prim(rd, PrimOp::Discard, &[a3, p_false], f_map_int(), sp())?;
    let (_, empty_m) = bd.emit_prim(rd, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, fl_ranti) = bd.emit_const(rd, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, fl_lanti) = bd.emit_const(rd, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, fl_inner) = bd.emit_const(rd, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, j_rk) = bd.emit_prim(
        rd,
        PrimOp::Join3,
        &[empty_m, pd[1], fl_ranti],
        f_map_int(),
        sp(),
    )?;
    let (_, j_lk) = bd.emit_prim(
        rd,
        PrimOp::Join3,
        &[pd[1], empty_m, fl_lanti],
        f_map_int(),
        sp(),
    )?;
    let (_, j_rd) = bd.emit_prim(
        rd,
        PrimOp::Join3,
        &[pd[1], empty_m, fl_inner],
        f_map_int(),
        sp(),
    )?;
    let (_, mode6) = bd.emit_const(rd, ConstVal::Int(Int::from(6)), f_int(), sp())?;
    let (_, jn6) = bd.emit_prim(
        rd,
        PrimOp::JoinNWay,
        &[mode6, pd[0], pd[0]],
        f_arr_int(),
        sp(),
    )?;
    // Law 24: Lambda MapGet + Reindex MapGet + inclusive RangeGet
    let fam_lam = emit_id_lam(&mut bd, rd)?;
    let (_, g_lam) = bd.emit_prim(rd, PrimOp::MapGet, &[fam_lam, c2], f_int(), sp())?;
    let (r_val_n, r_val_v) = bd.emit_prim(
        rd,
        PrimOp::Reindex,
        &[pd[1], fam_lam, fam_lam],
        f_map_int(),
        sp(),
    )?;
    let (_, g_reidx) = bd.emit_prim(rd, PrimOp::MapGet, &[r_val_v, c2], f_int(), sp())?;
    let (_, rng_inc) = bd.emit_prim(
        rd,
        PrimOp::RangeMake { inclusive: true },
        &[c1, c3],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, g_rng_inc) = bd.emit_prim(rd, PrimOp::RangeGet, &[rng_inc, c2], f_int(), sp())?;
    // Law 26: idempotent SeqSort + Case C SeqSort(Reindex(unsorted, +1)) + Law 27 ELIDE_NOOP
    let (_, asc) = bd.emit_const(rd, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, elide) = bd.emit_const(rd, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let (_, s_a) = bd.emit_prim(rd, PrimOp::SeqSort, &[pd[0], asc], f_arr_int(), sp())?;
    let (_, s_b) = bd.emit_prim(rd, PrimOp::SeqSort, &[s_a, asc], f_arr_int(), sp())?;
    let (r_inc_n, r_inc_v) =
        bd.emit_prim(rd, PrimOp::Reindex, &[pd[0], fam_lam], f_arr_int(), sp())?;
    let (_, s_comm) = bd.emit_prim(rd, PrimOp::SeqSort, &[r_inc_v, asc], f_arr_int(), sp())?;
    let (_, s_noop) = bd.emit_prim(rd, PrimOp::SeqSort, &[pd[0], elide], f_arr_int(), sp())?;
    let (_, out_all) = bd.emit_prim(
        rd,
        PrimOp::TupleMake,
        &[
            mlen, mget1, mget2, slen, sunion, rcat, da1v, da2v, da3v, da4v, da5v, da6v, j_rk, j_lk,
            j_rd, jn6, g_lam, g_reidx, g_rng_inc, s_b, s_comm, s_noop,
        ],
        EdgeFact::default(),
        sp(),
    )?;
    bd.set_region_results(rd, &[out_all])?;
    let mut md = bd.finish();
    for dn in [da1, da2, da3, da4, da5, da6] {
        md.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let id_cert = make_cert(
        &interner,
        ZirCatalogEntry::Identity,
        ZirEdgeInvertibility::Bijective,
        ZirWitnessDetail::Identity,
    );
    md.remaps.push(NodeRemapInfo {
        node: r_val_n,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(id_cert.clone()),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    md.remaps.push(NodeRemapInfo {
        node: r_inc_n,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    validate_module(&md)?;
    for (law, min_fires) in [
        (AlgebraLawId::EmptySingletonFam, 5usize),
        (AlgebraLawId::DiscardFamFusion, 6),
        (AlgebraLawId::JoinEquivalence, 4),
        (AlgebraLawId::LookupThroughFam, 4),
        (AlgebraLawId::OrderPreservingReindex, 2),
        (AlgebraLawId::RankPassBijection, 1),
    ] {
        let r = apply_law(&md, &interner, law, &LawConfig::release())?;
        validate_module(&r.module)?;
        assert!(
            r.stats.rewrites_applied >= min_fires,
            "expected >= {min_fires} fires for {law:?}, got {}",
            r.stats.rewrites_applied
        );
    }
    Ok(())
}
