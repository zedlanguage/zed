//! Targeted unit coverage for Wave O15-C touched files in `zed-opt`:
//! `inline_small`, `inline_small_clone`, and `egraph::zir_bridge::subdag`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ForkMode, FuncId, IdSpan, IntrinsicId, IntrinsicTag,
    JoinMode, ModuleBuilder, NodeKind, ParBoolOp, ParamSpec, PortOp, PrimOp, RegionKind,
    TierVariantEntry, ZirAdKind, ZirAdSite, ZirCExport, ZirFfiPrim, ZirForeignImport, ZirLinalgOp,
    ZirLinalgTag, ZirModule, ZirType, validate_module,
};

use crate::egraph::zir_bridge::{
    SubdagConfig, collect_nested_regions, extract_pure_subdags_in_region,
};
use crate::inline_small::{InlineSmallConfig, inline_small_helpers};
use crate::wave_o8_util::push_child_regions;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn emit_eh_callee(
    b: &mut ModuleBuilder,
    name: SymId,
    atom_e: SymId,
    with_default: bool,
    with_gamma: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let params = if with_gamma {
        vec![p(fi()), p(fb())]
    } else {
        vec![p(fi())]
    };
    let (fid, r, pv) = b.begin_function(name, &params, false, sp())?;
    let x = if with_default {
        b.emit_load_param(r, 0, fi(), sp())?.1
    } else {
        pv[0]
    };
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[p(fi())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let (ea, eap) = b.create_region(RegionKind::ElseHandler, &[p(EdgeFact::unknown()), p(fi())])?;
    b.set_region_results(ea, &[eap[1]])?;
    let def_arm = if with_default {
        let (ed, edp) =
            b.create_region(RegionKind::ElseHandler, &[p(EdgeFact::unknown()), p(fi())])?;
        b.set_region_results(ed, &[edp[1]])?;
        Some(ed)
    } else {
        None
    };
    let (_, eo) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: atom_e,
            handler: ea,
        }],
        def_arm,
        &[x],
        &[fi()],
        sp(),
    )?;
    if with_gamma {
        let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[p(fi())])?;
        b.set_region_results(g0, &[gp0[0]])?;
        let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[p(fi())])?;
        b.set_region_results(g1, &[gp1[0]])?;
        let (_, go) = b.emit_gamma(r, pv[1], &[eo[0]], &[g0, g1], &[fi()], sp())?;
        b.set_region_results(r, &go)?;
    } else {
        b.set_region_results(r, &eo)?;
    }
    Ok(fid)
}

fn attach_special_tables(m: &mut ZirModule, specs: &[FuncId], primal: FuncId, sym: SymId) {
    m.memoized_funcs.push(specs[0]);
    m.intrinsics.push(IntrinsicTag {
        func: specs[1],
        id: IntrinsicId::BitPopcount,
    });
    m.c_exports.push(ZirCExport {
        func: specs[2],
        c_symbol: "c".into(),
        zed_name: "z".into(),
        arena_mode: false,
    });
    m.foreign_imports.push(ZirForeignImport {
        func: specs[3],
        library: "m".into(),
        symbol: "sin".into(),
        isolated: false,
        commutes_all: false,
        params: vec![ZirFfiPrim::I64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: 0,
        signal_atom: 0,
        exit_atom: 0,
        none_atom: 0,
        ret_refinement: None,
    });
    m.linalg_tags.push(ZirLinalgTag {
        func: specs[4],
        op: ZirLinalgOp::MatvecDense { m: None, k: None },
        layout: None,
        dim_mismatch_atom: sym,
        singular_atom: sym,
    });
    m.ad_sites.push(ZirAdSite {
        func: specs[5],
        primal_func: primal,
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    m.tier_variants.push(TierVariantEntry {
        base_func: specs[6],
        tier_idx: 0,
        variant_func: specs[7],
    });
}

#[test]
fn inline_small_else_handle_gamma_theta_and_projection_folding() -> Res {
    let mut it = Interner::new();
    let (atom_e, fa, fb_s) = (it.intern("err"), it.intern("a"), it.intern("b"));
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let rec_f = EdgeFact::typed(ZirType::Record(vec![
        (fa, ZirType::Int),
        (fb_s, ZirType::Int),
    ]));
    let mut b = ModuleBuilder::new();
    let f_eh1 = emit_eh_callee(&mut b, it.intern("eh1"), atom_e, true, false)?;
    let f_eh2 = emit_eh_callee(&mut b, it.intern("eh2"), atom_e, false, true)?;

    let (f_tup, rt, pt) = b.begin_function(it.intern("mk_tup"), &[p(fi())], false, sp())?;
    let (_, c1t) = b.emit_const(rt, ConstVal::Int(Int::from(1)), fi(), sp())?;
    let (_, tmk) = b.emit_prim(rt, PrimOp::TupleMake, &[pt[0], c1t], tup_f.clone(), sp())?;
    b.set_region_results(rt, &[tmk])?;

    let (f_rec, rr, pr) = b.begin_function(it.intern("mk_rec"), &[p(fi())], false, sp())?;
    let (_, ka) = b.emit_const(
        rr,
        ConstVal::Atom(fa),
        EdgeFact::typed(ZirType::Atom(Some(fa))),
        sp(),
    )?;
    let (_, kb) = b.emit_const(
        rr,
        ConstVal::Atom(fb_s),
        EdgeFact::typed(ZirType::Atom(Some(fb_s))),
        sp(),
    )?;
    let (_, c2r) = b.emit_const(rr, ConstVal::Int(Int::from(2)), fi(), sp())?;
    let (_, rmk) = b.emit_prim(
        rr,
        PrimOp::RecordMake,
        &[ka, c2r, kb, pr[0]],
        rec_f.clone(),
        sp(),
    )?;
    b.set_region_results(rr, &[rmk])?;

    let (fm, rm, pm) = b.begin_function(
        it.intern("main"),
        &[p(fi()), p(fb()), p(rec_f.clone())],
        true,
        sp(),
    )?;
    b.set_entry(fm);
    let (_, e1) = b.emit_apply(rm, ApplyTarget::Direct(f_eh1), &[pm[0]], &[fi()], sp())?;
    let (_, e2) = b.emit_apply(
        rm,
        ApplyTarget::Direct(f_eh2),
        &[e1[0], pm[1]],
        &[fi()],
        sp(),
    )?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[p(fi())])?;
    let (_, tc) = b.emit_apply(tb, ApplyTarget::Direct(f_tup), &[tp[0]], &[tup_f], sp())?;
    let (_, tg) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tc[0]], fi(), sp())?;
    let (_, rc) = b.emit_apply(tb, ApplyTarget::Direct(f_rec), &[tg], &[rec_f], sp())?;
    let (_, rg) = b.emit_prim(tb, PrimOp::RecordGet(fb_s), &[rc[0]], fi(), sp())?;
    let (_, rg_p) = b.emit_prim(tb, PrimOp::RecordGet(fa), &[pm[2]], fi(), sp())?;
    let (_, sum) = b.emit_prim(tb, PrimOp::Add, &[rg, rg_p], fi(), sp())?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), fb(), sp())?;
    b.set_region_results(tb, &[cf, sum])?;
    let (_, to) = b.emit_theta(rm, tb, &[e2[0]], &[fi()], sp())?;
    b.set_region_results(rm, &to)?;

    let mut m = b.finish();
    validate_module(&m)?;
    let cfg = InlineSmallConfig {
        max_gamma_nodes: 2,
        ..InlineSmallConfig::default()
    };
    let st = inline_small_helpers(&mut m, &cfg);
    assert_eq!((st.inlined_calls, st.inlined_in_theta), (4, 2));
    assert_eq!((st.folded_tuple_gets, st.folded_record_gets), (1, 1));
    assert!(st.dce_removed >= 4, "got {st:?}");
    validate_module(&m)?;
    Ok(())
}

fn emit_big_gamma_callee(b: &mut ModuleBuilder, name: SymId) -> Result<FuncId, Box<dyn Error>> {
    let (f_big, rbig, pbig) = b.begin_function(name, &[p(fi()), p(fb())], false, sp())?;
    let mut cur = pbig[0];
    for _ in 0..2 {
        let (ga, gpa) = b.create_region(RegionKind::GammaBranch, &[p(fi())])?;
        b.set_region_results(ga, &gpa)?;
        let (gb, gpb) = b.create_region(RegionKind::GammaBranch, &[p(fi())])?;
        b.set_region_results(gb, &gpb)?;
        cur = b
            .emit_gamma(rbig, pbig[1], &[cur], &[ga, gb], &[fi()], sp())?
            .1[0];
    }
    b.set_region_results(rbig, &[cur])?;
    Ok(f_big)
}

type GuardCallees = (FuncId, Vec<FuncId>, Vec<FuncId>);

fn emit_guard_callees(
    b: &mut ModuleBuilder,
    it: &mut Interner,
    sym: SymId,
) -> Result<GuardCallees, Box<dyn Error>> {
    let ps = [p(fi())];
    let (f_leaf, rl, pl) = b.begin_function(it.intern("leaf"), &ps, false, sp())?;
    let (_, c1) = b.emit_const(rl, ConstVal::Int(Int::from(1)), fi(), sp())?;
    let (_, la) = b.emit_prim(rl, PrimOp::Add, &[pl[0], c1], fi(), sp())?;
    b.set_region_results(rl, &[la])?;
    let (f_nl, rnl, pnl) = b.begin_function(it.intern("nonleaf"), &ps, false, sp())?;
    let (_, nlo) = b.emit_apply(rnl, ApplyTarget::Direct(f_leaf), &[pnl[0]], &[fi()], sp())?;
    b.set_region_results(rnl, &nlo)?;
    let (fa, ra, pa) = b.begin_function(it.intern("ma"), &ps, false, sp())?;
    let (fb_id, rb, pb) = b.begin_function(it.intern("mb"), &ps, false, sp())?;
    let (_, anl) = b.emit_apply(ra, ApplyTarget::Direct(f_nl), &[pa[0]], &[fi()], sp())?;
    let (_, ab) = b.emit_apply(ra, ApplyTarget::Direct(fb_id), &[anl[0]], &[fi()], sp())?;
    b.set_region_results(ra, &ab)?;
    let (_, ba) = b.emit_apply(rb, ApplyTarget::Direct(fa), &[pb[0]], &[fi()], sp())?;
    b.set_region_results(rb, &ba)?;
    let (f_self, rs, psf) = b.begin_function(it.intern("self_r"), &ps, false, sp())?;
    let (_, so) = b.emit_apply(rs, ApplyTarget::Direct(f_self), &[psf[0]], &[fi()], sp())?;
    b.set_region_results(rs, &so)?;
    let (f_cs, rcs, pcs) = b.begin_function(it.intern("cs"), &ps, false, sp())?;
    b.record_cryptosafe(f_cs);
    b.set_region_results(rcs, &pcs)?;
    let (f_imp, rimp, pimp) = b.begin_function(it.intern("imp"), &ps, false, sp())?;
    let (_, po) = b.emit_port_call(rimp, sym, PortOp::Sync, &[pimp[0]], &[fi()], sp())?;
    b.set_region_results(rimp, &po)?;
    let mut specs = Vec::new();
    for i in 0..8 {
        let (sf, sr, sp_v) = b.begin_function(SymId(500 + i), &ps, false, sp())?;
        b.set_region_results(sr, &sp_v)?;
        specs.push(sf);
    }
    let calls = vec![
        fa, f_self, f_cs, f_imp, specs[0], specs[1], specs[2], f_leaf, f_leaf,
    ];
    Ok((f_leaf, calls, specs))
}

#[test]
fn inline_small_guards_special_recursive_crypto_and_budgets() -> Res {
    assert_eq!(
        inline_small_helpers(&mut ZirModule::new(), &InlineSmallConfig::default()).inlined_calls,
        0
    );
    let mut it = Interner::new();
    let sym = it.intern("s");
    let mut b = ModuleBuilder::new();
    let (f_leaf, calls, specs) = emit_guard_callees(&mut b, &mut it, sym)?;
    let f_big = emit_big_gamma_callee(&mut b, it.intern("big"))?;

    let (fm, rm, pm) = b.begin_function(it.intern("main"), &[p(fi()), p(fb())], true, sp())?;
    b.set_entry(fm);
    let mut acc = pm[0];
    for callee in calls {
        acc = b
            .emit_apply(rm, ApplyTarget::Direct(callee), &[acc], &[fi()], sp())?
            .1[0];
    }
    let _ = b.emit_apply(rm, ApplyTarget::Direct(f_big), &[acc, pm[1]], &[fi()], sp())?;
    let _ = b.emit_apply(rm, ApplyTarget::Direct(f_leaf), &[], &[fi()], sp())?;
    let _ = b.emit_apply(rm, ApplyTarget::Direct(f_leaf), &[acc], &[fi(), fi()], sp())?;
    b.set_region_results(rm, &[acc])?;

    let mut m = b.finish();
    attach_special_tables(&mut m, &specs, f_leaf, sym);
    let mut m_mod_cap = m.clone();

    let cfg_caller = InlineSmallConfig {
        max_gamma_nodes: 1,
        max_module_growth: 6,
        max_caller_growth: 2,
        fold_projections: false,
        ..InlineSmallConfig::default()
    };
    let st = inline_small_helpers(&mut m, &cfg_caller);
    assert!(st.inlined_calls >= 2 && st.skipped_budget >= 1);
    assert!(st.skipped_recursive >= 2 && st.skipped_cryptosafe >= 1);
    assert!(st.skipped_impure_or_ports >= 4 && st.skipped_too_large >= 1);
    let cfg_mod = InlineSmallConfig {
        max_module_growth: 1,
        max_caller_growth: 100,
        fold_projections: false,
        ..InlineSmallConfig::default()
    };
    assert!(inline_small_helpers(&mut m_mod_cap, &cfg_mod).skipped_budget >= 1);
    Ok(())
}

#[test]
fn subdag_extraction_covers_all_scalar_types_consts_rat_and_diamonds() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (ff64, ff32) = (EdgeFact::typed(ZirType::F64), EdgeFact::typed(ZirType::F32));
    let frat = EdgeFact::typed(ZirType::Rat);
    let farr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (fid, r, ps) = b.begin_function(
        it.intern("subdag_all"),
        &[
            p(fi()),
            p(fb()),
            p(ff64.clone()),
            p(ff32.clone()),
            p(frat.clone()),
            p(farr.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);

    let (_, c_rat) = b.emit_const(r, ConstVal::Rat(Rat::one()), frat.clone(), sp())?;
    let (_, c_f64) = b.emit_const(r, ConstVal::F64(CanonF64::new(2.0)), ff64.clone(), sp())?;
    let (_, c_f32) = b.emit_const(r, ConstVal::F32(CanonF32::new(2.0)), ff32.clone(), sp())?;
    let (_, c_bool) = b.emit_const(r, ConstVal::Bool(true), fb(), sp())?;
    let (_, _c_mis) = b.emit_const(r, ConstVal::Int(Int::from(1)), ff64.clone(), sp())?;
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0)), fi(), sp())?;
    let (_, cneg) = b.emit_const(r, ConstVal::Int(Int::from(-1)), fi(), sp())?;
    let (_, c65) = b.emit_const(r, ConstVal::Int(Int::from(65)), fi(), sp())?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), fi(), sp())?;

    let (_, f32_a) = b.emit_prim(r, PrimOp::Add, &[ps[3], c_f32], ff32.clone(), sp())?;
    let (_, _f32_abs) = b.emit_prim(r, PrimOp::Abs, &[f32_a], ff32, sp())?;
    let (_, f64_d) = b.emit_prim(r, PrimOp::Div, &[ps[2], c_f64], ff64.clone(), sp())?;
    let (_, _f64_abs) = b.emit_prim(r, PrimOp::Abs, &[f64_d], ff64, sp())?;
    let (_, _f64_eq) = b.emit_prim(r, PrimOp::Eq, &[ps[2], c_f64], fb(), sp())?;
    let (_, b_ne) = b.emit_prim(r, PrimOp::Ne, &[ps[1], c_bool], fb(), sp())?;
    let (_, _b_lt) = b.emit_prim(r, PrimOp::Lt, &[b_ne, c_bool], fb(), sp())?;
    let (_, _rat_sub) = b.emit_prim(r, PrimOp::Sub, &[ps[4], c_rat], frat, sp())?;

    let (_, i_neg) = b.emit_prim(r, PrimOp::Neg, &[ps[0]], fi(), sp())?;
    let (_, i_abs) = b.emit_prim(r, PrimOp::Abs, &[i_neg], fi(), sp())?;
    let (_, i_not) = b.emit_prim(r, PrimOp::BitNot, &[i_abs], fi(), sp())?;
    let (_, _i_lt) = b.emit_prim(r, PrimOp::Lt, &[i_not, c1], fb(), sp())?;
    for (op, rhs) in [
        (PrimOp::Div, c0),
        (PrimOp::Mod, c0),
        (PrimOp::Shr, cneg),
        (PrimOp::Shl, c65),
        (PrimOp::Pow, c65),
    ] {
        let _ = b.emit_prim(r, op, &[ps[0], rhs], fi(), sp())?;
    }
    let _ = b.emit_prim(r, PrimOp::ArrayMake, &[], farr, sp())?;
    let _ = b.emit_prim(r, PrimOp::ArrayLen, &[ps[5]], fi(), sp())?;

    let (_, d1) = b.emit_prim(r, PrimOp::Add, &[ps[0], c1], fi(), sp())?;
    let (_, d2) = b.emit_prim(r, PrimOp::Add, &[d1, c1], fi(), sp())?;
    let (_, d3) = b.emit_prim(r, PrimOp::Add, &[d2, ps[0]], fi(), sp())?;
    let _ = b.emit_prim(r, PrimOp::Sub, &[ps[0], c1], fi(), sp())?;
    let (gb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb, &[c1])?;
    let _ = b.emit_gamma(r, ps[1], &[], &[gb, gb], &[fi()], sp())?;
    b.emit_return(r, &[d3], sp())?;
    b.set_region_results(r, &[d3])?;

    let m = b.finish();
    assert_eq!(collect_nested_regions(&m, r, 8), vec![r, gb]);
    assert!(extract_pure_subdags_in_region(&m, r, SubdagConfig::default()).len() >= 3);
    Ok(())
}

#[test]
fn wave_o8_push_child_regions_covers_par_and_leaf_kinds() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(it.intern("par_kids"), &[p(fb())], true, sp())?;
    b.set_entry(fid);
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g0, &[pv[0]])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g1, &[pv[0]])?;
    let (_, go) = b.emit_gamma(root, pv[0], &[], &[g0, g1], &[fb()], sp())?;
    b.set_region_results(root, &go)?;
    let mut m = b.finish();
    let br_start = m.region_pool.len() as u32;
    m.region_pool.extend_from_slice(&[g0, g1]);
    let brs = IdSpan::new(br_start, 2);
    let mut stack = Vec::new();
    for k in [
        NodeKind::ParBool {
            op: ParBoolOp::And,
            full_scan: false,
            branches: brs,
        },
        NodeKind::ParFork {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            branches: brs,
        },
        NodeKind::DagSchedule {
            fork_mode: ForkMode::Inline,
            chunks: brs,
            schedule_idx: 0,
        },
        NodeKind::ElseHandle {
            body: g0,
            arms: IdSpan::new(999, 1),
            default_arm: None,
        },
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        },
        NodeKind::PortCall {
            port: it.intern("p"),
            op: PortOp::Sync,
        },
        NodeKind::LoadParam { index: 0 },
        NodeKind::Return,
        NodeKind::Gamma {
            branches: IdSpan::new(999, 1),
        },
    ] {
        push_child_regions(&m, k, false, &mut stack);
    }
    assert_eq!(stack.len(), 7);
    Ok(())
}
