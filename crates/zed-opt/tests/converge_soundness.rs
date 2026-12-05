//! `#1077` adversarial soundness regressions for `zed-opt::converge`
//! covering Defects 1, 2A, 2B, 2C, 2D, and `LoopBreakFixpoint` (`0` `unsafe`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{ConvergeConfig, ConvergeKind, converge_module};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirType,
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
fn f_arr() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn c_int(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())?
        .1)
}
fn c_bool(b: &mut ModuleBuilder, r: RegionId, v: bool) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Bool(v), f_bool(), sp())?.1)
}

fn add_guarded_up(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    guard_atom: &str,
    fallible_gamma_pred: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let atom_sym = interner.intern(guard_atom);
    let (fid, body, ps) = b.begin_function(
        interner.intern("up"),
        &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (eb, ebp) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
    )?;
    let got = b
        .emit_prim(eb, PrimOp::ArrayGet, &[ebp[0], ebp[1]], f_int(), sp())?
        .1;
    b.set_region_results(eb, &[got])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(atom_sym)))),
            ParamSpec::new(f_arr()),
            ParamSpec::new(f_int()),
        ],
    )?;
    b.set_region_results(eh, &[ehp[2]])?;
    let arm = ElseArm {
        atom: atom_sym,
        handler: eh,
    };
    if fallible_gamma_pred {
        let c1 = c_int(b, body, 1)?;
        let q = b
            .emit_prim(body, PrimOp::Div, &[c1, ps[1]], f_int(), sp())?
            .1;
        let c0 = c_int(b, body, 0)?;
        let eq0 = b.emit_prim(body, PrimOp::Eq, &[q, c0], f_bool(), sp())?.1;
        let (b0, b0p) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
        )?;
        let eout = b
            .emit_else_handle(b0, eb, &[arm], None, &[b0p[0], b0p[1]], &[f_int()], sp())?
            .1[0];
        b.set_region_results(b0, &[eout])?;
        let (b1, b1p) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
        )?;
        b.set_region_results(b1, &[b1p[1]])?;
        let gout = b
            .emit_gamma(body, eq0, &[ps[0], ps[1]], &[b0, b1], &[f_int()], sp())?
            .1[0];
        b.set_region_results(body, &[gout])?;
    } else {
        let eout = b
            .emit_else_handle(body, eb, &[arm], None, &[ps[0], ps[1]], &[f_int()], sp())?
            .1[0];
        b.set_region_results(body, &[eout])?;
    }
    Ok(fid)
}

fn add_counted_loop_fn(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    up_fid: FuncId,
    init_t: i64,
) -> Result<(), Box<dyn Error>> {
    let (_, body, ps) = b.begin_function(
        interner.intern("walk_counted"),
        &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let c0 = c_int(b, body, 0)?;
    let t_start = c_int(b, body, init_t)?;
    let len = b
        .emit_prim(body, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?
        .1;
    let enter = b.emit_prim(body, PrimOp::Lt, &[c0, len], f_bool(), sp())?.1;
    let init_gs = b
        .emit_prim(body, PrimOp::ArrayMake, &[ps[1]], f_arr(), sp())?
        .1;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br0, &[init_gs])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr())],
    )?;
    let z0 = c_int(b, tb, 0)?;
    let c1 = c_int(b, tb, 1)?;
    let cur = b
        .emit_prim(tb, PrimOp::ArrayGet, &[tp[1], z0], f_int(), sp())?
        .1;
    let nxt = b
        .emit_apply(
            tb,
            ApplyTarget::Direct(up_fid),
            &[ps[0], cur],
            &[f_int()],
            sp(),
        )?
        .1[0];
    let ngs = b
        .emit_prim(tb, PrimOp::ArraySet, &[tp[1], z0, nxt], f_arr(), sp())?
        .1;
    let nt = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?.1;
    let cont = b.emit_prim(tb, PrimOp::Lt, &[nt, len], f_bool(), sp())?.1;
    b.set_region_results(tb, &[cont, nt, ngs])?;
    let th_outs = b
        .emit_theta(br1, tb, &[t_start, init_gs], &[f_int(), f_arr()], sp())?
        .1;
    b.set_region_results(br1, &[th_outs[1]])?;
    let g_out = b
        .emit_gamma(body, enter, &[], &[br0, br1], &[f_arr()], sp())?
        .1[0];
    let z0_f = c_int(b, body, 0)?;
    let res = b
        .emit_prim(body, PrimOp::ArrayGet, &[g_out, z0_f], f_int(), sp())?
        .1;
    b.set_region_results(body, &[res])?;
    Ok(())
}

#[test]
fn defect_2a_and_2b_reject_nonzero_t_wrong_else_atom_and_fallible_gamma_pred() -> TestRes {
    let cfg = ConvergeConfig::release();

    // Control: valid `#outOfBounds` + `init_t = 0` converges as `BoundedAncestorLoop`.
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        add_counted_loop_fn(&mut b, &mut interner, up, 0)?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.from_bounded_loop, 1);
    }

    // Defect 2A: non-zero `init_t = 1` MUST NOT converge!
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        add_counted_loop_fn(&mut b, &mut interner, up, 1)?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.converged_funcs, 0);
    }

    // Defect 2B(1): wrong `ElseHandle` atom (`#divByZero` instead of `#outOfBounds`) MUST NOT converge!
    {
        let mut interner = Interner::new();
        let _ = interner.intern("outOfBounds");
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "divByZero", false)?;
        add_counted_loop_fn(&mut b, &mut interner, up, 0)?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.converged_funcs, 0);
    }

    // Defect 2B(2): fallible `Div` inside `up`'s `Gamma` predicate MUST NOT converge!
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", true)?;
        add_counted_loop_fn(&mut b, &mut interner, up, 0)?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.converged_funcs, 0);
    }
    Ok(())
}

#[test]
fn defect_2c_indexed_rejects_nonempty_map_make_mismatched_fb_and_wrong_atom() -> TestRes {
    let cfg = ConvergeConfig::release();
    for mode in 0..3u8 {
        let mut interner = Interner::new();
        let _ = interner.intern("notFound");
        let wrong_sym = interner.intern("divByZero");
        let nf_sym = interner.intern("notFound");
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        let (_, body, ps) = b.begin_function(
            interner.intern("bad_indexed"),
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let len = b
            .emit_prim(body, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?
            .1;
        let k0 = c_int(&mut b, body, if mode == 1 { 0 } else { 1 })?;
        let enter = b.emit_prim(body, PrimOp::Le, &[k0, len], f_bool(), sp())?.1;
        let seed_base = if mode == 0 {
            // Non-empty `MapMake` (Defect 2C i)!
            let k9 = c_int(&mut b, body, 9)?;
            b.emit_prim(body, PrimOp::MapMake, &[k9, k9], f_map(), sp())?
                .1
        } else {
            b.emit_prim(body, PrimOp::MapMake, &[], f_map(), sp())?.1
        };
        let seed_k = c_int(&mut b, body, if mode == 1 { -1 } else { 0 })?;
        let init_m = b
            .emit_prim(
                body,
                PrimOp::MapSet,
                &[seed_base, seed_k, ps[1]],
                f_map(),
                sp(),
            )?
            .1;
        let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br0, &[init_m])?;
        let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map())],
        )?;
        let c1 = c_int(&mut b, tb, 1)?;
        let km1 = b.emit_prim(tb, PrimOp::Sub, &[tp[0], c1], f_int(), sp())?.1;
        let prev = b
            .emit_prim(tb, PrimOp::MapGet, &[tp[1], km1], f_int(), sp())?
            .1;
        let nxt = b
            .emit_apply(
                tb,
                ApplyTarget::Direct(up),
                &[ps[0], prev],
                &[f_int()],
                sp(),
            )?
            .1[0];
        let nm = b
            .emit_prim(tb, PrimOp::MapSet, &[tp[1], tp[0], nxt], f_map(), sp())?
            .1;
        let nk = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?.1;
        let cont = b.emit_prim(tb, PrimOp::Le, &[nk, len], f_bool(), sp())?.1;
        b.set_region_results(tb, &[cont, nk, nm])?;
        let th_outs = b
            .emit_theta(br1, tb, &[k0, init_m], &[f_int(), f_map()], sp())?
            .1;
        b.set_region_results(br1, &[th_outs[1]])?;
        let gm = b
            .emit_gamma(body, enter, &[], &[br0, br1], &[f_map()], sp())?
            .1[0];
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let mg = b
            .emit_prim(eb, PrimOp::MapGet, &[gm, len], f_int(), sp())?
            .1;
        b.set_region_results(eb, &[mg])?;
        let arm_sym = if mode == 2 { wrong_sym } else { nf_sym };
        let (eh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(
                arm_sym,
            ))))],
        )?;
        // Mode 1: mismatched fallback (`len` != `v`) on `(0, -1)` seed (Defect 2C ii)!
        let fb_val = if mode == 1 { len } else { ps[1] };
        b.set_region_results(eh, &[fb_val])?;
        let arm = ElseArm {
            atom: arm_sym,
            handler: eh,
        };
        let out = b
            .emit_else_handle(body, eb, &[arm], None, &[], &[f_int()], sp())?
            .1[0];
        b.set_region_results(body, &[out])?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.converged_funcs, 0, "mode={mode} must be rejected");
    }
    Ok(())
}

#[test]
fn defect_2d_rejects_f64_signed_zero_forged_edge_fact_and_fallible_side_nodes() -> TestRes {
    let cfg = ConvergeConfig::release();

    // 1. Float (`F64`) signed-zero `+0.0 == -0.0` tail-rec MUST NOT converge!
    {
        let mut interner = Interner::new();
        let f64_f = EdgeFact::typed(ZirType::F64);
        let mut b = ModuleBuilder::new();
        let (step_f, sb, sp_p) = b.begin_function(
            interner.intern("step_f64"),
            &[ParamSpec::new(f64_f.clone())],
            true,
            sp(),
        )?;
        b.set_region_results(sb, &[sp_p[0]])?;
        let (wf, wb, wp) = b.begin_function(
            interner.intern("walk_f64"),
            &[ParamSpec::new(f64_f.clone())],
            true,
            sp(),
        )?;
        let nxt = b
            .emit_apply(
                wb,
                ApplyTarget::Direct(step_f),
                &[wp[0]],
                std::slice::from_ref(&f64_f),
                sp(),
            )?
            .1[0];
        let eq = b
            .emit_prim(wb, PrimOp::Eq, &[nxt, wp[0]], f_bool(), sp())?
            .1;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let rc = b
            .emit_apply(
                b0,
                ApplyTarget::Direct(wf),
                &[nxt],
                std::slice::from_ref(&f64_f),
                sp(),
            )?
            .1[0];
        b.set_region_results(b0, &[rc])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b1, &[wp[0]])?;
        let go = b.emit_gamma(wb, eq, &[], &[b0, b1], &[f64_f], sp())?.1[0];
        b.set_region_results(wb, &[go])?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.converged_funcs, 0);
    }

    // 2. Forged `EdgeFact` (`step` returns `Bool`, `walk` claims `Int`) MUST NOT converge!
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (step_f, sb, sp_p) = b.begin_function(
            interner.intern("bad_step"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let c0 = c_int(&mut b, sb, 0)?;
        let cmp = b
            .emit_prim(sb, PrimOp::Eq, &[sp_p[0], c0], f_bool(), sp())?
            .1;
        b.set_region_results(sb, &[cmp])?;
        let (wf, wb, wp) = b.begin_function(
            interner.intern("forged_walk"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let nxt = b
            .emit_apply(wb, ApplyTarget::Direct(step_f), &[wp[0]], &[f_int()], sp())?
            .1[0];
        let eq = b
            .emit_prim(wb, PrimOp::Eq, &[nxt, wp[0]], f_bool(), sp())?
            .1;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let rc = b
            .emit_apply(b0, ApplyTarget::Direct(wf), &[nxt], &[f_int()], sp())?
            .1[0];
        b.set_region_results(b0, &[rc])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b1, &[wp[0]])?;
        let go = b.emit_gamma(wb, eq, &[], &[b0, b1], &[f_int()], sp())?.1[0];
        b.set_region_results(wb, &[go])?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.converged_funcs, 0);
    }

    // 3. Dead unguarded side nodes (`par[999]`, `Const(Atom(#boom))`, `[][0]`) MUST NOT be dropped!
    for side_kind in 0..3u8 {
        let mut interner = Interner::new();
        let boom = interner.intern("boom");
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        let (wf, wb, wp) = b.begin_function(
            interner.intern("walk_side"),
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        match side_kind {
            0 => {
                let c999 = c_int(&mut b, wb, 999)?;
                let _ = b.emit_prim(wb, PrimOp::ArrayGet, &[wp[0], c999], f_int(), sp())?;
            }
            1 => {
                let _ = b.emit_const(
                    wb,
                    ConstVal::Atom(boom),
                    EdgeFact::typed(ZirType::Atom(Some(boom))),
                    sp(),
                )?;
            }
            _ => {
                let empty = b.emit_prim(wb, PrimOp::ArrayMake, &[], f_arr(), sp())?.1;
                let c0 = c_int(&mut b, wb, 0)?;
                let _ = b.emit_prim(wb, PrimOp::ArrayGet, &[empty, c0], f_int(), sp())?;
            }
        }
        let nxt = b
            .emit_apply(
                wb,
                ApplyTarget::Direct(up),
                &[wp[0], wp[1]],
                &[f_int()],
                sp(),
            )?
            .1[0];
        let eq = b
            .emit_prim(wb, PrimOp::Eq, &[nxt, wp[1]], f_bool(), sp())?
            .1;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let rc = b
            .emit_apply(b0, ApplyTarget::Direct(wf), &[wp[0], nxt], &[f_int()], sp())?
            .1[0];
        b.set_region_results(b0, &[rc])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b1, &[wp[1]])?;
        let go = b.emit_gamma(wb, eq, &[], &[b0, b1], &[f_int()], sp())?.1[0];
        b.set_region_results(wb, &[go])?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(
            res.stats.converged_funcs, 0,
            "side_kind={side_kind} must reject"
        );
    }

    // 4. Stray `Const(Atom(#boom))` used in `Eq` inside a `LoopUntil` body MUST NOT be dropped!
    {
        let mut interner = Interner::new();
        let boom = interner.intern("boom");
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        let (_, wb, wp) = b.begin_function(
            interner.intern("loop_atom_side"),
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let init_gs = b
            .emit_prim(wb, PrimOp::ArrayMake, &[wp[1]], f_arr(), sp())?
            .1;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_arr())])?;
        let z0 = c_int(&mut b, tb, 0)?;
        let a_boom = b
            .emit_const(
                tb,
                ConstVal::Atom(boom),
                EdgeFact::typed(ZirType::Atom(Some(boom))),
                sp(),
            )?
            .1;
        let _ = b.emit_prim(tb, PrimOp::Eq, &[a_boom, a_boom], f_bool(), sp())?;
        let cur = b
            .emit_prim(tb, PrimOp::ArrayGet, &[tp[0], z0], f_int(), sp())?
            .1;
        let nxt = b
            .emit_apply(tb, ApplyTarget::Direct(up), &[wp[0], cur], &[f_int()], sp())?
            .1[0];
        let ngs = b
            .emit_prim(tb, PrimOp::ArraySet, &[tp[0], z0, nxt], f_arr(), sp())?
            .1;
        let cont = b.emit_prim(tb, PrimOp::Ne, &[nxt, cur], f_bool(), sp())?.1;
        b.set_region_results(tb, &[cont, ngs])?;
        let th_out = b.emit_theta(wb, tb, &[init_gs], &[f_arr()], sp())?.1[0];
        let z0_f = c_int(&mut b, wb, 0)?;
        let res_v = b
            .emit_prim(wb, PrimOp::ArrayGet, &[th_out, z0_f], f_int(), sp())?
            .1;
        b.set_region_results(wb, &[res_v])?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.converged_funcs, 0);
    }
    Ok(())
}

#[test]
fn loop_break_fixpoint_synthetic_variants_and_idempotence() -> TestRes {
    let cfg = ConvergeConfig::release();
    // Test swapped break branches (`(false, true)` + `Ne`), `Not(Ne)`, `Gamma(Eq, false, true)`,
    // and `ArrayMake` update inside `cont_br` to exercise all `analyze_loop_break` paths cleanly.
    for variant in 0..3u8 {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        let (_, wb, wp) = b.begin_function(
            interner.intern("loop_brk_var"),
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let init_gs = b
            .emit_prim(wb, PrimOp::ArrayMake, &[wp[1]], f_arr(), sp())?
            .1;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_arr())])?;
        let z0 = c_int(&mut b, tb, 0)?;
        let cur = b
            .emit_prim(tb, PrimOp::ArrayGet, &[tp[0], z0], f_int(), sp())?
            .1;
        let nxt = b
            .emit_apply(tb, ApplyTarget::Direct(up), &[wp[0], cur], &[f_int()], sp())?
            .1[0];
        let pred = match variant {
            0 => b.emit_prim(tb, PrimOp::Ne, &[nxt, cur], f_bool(), sp())?.1,
            1 => {
                let ne = b.emit_prim(tb, PrimOp::Ne, &[nxt, cur], f_bool(), sp())?.1;
                b.emit_prim(tb, PrimOp::Not, &[ne], f_bool(), sp())?.1
            }
            _ => {
                let eq = b.emit_prim(tb, PrimOp::Eq, &[nxt, cur], f_bool(), sp())?.1;
                let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let cf = c_bool(&mut b, bf, false)?;
                b.set_region_results(bf, &[cf])?;
                let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let ct = c_bool(&mut b, bt, true)?;
                b.set_region_results(bt, &[ct])?;
                b.emit_gamma(tb, eq, &[], &[bf, bt], &[f_bool()], sp())?.1[0]
            }
        };
        let (br_cont, bc_p) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_arr())])?;
        let ct = c_bool(&mut b, br_cont, true)?;
        let ngs = if variant == 0 {
            b.emit_prim(br_cont, PrimOp::ArrayMake, &[nxt], f_arr(), sp())?
                .1
        } else {
            let zc = c_int(&mut b, br_cont, 0)?;
            b.emit_prim(
                br_cont,
                PrimOp::ArraySet,
                &[bc_p[0], zc, nxt],
                f_arr(),
                sp(),
            )?
            .1
        };
        b.set_region_results(br_cont, &[ct, ngs])?;
        let (br_brk, bb_p) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_arr())])?;
        let cf = c_bool(&mut b, br_brk, false)?;
        b.set_region_results(br_brk, &[cf, bb_p[0]])?;
        let brs = if variant == 0 {
            [br_brk, br_cont]
        } else {
            [br_cont, br_brk]
        };
        let g_outs = b
            .emit_gamma(tb, pred, &[tp[0]], &brs, &[f_bool(), f_arr()], sp())?
            .1;
        b.set_region_results(tb, &[g_outs[0], g_outs[1]])?;
        let th_out = b.emit_theta(wb, tb, &[init_gs], &[f_arr()], sp())?.1[0];
        let z0_f = c_int(&mut b, wb, 0)?;
        let rv = b
            .emit_prim(wb, PrimOp::ArrayGet, &[th_out, z0_f], f_int(), sp())?
            .1;
        b.set_region_results(wb, &[rv])?;
        let res = converge_module(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.from_loop_break, 1, "variant={variant}");
        assert_eq!(res.cert.steps[0].kind, ConvergeKind::LoopBreakFixpoint);
        let again = converge_module(&res.module, &interner, &cfg)?;
        assert_eq!(again.stats.converged_funcs, 0);
    }
    Ok(())
}

#[test]
fn reject_dead_side_theta_self_call_and_unsound_array_record_ops() -> TestRes {
    let cfg = ConvergeConfig::release();
    // B1-1: Dead infinite side `Theta` inside `TailRecFixpoint` MUST be rejected!
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        let (wf, wb, wp) = b.begin_function(
            interner.intern("tail_dead_theta"),
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let z0 = c_int(&mut b, wb, 0)?;
        let (dead_tb, dead_tp) =
            b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let ctrue = c_bool(&mut b, dead_tb, true)?;
        b.set_region_results(dead_tb, &[ctrue, dead_tp[0]])?;
        let _ = b.emit_theta(wb, dead_tb, &[z0], &[f_int()], sp())?;
        let nxt = b
            .emit_apply(
                wb,
                ApplyTarget::Direct(up),
                &[wp[0], wp[1]],
                &[f_int()],
                sp(),
            )?
            .1[0];
        let eq = b
            .emit_prim(wb, PrimOp::Eq, &[nxt, wp[1]], f_bool(), sp())?
            .1;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let rc = b
            .emit_apply(b0, ApplyTarget::Direct(wf), &[wp[0], nxt], &[f_int()], sp())?
            .1[0];
        b.set_region_results(b0, &[rc])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b1, &[wp[1]])?;
        let go = b.emit_gamma(wb, eq, &[], &[b0, b1], &[f_int()], sp())?.1[0];
        b.set_region_results(wb, &[go])?;
        assert_eq!(
            converge_module(&b.finish(), &interner, &cfg)?
                .stats
                .converged_funcs,
            0
        );
    }

    // B1-2: Dead self-recursive `Apply(Direct(wf))` inside `LoopUntilFixpoint` MUST be rejected!
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        let (wf, wb, wp) = b.begin_function(
            interner.intern("loop_dead_self"),
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let _ = b.emit_apply(
            wb,
            ApplyTarget::Direct(wf),
            &[wp[0], wp[1]],
            &[f_int()],
            sp(),
        )?;
        let init_gs = b
            .emit_prim(wb, PrimOp::ArrayMake, &[wp[1]], f_arr(), sp())?
            .1;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_arr())])?;
        let z0 = c_int(&mut b, tb, 0)?;
        let cur = b
            .emit_prim(tb, PrimOp::ArrayGet, &[tp[0], z0], f_int(), sp())?
            .1;
        let nxt = b
            .emit_apply(tb, ApplyTarget::Direct(up), &[wp[0], cur], &[f_int()], sp())?
            .1[0];
        let ngs = b
            .emit_prim(tb, PrimOp::ArraySet, &[tp[0], z0, nxt], f_arr(), sp())?
            .1;
        let cont = b.emit_prim(tb, PrimOp::Ne, &[nxt, cur], f_bool(), sp())?.1;
        b.set_region_results(tb, &[cont, ngs])?;
        let th_out = b.emit_theta(wb, tb, &[init_gs], &[f_arr()], sp())?.1[0];
        let z0_f = c_int(&mut b, wb, 0)?;
        let rv = b
            .emit_prim(wb, PrimOp::ArrayGet, &[th_out, z0_f], f_int(), sp())?
            .1;
        b.set_region_results(wb, &[rv])?;
        assert_eq!(
            converge_module(&b.finish(), &interner, &cfg)?
                .stats
                .converged_funcs,
            0
        );
    }

    // B2-1..B2-5: Unsound array/record side operations inside `LoopUntilFixpoint` MUST reject:
    //   0: Gamma with mismatched branch lengths `[1, 2]` vs `[]`, then `arr[1]`
    //   1: Theta carried array initialized `[1, 2]` shrinking to `[]`, then `carried[1]`
    //   2: Out-of-bounds `ArraySet([], 99, 0)`
    //   3: `RecordGet(missing)` on `RecordMake(cur: x)`
    //   4: Positive control — sound Gamma `[1, 2]` vs `[3, 4]` with `arr[1]` MUST converge!
    for case in 0..5u8 {
        let mut interner = Interner::new();
        let cur_sym = interner.intern("cur");
        let missing_sym = interner.intern("missing");
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        let (_, wb, wp) = b.begin_function(
            interner.intern("loop_b2"),
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let c0 = c_int(&mut b, wb, 0)?;
        let c1 = c_int(&mut b, wb, 1)?;
        let cond = b.emit_prim(wb, PrimOp::Eq, &[wp[1], c0], f_bool(), sp())?.1;
        match case {
            0 | 4 => {
                let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let a0 = c_int(&mut b, b0, 1)?;
                let a1 = c_int(&mut b, b0, 2)?;
                let arr0 = b
                    .emit_prim(b0, PrimOp::ArrayMake, &[a0, a1], f_arr(), sp())?
                    .1;
                b.set_region_results(b0, &[arr0])?;
                let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let arr1 = if case == 0 {
                    b.emit_prim(b1, PrimOp::ArrayMake, &[], f_arr(), sp())?.1
                } else {
                    let b_0 = c_int(&mut b, b1, 3)?;
                    let b_1 = c_int(&mut b, b1, 4)?;
                    b.emit_prim(b1, PrimOp::ArrayMake, &[b_0, b_1], f_arr(), sp())?
                        .1
                };
                b.set_region_results(b1, &[arr1])?;
                let gm = b.emit_gamma(wb, cond, &[], &[b0, b1], &[f_arr()], sp())?.1[0];
                let _ = b.emit_prim(wb, PrimOp::ArrayGet, &[gm, c1], f_int(), sp())?;
            }
            2 => {
                let empty = b.emit_prim(wb, PrimOp::ArrayMake, &[], f_arr(), sp())?.1;
                let c99 = c_int(&mut b, wb, 99)?;
                let _ = b.emit_prim(wb, PrimOp::ArraySet, &[empty, c99, c0], f_arr(), sp())?;
            }
            3 => {
                let k = b
                    .emit_const(
                        wb,
                        ConstVal::Atom(cur_sym),
                        EdgeFact::typed(ZirType::Atom(Some(cur_sym))),
                        sp(),
                    )?
                    .1;
                let rec = b
                    .emit_prim(
                        wb,
                        PrimOp::RecordMake,
                        &[k, wp[1]],
                        EdgeFact::unknown(),
                        sp(),
                    )?
                    .1;
                let _ = b.emit_prim(wb, PrimOp::RecordGet(missing_sym), &[rec], f_int(), sp())?;
            }
            _ => {}
        }
        let init_gs = b
            .emit_prim(wb, PrimOp::ArrayMake, &[wp[1]], f_arr(), sp())?
            .1;
        let (th_in, tp_specs) = if case == 1 {
            let init_big = b
                .emit_prim(wb, PrimOp::ArrayMake, &[c0, c1], f_arr(), sp())?
                .1;
            (
                vec![init_gs, init_big],
                vec![ParamSpec::new(f_arr()), ParamSpec::new(f_arr())],
            )
        } else {
            (vec![init_gs], vec![ParamSpec::new(f_arr())])
        };
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &tp_specs)?;
        let z0 = c_int(&mut b, tb, 0)?;
        let cur = b
            .emit_prim(tb, PrimOp::ArrayGet, &[tp[0], z0], f_int(), sp())?
            .1;
        let nxt = b
            .emit_apply(tb, ApplyTarget::Direct(up), &[wp[0], cur], &[f_int()], sp())?
            .1[0];
        let ngs = b
            .emit_prim(tb, PrimOp::ArraySet, &[tp[0], z0, nxt], f_arr(), sp())?
            .1;
        let cont = b.emit_prim(tb, PrimOp::Ne, &[nxt, cur], f_bool(), sp())?.1;
        if case == 1 {
            let z1 = c_int(&mut b, tb, 1)?;
            let _ = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], z1], f_int(), sp())?;
            let shrunk = b.emit_prim(tb, PrimOp::ArrayMake, &[], f_arr(), sp())?.1;
            b.set_region_results(tb, &[cont, ngs, shrunk])?;
        } else {
            b.set_region_results(tb, &[cont, ngs])?;
        }
        let th_out_facts = vec![f_arr(); th_in.len()];
        let th_out = b.emit_theta(wb, tb, &th_in, &th_out_facts, sp())?.1[0];
        let z0_f = c_int(&mut b, wb, 0)?;
        let rv = b
            .emit_prim(wb, PrimOp::ArrayGet, &[th_out, z0_f], f_int(), sp())?
            .1;
        b.set_region_results(wb, &[rv])?;
        let want = usize::from(case == 4);
        assert_eq!(
            converge_module(&b.finish(), &interner, &cfg)?
                .stats
                .converged_funcs,
            want,
            "case={case} mismatch"
        );
    }

    // B2-6: Out-of-bounds `ArraySet([], 99, 0)` in `TailRecFixpoint` MUST be rejected!
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let up = add_guarded_up(&mut b, &mut interner, "outOfBounds", false)?;
        let (wf, wb, wp) = b.begin_function(
            interner.intern("tail_oob_set"),
            &[ParamSpec::new(f_arr()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let empty = b.emit_prim(wb, PrimOp::ArrayMake, &[], f_arr(), sp())?.1;
        let c99 = c_int(&mut b, wb, 99)?;
        let c0 = c_int(&mut b, wb, 0)?;
        let _ = b.emit_prim(wb, PrimOp::ArraySet, &[empty, c99, c0], f_arr(), sp())?;
        let nxt = b
            .emit_apply(
                wb,
                ApplyTarget::Direct(up),
                &[wp[0], wp[1]],
                &[f_int()],
                sp(),
            )?
            .1[0];
        let eq = b
            .emit_prim(wb, PrimOp::Eq, &[nxt, wp[1]], f_bool(), sp())?
            .1;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let rc = b
            .emit_apply(b0, ApplyTarget::Direct(wf), &[wp[0], nxt], &[f_int()], sp())?
            .1[0];
        b.set_region_results(b0, &[rc])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b1, &[wp[1]])?;
        let go = b.emit_gamma(wb, eq, &[], &[b0, b1], &[f_int()], sp())?.1[0];
        b.set_region_results(wb, &[go])?;
        assert_eq!(
            converge_module(&b.finish(), &interner, &cfg)?
                .stats
                .converged_funcs,
            0
        );
    }
    Ok(())
}
