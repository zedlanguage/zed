//! Control-flow ZIR unit tests for reverse-mode VJP & gradient (`zed-zir::ad_vjp`):
//! `Gamma`, `ElseHandle`, direct helpers, `Lambda` + `ApplyTarget::Indirect`
//! (capture-free, local diff captures, and escaping diff capture refusal),
//! `Theta` (`LinearTape`, `Checkpointed` with `max_slots = 1..=4`, discrete-only),
//! and `gradient_function` / `gradient_module` return checks.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, JvpMathCatalog, JvpMathOp, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, RegionKind, ValueId, VjpConfig, VjpError, VjpTapePolicy, ZirType,
    gradient_function, gradient_module, validate_module, vjp_function, vjp_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_interner() -> (Interner, SymId) {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    (interner, nd)
}

#[test]
fn gamma_and_else_handle_nested_vjp_and_gradient() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();
    let dz = interner.intern("divByZero");
    let mut mb = ModuleBuilder::new();
    let sym = interner.intern("ctrl_nested");
    let (fid, b, p) = mb.begin_function(
        sym,
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;

    // Gamma choosing branch 0 (x*x) or branch 1 (x*y)
    let g_specs = [
        ParamSpec::typed(None, ZirType::F64),
        ParamSpec::typed(None, ZirType::F64),
    ];
    let (b0, p0) = mb.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (_, sq) = mb.emit_prim(
        b0,
        PrimOp::Mul,
        &[p0[0], p0[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b0, &[sq])?;
    let (b1, p1) = mb.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (_, pr) = mb.emit_prim(
        b1,
        PrimOp::Mul,
        &[p1[0], p1[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b1, &[pr])?;
    let (_, g_outs) = mb.emit_gamma(
        b,
        p[0],
        &[p[1], p[2]],
        &[b0, b1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // ElseHandle wrapping division with named arm + default arm
    let e_specs = [
        ParamSpec::typed(None, ZirType::F64),
        ParamSpec::typed(None, ZirType::F64),
    ];
    let (eb, ep) = mb.create_region(RegionKind::ElseBody, &e_specs)?;
    let (_, q) = mb.emit_prim(
        eb,
        PrimOp::Div,
        &[ep[0], ep[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(eb, &[q])?;

    let h_specs = [
        ParamSpec::typed(None, ZirType::Atom(Some(dz))),
        ParamSpec::typed(None, ZirType::F64),
        ParamSpec::typed(None, ZirType::F64),
    ];
    let (eh, ehp) = mb.create_region(RegionKind::ElseHandler, &h_specs)?;
    let (_, h_sum) = mb.emit_prim(
        eh,
        PrimOp::Add,
        &[ehp[1], ehp[2]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(eh, &[h_sum])?;

    let d_specs = [
        ParamSpec::typed(None, ZirType::Atom(None)),
        ParamSpec::typed(None, ZirType::F64),
        ParamSpec::typed(None, ZirType::F64),
    ];
    let (ed, edp) = mb.create_region(RegionKind::ElseHandler, &d_specs)?;
    mb.set_region_results(ed, &[edp[1]])?;

    let (_, e_outs) = mb.emit_else_handle(
        b,
        eb,
        &[ElseArm {
            atom: dz,
            handler: eh,
        }],
        Some(ed),
        &[g_outs[0], p[2]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(b, &[e_outs[0]])?;
    mb.set_entry(fid);
    let m = mb.finish();

    let vjp_r = vjp_module(&m, &VjpConfig::strict_ieee(nd))?;
    validate_module(&vjp_r.module)?;
    assert!(vjp_r.stats.regions_transformed >= 6);

    let grad_r = gradient_module(&m, &VjpConfig::strict_ieee(nd))?;
    validate_module(&grad_r.module)?;
    Ok(())
}

#[test]
fn direct_helper_and_closures_local_vs_escaping_capture() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();

    // 1. Multi-function module: helper returns Tuple(F64, F64), root returns scalar F64 -> gradient_function succeeds!
    let mut mb = ModuleBuilder::new();
    let h_sym = interner.intern("pair_helper");
    let tup_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let (hf, hb, hp) = mb.begin_function(
        h_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    let (_, hs) = mb.emit_prim(
        hb,
        PrimOp::Add,
        &[hp[0], hp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, hm) = mb.emit_prim(
        hb,
        PrimOp::Mul,
        &[hp[0], hp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, ht) = mb.emit_prim(
        hb,
        PrimOp::TupleMake,
        &[hs, hm],
        EdgeFact::typed(tup_ty.clone()),
        sp,
    )?;
    mb.set_region_results(hb, &[ht])?;

    let r_sym = interner.intern("root_fn");
    let (rf, rb, rp) = mb.begin_function(
        r_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, h_out) = mb.emit_apply(
        rb,
        ApplyTarget::Direct(hf),
        &[rp[0], rp[1]],
        &[EdgeFact::typed(tup_ty)],
        sp,
    )?;
    let (_, t0) = mb.emit_prim(
        rb,
        PrimOp::TupleGet(0),
        &[h_out[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, t1) = mb.emit_prim(
        rb,
        PrimOp::TupleGet(1),
        &[h_out[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    // Local Lambda capturing differentiable rp[1]: |z| z * rp[1] + t0
    let (lb, lp) = mb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, lprod) = mb.emit_prim(
        lb,
        PrimOp::Mul,
        &[lp[0], lp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(lb, &[lprod])?;
    let lam_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (_, lam_v) = mb.emit_lambda(rb, lb, 1, 1, &[rp[1]], EdgeFact::typed(lam_ty), sp)?;
    let (_, app_out) = mb.emit_apply(
        rb,
        ApplyTarget::Indirect,
        &[lam_v, t1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, tot) = mb.emit_prim(
        rb,
        PrimOp::Add,
        &[app_out[0], t0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(rb, &[tot])?;
    mb.set_entry(rf);
    let m = mb.finish();

    let g = gradient_function(&m, rf, &VjpConfig::strict_ieee(nd))?;
    validate_module(&g.module)?;
    let v = vjp_module(&m, &VjpConfig::strict_ieee(nd))?;
    validate_module(&v.module)?;

    // 2. Capture-free escaping closure (returned directly) SUCCEEDS.
    let mut cf_mb = ModuleBuilder::new();
    let cf_sym = interner.intern("ret_cap_free");
    let fn_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (cff, cfb, _cfp) =
        cf_mb.begin_function(cf_sym, &[ParamSpec::typed(None, ZirType::Int)], true, sp)?;
    let (clb, clp) =
        cf_mb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    let (_, csq) = cf_mb.emit_prim(
        clb,
        PrimOp::Mul,
        &[clp[0], clp[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    cf_mb.set_region_results(clb, &[csq])?;
    let (_, clam) = cf_mb.emit_lambda(cfb, clb, 1, 1, &[], EdgeFact::typed(fn_ty.clone()), sp)?;
    cf_mb.set_region_results(cfb, &[clam])?;
    cf_mb.set_entry(cff);
    let cf_res = vjp_module(&cf_mb.finish(), &VjpConfig::strict_ieee(nd))?;
    validate_module(&cf_res.module)?;

    // 3. Escaping closure capturing a differentiable outer F64 FAILS CLOSED.
    let mut esc_mb = ModuleBuilder::new();
    let esc_sym = interner.intern("esc_diff_cap");
    let (ef, eb, ep) =
        esc_mb.begin_function(esc_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (elb, elp) = esc_mb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, esum) = esc_mb.emit_prim(
        elb,
        PrimOp::Add,
        &[elp[0], elp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    esc_mb.set_region_results(elb, &[esum])?;
    let (_, elam) =
        esc_mb.emit_lambda(eb, elb, 1, 1, &[ep[0]], EdgeFact::typed(fn_ty.clone()), sp)?;
    esc_mb.set_region_results(eb, &[elam])?;
    esc_mb.set_entry(ef);
    assert!(matches!(
        vjp_module(&esc_mb.finish(), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::EscapingDifferentiableCapture { .. })
    ));

    // 4. Escaping differentiable closure passed as an argument to another closure ALSO FAILS CLOSED.
    let mut esc2_mb = ModuleBuilder::new();
    let hof_ty = ZirType::Function {
        params: vec![fn_ty.clone()],
        results: vec![ZirType::F64],
    };
    let esc2_sym = interner.intern("esc_arg_cap");
    let (e2f, e2b, e2p) = esc2_mb.begin_function(
        esc2_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, hof_ty),
        ],
        true,
        sp,
    )?;
    let (e2lb, e2lp) = esc2_mb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, e2m) = esc2_mb.emit_prim(
        e2lb,
        PrimOp::Mul,
        &[e2lp[0], e2lp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    esc2_mb.set_region_results(e2lb, &[e2m])?;
    let (_, e2lam) = esc2_mb.emit_lambda(e2b, e2lb, 1, 1, &[e2p[0]], EdgeFact::typed(fn_ty), sp)?;
    let (_, e2out) = esc2_mb.emit_apply(
        e2b,
        ApplyTarget::Indirect,
        &[e2p[1], e2lam],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    esc2_mb.set_region_results(e2b, &[e2out[0]])?;
    esc2_mb.set_entry(e2f);
    assert!(matches!(
        vjp_module(&esc2_mb.finish(), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::EscapingDifferentiableCapture { .. })
    ));
    Ok(())
}

#[test]
fn theta_linear_checkpointed_discrete_and_rich_body() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let min_sym = interner.intern("min");
    let (min_f, min_b, min_p) = mb.begin_function(
        min_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    mb.set_region_results(min_b, &[min_p[0]])?;
    let mut cat = JvpMathCatalog::new();
    cat.register(JvpMathOp::Min, min_f);

    let h_sym = interner.intern("step_h");
    let (hf, hb, hp) =
        mb.begin_function(h_sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
    let (_, c05) = mb.emit_const(
        hb,
        ConstVal::F64(CanonF64::new(0.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, hp1) = mb.emit_prim(
        hb,
        PrimOp::Mul,
        &[hp[0], c05],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(hb, &[hp1])?;

    // Function containing BOTH a discrete-only Theta AND a differentiable Theta calling helper + min + Gamma.
    let f_sym = interner.intern("loop_rich");
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    // Discrete-only Theta: count down n -> 0
    let (db, dp) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, d1) = mb.emit_const(
        db,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, d0) = mb.emit_const(
        db,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, dn) = mb.emit_prim(
        db,
        PrimOp::Sub,
        &[dp[0], d1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, dc) = mb.emit_prim(
        db,
        PrimOp::Gt,
        &[dn, d0],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(db, &[dc, dn])?;
    let (_, _disc_out) = mb.emit_theta(b, db, &[p[1]], &[EdgeFact::typed(ZirType::Int)], sp)?;

    // Differentiable Theta: (i, acc) -> (i < n, i + 1, min(step_h(acc), acc) + acc)
    let tb_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::F64),
    ];
    let (tb, tp) = mb.create_region(RegionKind::ThetaBody, &tb_specs)?;
    let (_, h_out) = mb.emit_apply(
        tb,
        ApplyTarget::Direct(hf),
        &[tp[2]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, mn_out) = mb.emit_apply(
        tb,
        ApplyTarget::Direct(min_f),
        &[h_out[0], tp[2]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, next_a) = mb.emit_prim(
        tb,
        PrimOp::Add,
        &[mn_out[0], tp[2]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, k1) = mb.emit_const(
        tb,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, next_i) = mb.emit_prim(
        tb,
        PrimOp::Add,
        &[tp[0], k1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cont) = mb.emit_prim(
        tb,
        PrimOp::Lt,
        &[next_i, tp[1]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(tb, &[cont, next_i, tp[1], next_a])?;

    let (_, z0) = mb.emit_const(
        b,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, th_outs) = mb.emit_theta(
        b,
        tb,
        &[z0, p[1], p[0]],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::F64),
        ],
        sp,
    )?;
    mb.set_region_results(b, &[th_outs[2]])?;
    mb.set_entry(fid);
    let m = mb.finish();

    let lin = vjp_function(&m, fid, &VjpConfig::strict_ieee(nd).with_math(cat.clone()))?;
    validate_module(&lin.module)?;
    assert_eq!(lin.stats.theta_loops_linear, 1);
    assert_eq!(lin.stats.theta_loops_checkpointed, 0);

    for slots in [1, 2, 3, 4] {
        let ck_cfg = VjpConfig::strict_ieee(nd)
            .with_math(cat.clone())
            .with_tape_policy(VjpTapePolicy::Checkpointed {
                max_slots: slots,
                step_hint: Some(10),
            });
        let ck = gradient_function(&m, fid, &ck_cfg)?;
        validate_module(&ck.module)?;
        assert_eq!(ck.stats.theta_loops_checkpointed, 1);
    }
    Ok(())
}

#[test]
fn gradient_rejects_non_scalar_returns_and_supports_zero_arg() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();

    // 1. Int return -> NonScalarGradientReturn
    let mut mb_i = ModuleBuilder::new();
    let (fi, bi, pi) = mb_i.begin_function(
        interner.intern("ret_int"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    mb_i.set_region_results(bi, &[pi[0]])?;
    mb_i.set_entry(fi);
    assert!(matches!(
        gradient_module(&mb_i.finish(), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::NonScalarGradientReturn {
            ty: ZirType::Int,
            ..
        })
    ));

    // 2. Empty (Unit) return -> NonScalarGradientReturn
    let mut mb_u = ModuleBuilder::new();
    let (fu, _bu, _pu) = mb_u.begin_function(interner.intern("ret_empty"), &[], true, sp)?;
    mb_u.set_entry(fu);
    assert!(matches!(
        gradient_function(&mb_u.finish(), fu, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::NonScalarGradientReturn {
            ty: ZirType::Unit,
            ..
        })
    ));

    // 3. Multi-value return -> NonScalarGradientReturn(Tuple)
    let mut mb_m = ModuleBuilder::new();
    let (fm, bm, pm) = mb_m.begin_function(
        interner.intern("ret_many"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    mb_m.set_region_results(bm, &[pm[0], pm[0]])?;
    mb_m.set_entry(fm);
    assert!(matches!(
        gradient_module(&mb_m.finish(), &VjpConfig::strict_ieee(nd)),
        Err(VjpError::NonScalarGradientReturn {
            ty: ZirType::Tuple(_),
            ..
        })
    ));

    // 4. Zero-parameter scalar return -> gradient returns Unit cleanly.
    let mut mb_z = ModuleBuilder::new();
    let (fz, bz, _) = mb_z.begin_function(interner.intern("const_scalar"), &[], true, sp)?;
    let (_, c1) = mb_z.emit_const(
        bz,
        ConstVal::F64(CanonF64::new(7.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb_z.set_region_results(bz, &[c1])?;
    mb_z.set_entry(fz);
    let gz = gradient_module(&mb_z.finish(), &VjpConfig::strict_ieee(nd))?;
    validate_module(&gz.module)?;
    // Multi-value vjp_module (no entry set) also succeeds cleanly.
    let mut mb_mv = ModuleBuilder::new();
    let (_, bmv, pmv) = mb_mv.begin_function(
        interner.intern("multi_vjp"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    mb_mv.set_region_results(bmv, &[pmv[0], pmv[0]])?;
    let mv_res = vjp_module(&mb_mv.finish(), &VjpConfig::strict_ieee(nd))?;
    validate_module(&mv_res.module)?;
    Ok(())
}

fn prim_ty(
    mb: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ty: ZirType,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb.emit_prim(r, op, ins, EdgeFact::typed(ty), sp)?.1)
}

#[test]
fn r2_lift_outer_theta_step_and_math_edge_coverage() -> TestRes {
    let (mut interner, nd) = mk_interner();
    let sp = Span::synthetic();
    let dz = interner.intern("divByZero");
    let io = interner.intern("io");
    let kx = interner.intern("x");
    let cfg = VjpConfig::strict_ieee(nd);

    // 1. Nested 2-level lexical outer ref + LoadParam + ElseHandle default_arm + Return + entry=None + unused helper
    let mut mb = ModuleBuilder::new();
    let (_, db, dp) = mb.begin_function(
        interner.intern("unused_h"),
        &[ParamSpec::typed(None, ZirType::F64)],
        false,
        sp,
    )?;
    mb.set_region_results(db, &[dp[0]])?;
    let (fid, b, p) = mb.begin_function(
        interner.intern("lex_deep"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let (_, lp0) = mb.emit_load_param(b, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let (ig0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(ig0, &[lp0])?;
    let (ig1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(ig1, &[p[1]])?;
    let (og0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, igo) = mb.emit_gamma(
        og0,
        p[2],
        &[],
        &[ig0, ig1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(og0, &[igo[0]])?;
    let (og1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(og1, &[p[1]])?;
    let (_, ogo) = mb.emit_gamma(
        b,
        p[2],
        &[],
        &[og0, og1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    mb.set_region_results(eb, &[ogo[0]])?;
    let (eh, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(Some(dz)))],
    )?;
    mb.set_region_results(eh, &[p[0]])?;
    let (ed, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(None))],
    )?;
    mb.set_region_results(ed, &[p[1]])?;
    let (_, eo) = mb.emit_else_handle(
        b,
        eb,
        &[ElseArm {
            atom: dz,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(b, &[eo[0]])?;
    mb.emit_return(b, &[eo[0]], sp)?;
    let m_lex = mb.finish();
    let res_lex = vjp_function(&m_lex, fid, &cfg)?;
    validate_module(&res_lex.module)?;
    assert!(res_lex.cotangent_type_of(p[0]).is_some());

    // 2. PortCall inside a module requiring lexical outer lifting => ImpurePortCall
    let mut pb = ModuleBuilder::new();
    let (_, pbr, pp) = pb.begin_function(
        interner.intern("lex_port"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::State(io)),
        ],
        true,
        sp,
    )?;
    let (pg0, _) = pb.create_region(RegionKind::GammaBranch, &[])?;
    pb.set_region_results(pg0, &[pp[0]])?;
    let (pg1, _) = pb.create_region(RegionKind::GammaBranch, &[])?;
    pb.set_region_results(pg1, &[pp[0]])?;
    let (_, pgo) = pb.emit_gamma(
        pbr,
        pp[1],
        &[],
        &[pg0, pg1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, po) = pb.emit_port_call(
        pbr,
        io,
        PortOp::Read,
        &[pp[2]],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::State(io)),
        ],
        sp,
    )?;
    let psum = prim_ty(
        &mut pb,
        pbr,
        PrimOp::Add,
        &[pgo[0], po[0]],
        ZirType::F64,
        sp,
    )?;
    pb.set_region_results(pbr, &[psum, po[1]])?;
    assert!(matches!(
        vjp_module(&pb.finish(), &cfg),
        Err(VjpError::ImpurePortCall { .. })
    ));

    // 3. Checkpointed Theta with Tuple/Record/Array state + nested Gamma containing Lambda (no Function in state)
    let mut tb = ModuleBuilder::new();
    let tup_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let rec_ty = ZirType::Record(vec![(kx, ZirType::F64)]);
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));
    let fn_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (tf, tr, tp0) = tb.begin_function(
        interner.intern("ckpt_nested_lam"),
        &[
            ParamSpec::typed(None, tup_ty.clone()),
            ParamSpec::typed(None, rec_ty.clone()),
            ParamSpec::typed(None, arr_ty.clone()),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let (_, z0) = tb.emit_const(
        tr,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (thb, thp) = tb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, tup_ty.clone()),
            ParamSpec::typed(None, rec_ty.clone()),
            ParamSpec::typed(None, arr_ty.clone()),
            ParamSpec::typed(None, ZirType::Bool),
        ],
    )?;
    let (_, k1) = tb.emit_const(
        thb,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let ni = prim_ty(&mut tb, thb, PrimOp::Add, &[thp[0], k1], ZirType::Int, sp)?;
    let cont = prim_ty(&mut tb, thb, PrimOp::Lt, &[ni, k1], ZirType::Bool, sp)?;
    let x0 = prim_ty(
        &mut tb,
        thb,
        PrimOp::TupleGet(0),
        &[thp[1]],
        ZirType::F64,
        sp,
    )?;
    let (gf, gfp) = tb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    tb.set_region_results(gf, &[gfp[0]])?;
    let (gt, gtp) = tb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (lb, lp) = tb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    let lsq = prim_ty(&mut tb, lb, PrimOp::Mul, &[lp[0], lp[0]], ZirType::F64, sp)?;
    tb.set_region_results(lb, &[lsq])?;
    let (_, lam) = tb.emit_lambda(gt, lb, 1, 1, &[], EdgeFact::typed(fn_ty), sp)?;
    let (_, lo) = tb.emit_apply(
        gt,
        ApplyTarget::Indirect,
        &[lam, gtp[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    tb.set_region_results(gt, &[lo[0]])?;
    let (_, go) = tb.emit_gamma(
        thb,
        thp[4],
        &[x0],
        &[gf, gt],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let ntup = prim_ty(
        &mut tb,
        thb,
        PrimOp::TupleMake,
        &[go[0], go[0]],
        tup_ty.clone(),
        sp,
    )?;
    tb.set_region_results(thb, &[cont, ni, ntup, thp[2], thp[3], thp[4]])?;
    let (_, tho) = tb.emit_theta(
        tr,
        thb,
        &[z0, tp0[0], tp0[1], tp0[2], tp0[3]],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(tup_ty),
            EdgeFact::typed(rec_ty),
            EdgeFact::typed(arr_ty),
            EdgeFact::typed(ZirType::Bool),
        ],
        sp,
    )?;
    let out_f = prim_ty(
        &mut tb,
        tr,
        PrimOp::TupleGet(0),
        &[tho[1]],
        ZirType::F64,
        sp,
    )?;
    tb.set_region_results(tr, &[out_f])?;
    tb.set_entry(tf);
    let ck_cfg = cfg.clone().with_tape_policy(VjpTapePolicy::Checkpointed {
        max_slots: 2,
        step_hint: None,
    });
    validate_module(&gradient_function(&tb.finish(), tf, &ck_cfg)?.module)?;

    // 4. Math call arity mismatch inside emit_math_primal_call
    let mut mc = ModuleBuilder::new();
    let (bs, bsb, bsp) = mc.begin_function(
        interner.intern("bad_sin2"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    mc.set_region_results(bsb, &[bsp[0]])?;
    let (cf, cr, cp) = mc.begin_function(
        interner.intern("call_bad_sin"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    let (_, co) = mc.emit_apply(
        cr,
        ApplyTarget::Direct(bs),
        &[cp[0], cp[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mc.set_region_results(cr, &[co[0]])?;
    let mut cat2 = JvpMathCatalog::new();
    cat2.register(JvpMathOp::Sin, bs);
    assert!(matches!(
        vjp_function(&mc.finish(), cf, &cfg.with_math(cat2)),
        Err(VjpError::MalformedOperand { .. })
    ));
    Ok(())
}
