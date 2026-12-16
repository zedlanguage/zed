//! Reverse-mode VJP/gradient edge-case, verbatim checkpoint
//! cloning, `#reals` zero-cotangent elision, exact `Rat` kink/minmax, math
//! wrapper, and typed refusal tests (`R6-02b/rev-vjp`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, JvpError, JvpKinkPolicy, JvpMathCatalog,
    JvpMathOp, ModuleBuilder, NodeId, ParamSpec, PortOp, PrimOp, Purity, RegionKind, ValueId,
    VjpConfig, VjpError, VjpTapePolicy, ZirError, ZirType, gradient_function, gradient_module,
    validate_module, vjp_function, vjp_module,
};

type Res = Result<(), Box<dyn Error>>;

fn prim(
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
fn vjp_config_errors_jvp_error_conversions_and_gradient_return_guards() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let f_sym = interner.intern("f");
    let port_sym = interner.intern("io");

    // 1. Minimal valid module (no entry set)
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) =
        mb.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, lp) = mb.emit_load_param(b, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let sq = prim(&mut mb, b, PrimOp::Mul, &[lp, p[0]], ZirType::F64, sp)?;
    mb.set_region_results(b, &[sq])?;
    let m_no_entry = mb.finish();

    let cfg = VjpConfig::reals(nd).with_tape_budget_bytes(16_384);
    assert_eq!(cfg.tape_budget_bytes, 16_384);
    let r_vjp = vjp_module(&m_no_entry, &cfg)?;
    validate_module(&r_vjp.module)?;
    assert!(r_vjp.vjp_func_of(fid).is_some());
    assert!(r_vjp.primal_of(sq).is_some());
    assert_eq!(r_vjp.cotangent_type_of(sq), Some(&ZirType::F64));

    let r_grad = gradient_module(&m_no_entry, &cfg)?;
    validate_module(&r_grad.module)?;
    assert!(r_grad.vjp_func_of(fid).is_some());

    // 2. Out-of-bounds root & InvalidCheckpointBudget(0)
    assert!(matches!(
        vjp_function(&m_no_entry, FuncId(99), &cfg),
        Err(VjpError::UnknownRootFunc {
            func: FuncId(99),
            ..
        })
    ));
    assert!(matches!(
        gradient_function(&m_no_entry, FuncId(99), &cfg),
        Err(VjpError::UnknownRootFunc {
            func: FuncId(99),
            ..
        })
    ));
    let bad_ckpt = cfg.clone().with_tape_policy(VjpTapePolicy::Checkpointed {
        max_slots: 0,
        step_hint: None,
    });
    assert!(matches!(
        vjp_module(&m_no_entry, &bad_ckpt),
        Err(VjpError::InvalidCheckpointBudget { max_slots: 0 })
    ));

    // 3. Gradient return guards: empty [] -> Unit and multi-return [a, b] -> Tuple
    let mut mb_u = ModuleBuilder::new();
    let (fu, bu, _) = mb_u.begin_function(f_sym, &[], true, sp)?;
    mb_u.set_region_results(bu, &[])?;
    mb_u.set_entry(fu);
    assert!(matches!(
        gradient_function(&mb_u.finish(), fu, &cfg),
        Err(VjpError::NonScalarGradientReturn {
            ty: ZirType::Unit,
            ..
        })
    ));

    let mut mb_m = ModuleBuilder::new();
    let (fm, bm, pm) =
        mb_m.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    mb_m.set_region_results(bm, &[pm[0], pm[0]])?;
    mb_m.set_entry(fm);
    assert!(matches!(
        gradient_function(&mb_m.finish(), fm, &cfg),
        Err(VjpError::NonScalarGradientReturn {
            ty: ZirType::Tuple(_),
            ..
        })
    ));

    // 4. All 8 JvpError -> VjpError conversions + Display formatting
    let errs: [VjpError; 8] = [
        JvpError::InvalidZir(ZirError::EmptyGraph).into(),
        JvpError::UnknownRootFunc {
            func: FuncId(7),
            count: 1,
        }
        .into(),
        JvpError::ImpurePortCall {
            node: NodeId(0),
            port: port_sym,
            op: PortOp::Read,
        }
        .into(),
        JvpError::StateTokenNotDifferentiable {
            value: ValueId(0),
            port: port_sym,
        }
        .into(),
        JvpError::ImpureNode {
            node: NodeId(0),
            purity: Purity::Impure,
        }
        .into(),
        JvpError::UnsupportedPrimOp {
            node: NodeId(0),
            op: PrimOp::SetLen,
        }
        .into(),
        JvpError::MissingMathCallee {
            op: JvpMathOp::Cos,
            node: NodeId(0),
        }
        .into(),
        JvpError::MalformedOperand {
            node: NodeId(0),
            reason: "bad",
        }
        .into(),
    ];
    for e in &errs {
        assert!(!e.to_string().is_empty());
    }
    Ok(())
}

#[test]
fn checkpointed_theta_verbatim_cloning_all_control_flow_and_lambda_escape() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let dz = interner.intern("divByZero");
    let min_sym = interner.intern("min");
    let max_sym = interner.intern("max");
    let helper_sym = interner.intern("rich_helper");
    let main_sym = interner.intern("ckpt_main");

    let mut mb = ModuleBuilder::new();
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
    let (max_f, max_b, max_p) = mb.begin_function(
        max_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    mb.set_region_results(max_b, &[max_p[0]])?;

    // Helper using LoadParam, Gamma, nested Theta, Lambda+Indirect, ElseHandle(arm + default), min/max, Return
    let (hf, hb, hp) = mb.begin_function(
        helper_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        false,
        sp,
    )?;
    let (_, lp0) = mb.emit_load_param(hb, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let (_, c2) = mb.emit_const(
        hb,
        ConstVal::F64(CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, mn) = mb.emit_apply(
        hb,
        ApplyTarget::Direct(min_f),
        &[lp0, c2],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, mx) = mb.emit_apply(
        hb,
        ApplyTarget::Direct(max_f),
        &[mn[0], c2],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    // Gamma inside helper (with Pow inside branch to hit Pow primal capture!)
    let (gb0, gp0) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, cp2) = mb.emit_const(
        gb0,
        ConstVal::F64(CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let pw = prim(&mut mb, gb0, PrimOp::Pow, &[gp0[0], cp2], ZirType::F64, sp)?;
    mb.set_region_results(gb0, &[pw])?;
    let (gb1, gp1) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let g1_add = prim(
        &mut mb,
        gb1,
        PrimOp::Add,
        &[gp1[0], gp1[0]],
        ZirType::F64,
        sp,
    )?;
    mb.set_region_results(gb1, &[g1_add])?;
    let (_, go) = mb.emit_gamma(
        hb,
        hp[1],
        &[mx[0]],
        &[gb0, gb1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // Nested discrete Theta inside helper
    let (itb, itp) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, cf_b) = mb.emit_const(
        itb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(itb, &[cf_b, itp[0]])?;
    let (_, z0) = mb.emit_const(
        hb,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let _ = mb.emit_theta(hb, itb, &[z0], &[EdgeFact::typed(ZirType::Int)], sp)?;

    // Local capturing Lambda + Indirect apply inside helper
    let (lb, lp) = mb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let lm = prim(&mut mb, lb, PrimOp::Mul, &[lp[0], lp[1]], ZirType::F64, sp)?;
    mb.set_region_results(lb, &[lm])?;
    let lam_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (_, lam_v) = mb.emit_lambda(hb, lb, 1, 1, &[go[0]], EdgeFact::typed(lam_ty), sp)?;
    let (_, lo) = mb.emit_apply(
        hb,
        ApplyTarget::Indirect,
        &[lam_v, go[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // ElseHandle with arm + default_arm inside helper
    let (eb, ep) = mb.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    mb.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(dz))),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    mb.set_region_results(eh, &[ehp[1]])?;
    let (ed, edp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(None)),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    mb.set_region_results(ed, &[edp[1]])?;
    let (_, eo) = mb.emit_else_handle(
        hb,
        eb,
        &[ElseArm {
            atom: dz,
            handler: eh,
        }],
        Some(ed),
        &[lo[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(hb, &[eo[0]])?;
    mb.emit_return(hb, &[eo[0]], sp)?;

    // Outer Theta calling rich_helper, plus a Return node inside ThetaBody
    let (mf, mbody, mp) = mb.begin_function(
        main_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
    )?;
    let (_, ho) = mb.emit_apply(
        tb,
        ApplyTarget::Direct(hf),
        &[tp[0], tp[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, cont) = mb.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(tb, &[cont, ho[0], tp[1]])?;
    mb.emit_return(tb, &[cont, ho[0], tp[1]], sp)?;
    let (_, tho) = mb.emit_theta(
        mbody,
        tb,
        &[mp[0], mp[1]],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::Bool),
        ],
        sp,
    )?;
    mb.set_region_results(mbody, &[tho[0]])?;
    mb.set_entry(mf);
    let m = mb.finish();

    let mut cat = JvpMathCatalog::new();
    cat.register(JvpMathOp::Min, min_f);
    cat.register(JvpMathOp::Max, max_f);
    let ck_cfg =
        VjpConfig::strict_ieee(nd)
            .with_math(cat)
            .with_tape_policy(VjpTapePolicy::Checkpointed {
                max_slots: 2,
                step_hint: Some(4),
            });
    let res = vjp_function(&m, mf, &ck_cfg)?;
    validate_module(&res.module)?;
    assert_eq!(res.stats.theta_loops_checkpointed, 1);

    // Escaping lambda passed as argument to another Indirect apply -> EscapingDifferentiableCapture
    let mut emb = ModuleBuilder::new();
    let esc_sym = interner.intern("esc_arg");
    let fn_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let hof_ty = ZirType::Function {
        params: vec![fn_ty.clone()],
        results: vec![ZirType::F64],
    };
    let (ef, ebody, ep2) = emb.begin_function(
        esc_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, hof_ty),
        ],
        true,
        sp,
    )?;
    let (elb, elp) = emb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let esum = prim(
        &mut emb,
        elb,
        PrimOp::Add,
        &[elp[0], elp[1]],
        ZirType::F64,
        sp,
    )?;
    emb.set_region_results(elb, &[esum])?;
    let (_, elam) = emb.emit_lambda(ebody, elb, 1, 1, &[ep2[0]], EdgeFact::typed(fn_ty), sp)?;
    let (_, eout) = emb.emit_apply(
        ebody,
        ApplyTarget::Indirect,
        &[ep2[1], elam],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    emb.set_region_results(ebody, &[eout[0]])?;
    emb.set_entry(ef);
    assert!(matches!(
        vjp_function(&emb.finish(), ef, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::EscapingDifferentiableCapture { .. })
    ));
    Ok(())
}

#[test]
fn reals_zero_elision_rat_kinks_math_wrappers_and_malformed_refusals() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let kx = interner.intern("x");
    let ki = interner.intern("i");
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::F64]);
    let rec_ty = ZirType::Record(vec![(ki, ZirType::Int), (kx, ZirType::F64)]);

    // 1. #reals zero-cotangent elision on ALL dead prim/array/tuple/record/math ops + live mixed agg
    let mut mb = ModuleBuilder::new();
    let exp_sym = interner.intern("exp");
    let (exp_f, exp_b, exp_p) =
        mb.begin_function(exp_sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
    mb.set_region_results(exp_b, &[exp_p[0]])?;
    let mut cat = JvpMathCatalog::new();
    cat.register(JvpMathOp::Exp, exp_f);

    let f_sym = interner.intern("zero_and_mixed");
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, arr_ty.clone()),
            ParamSpec::typed(None, ZirType::Atom(Some(kx))),
        ],
        true,
        sp,
    )?;
    let (_, i0) = mb.emit_const(
        b,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i1) = mb.emit_const(
        b,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cki) = mb.emit_const(
        b,
        ConstVal::Atom(ki),
        EdgeFact::typed(ZirType::Atom(Some(ki))),
        sp,
    )?;
    // Dead intermediates (zero cotangent in #reals!)
    let d_neg = prim(&mut mb, b, PrimOp::Neg, &[p[0]], ZirType::F64, sp)?;
    let d_add = prim(&mut mb, b, PrimOp::Add, &[d_neg, p[0]], ZirType::F64, sp)?;
    let d_sub = prim(&mut mb, b, PrimOp::Sub, &[d_add, p[0]], ZirType::F64, sp)?;
    let d_mul = prim(&mut mb, b, PrimOp::Mul, &[d_sub, p[0]], ZirType::F64, sp)?;
    let d_div = prim(&mut mb, b, PrimOp::Div, &[d_mul, p[0]], ZirType::F64, sp)?;
    let _ = mb.emit_apply(
        b,
        ApplyTarget::Direct(exp_f),
        &[d_div],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let d_tup = prim(
        &mut mb,
        b,
        PrimOp::TupleMake,
        &[p[1], p[0]],
        tup_ty.clone(),
        sp,
    )?;
    let _ = prim(&mut mb, b, PrimOp::TupleGet(1), &[d_tup], ZirType::F64, sp)?;
    let d_rec = prim(
        &mut mb,
        b,
        PrimOp::RecordMake,
        &[cki, p[1], p[3], p[0]],
        rec_ty.clone(),
        sp,
    )?;
    let d_rw = prim(
        &mut mb,
        b,
        PrimOp::RecordWith(kx),
        &[d_rec, p[0]],
        rec_ty.clone(),
        sp,
    )?;
    let _ = prim(&mut mb, b, PrimOp::RecordGet(kx), &[d_rw], ZirType::F64, sp)?;
    let d_amk = prim(&mut mb, b, PrimOp::ArrayMake, &[p[0]], arr_ty.clone(), sp)?;
    let _ = prim(&mut mb, b, PrimOp::ArrayGet, &[d_amk, i0], ZirType::F64, sp)?;
    let d_aset = prim(
        &mut mb,
        b,
        PrimOp::ArraySet,
        &[p[2], i0, p[0]],
        arr_ty.clone(),
        sp,
    )?;
    let d_apush = prim(
        &mut mb,
        b,
        PrimOp::ArrayPush,
        &[d_aset, p[0]],
        arr_ty.clone(),
        sp,
    )?;
    let pop_ty = ZirType::Tuple(vec![arr_ty.clone(), ZirType::F64]);
    let _ = prim(&mut mb, b, PrimOp::ArrayPop, &[d_apush], pop_ty, sp)?;
    let d_acat = prim(
        &mut mb,
        b,
        PrimOp::ArrayConcat,
        &[p[2], d_amk],
        arr_ty.clone(),
        sp,
    )?;
    let _ = prim(
        &mut mb,
        b,
        PrimOp::ArraySlice,
        &[d_acat, i0, i1],
        arr_ty.clone(),
        sp,
    )?;
    // Discrete ops + live mixed non-diff/diff Tuple, Record (with param key p[3]!), ArrayMake
    let _ = prim(&mut mb, b, PrimOp::Mod, &[p[1], i1], ZirType::Int, sp)?;
    let l_tup = prim(&mut mb, b, PrimOp::TupleMake, &[p[1], p[0]], tup_ty, sp)?;
    let l_tf = prim(&mut mb, b, PrimOp::TupleGet(1), &[l_tup], ZirType::F64, sp)?;
    let l_rec = prim(
        &mut mb,
        b,
        PrimOp::RecordMake,
        &[cki, p[1], p[3], l_tf],
        rec_ty.clone(),
        sp,
    )?;
    let kextra = interner.intern("extra");
    let l_rec2 = prim(
        &mut mb,
        b,
        PrimOp::RecordWith(kextra),
        &[l_rec, p[0]],
        rec_ty,
        sp,
    )?;
    let l_rf = prim(
        &mut mb,
        b,
        PrimOp::RecordGet(kx),
        &[l_rec2],
        ZirType::F64,
        sp,
    )?;
    let l_arr = prim(
        &mut mb,
        b,
        PrimOp::ArrayMake,
        &[p[1], l_rf],
        ZirType::Array(Box::new(ZirType::F64)),
        sp,
    )?;
    let out = prim(&mut mb, b, PrimOp::ArrayGet, &[l_arr, i1], ZirType::F64, sp)?;
    mb.set_region_results(b, &[out])?;
    mb.set_entry(fid);
    let r_elide = vjp_function(&mb.finish(), fid, &VjpConfig::reals(nd).with_math(cat))?;
    validate_module(&r_elide.module)?;
    assert!(r_elide.stats.zero_cotangents_elided >= 15);

    // 2. Rat Abs + Min + Max (non-float kink paths!) + all 9 standalone math VJP & gradient wrappers
    let mut rmb = ModuleBuilder::new();
    let r_min_s = interner.intern("rmin");
    let r_max_s = interner.intern("rmax");
    let (rmin_f, rmin_b, rmin_p) = rmb.begin_function(
        r_min_s,
        &[
            ParamSpec::typed(None, ZirType::Rat),
            ParamSpec::typed(None, ZirType::Rat),
        ],
        false,
        sp,
    )?;
    rmb.set_region_results(rmin_b, &[rmin_p[0]])?;
    let (rmax_f, rmax_b, rmax_p) = rmb.begin_function(
        r_max_s,
        &[
            ParamSpec::typed(None, ZirType::Rat),
            ParamSpec::typed(None, ZirType::Rat),
        ],
        false,
        sp,
    )?;
    rmb.set_region_results(rmax_b, &[rmax_p[0]])?;
    let (rf, rb, rp) = rmb.begin_function(
        interner.intern("rat_kink"),
        &[
            ParamSpec::typed(None, ZirType::Rat),
            ParamSpec::typed(None, ZirType::Rat),
        ],
        true,
        sp,
    )?;
    let (_, r1) = rmb.emit_const(
        rb,
        ConstVal::Rat(Rat::one()),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let ra = prim(&mut rmb, rb, PrimOp::Abs, &[rp[0]], ZirType::Rat, sp)?;
    let (_, rmn) = rmb.emit_apply(
        rb,
        ApplyTarget::Direct(rmin_f),
        &[ra, rp[1]],
        &[EdgeFact::typed(ZirType::Rat)],
        sp,
    )?;
    let (_, rmx) = rmb.emit_apply(
        rb,
        ApplyTarget::Direct(rmax_f),
        &[rmn[0], r1],
        &[EdgeFact::typed(ZirType::Rat)],
        sp,
    )?;
    rmb.set_region_results(rb, &[rmx[0]])?;
    rmb.set_entry(rf);
    let mut rcat = JvpMathCatalog::new();
    rcat.register(JvpMathOp::Min, rmin_f);
    rcat.register(JvpMathOp::Max, rmax_f);
    let r_rat = vjp_module(
        &rmb.finish(),
        &VjpConfig::strict_ieee(nd)
            .with_math(rcat)
            .with_kink_policy(JvpKinkPolicy::ZeroSubgradient),
    )?;
    validate_module(&r_rat.module)?;

    // All 9 standalone math ops as VJP + gradient wrappers
    let all_ops = [
        JvpMathOp::Sin,
        JvpMathOp::Cos,
        JvpMathOp::Tan,
        JvpMathOp::Exp,
        JvpMathOp::Log,
        JvpMathOp::Sqrt,
        JvpMathOp::Fma,
        JvpMathOp::Min,
        JvpMathOp::Max,
    ];
    let mut mmb = ModuleBuilder::new();
    let mut mcat = JvpMathCatalog::new();
    for op in all_ops {
        let s = interner.intern(op.canonical_name());
        let ps: Vec<ParamSpec> = (0..op.arity())
            .map(|_| ParamSpec::typed(None, ZirType::F64))
            .collect();
        let (mf, mb_r, mp) = mmb.begin_function(s, &ps, true, sp)?;
        mmb.set_region_results(mb_r, &[mp[0]])?;
        mcat.register(op, mf);
    }
    let m_math = mmb.finish();
    validate_module(
        &vjp_module(&m_math, &VjpConfig::strict_ieee(nd).with_math(mcat.clone()))?.module,
    )?;
    validate_module(
        &gradient_module(&m_math, &VjpConfig::strict_ieee(nd).with_math(mcat))?.module,
    )?;

    // 3. Refusals: ImpureNode, UnsupportedPrimOp, malformed RecordMake (odd / non-atom), discrete arith, MissingMathCallee, math arity mismatch
    let mut imb = ModuleBuilder::new();
    let (ifid, ib, ip) =
        imb.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let mut imp_ef = EdgeFact::typed(ZirType::F64);
    imp_ef.purity = Purity::Impure;
    let (_, iv) = imb.emit_prim(ib, PrimOp::Neg, &[ip[0]], imp_ef, sp)?;
    imb.set_region_results(ib, &[iv])?;
    assert!(matches!(
        vjp_function(&imb.finish(), ifid, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::ImpureNode { .. })
    ));

    let mut umb = ModuleBuilder::new();
    let (uf, ub, up) =
        umb.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let uv = prim(&mut umb, ub, PrimOp::SetLen, &[up[0]], ZirType::Int, sp)?;
    umb.set_region_results(ub, &[uv])?;
    assert!(matches!(
        vjp_function(&umb.finish(), uf, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::UnsupportedPrimOp {
            op: PrimOp::SetLen,
            ..
        })
    ));

    let mut r_odd = ModuleBuilder::new();
    let (ro_f, ro_b, ro_p) =
        r_odd.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let ro_v = prim(
        &mut r_odd,
        ro_b,
        PrimOp::RecordMake,
        &[ro_p[0]],
        ZirType::Record(vec![]),
        sp,
    )?;
    r_odd.set_region_results(ro_b, &[ro_v])?;
    assert!(matches!(
        vjp_function(&r_odd.finish(), ro_f, &VjpConfig::strict_ieee(nd)),
        Err(
            VjpError::InvalidZir(zed_zir::ZirError::ArityMismatch { .. })
                | VjpError::MalformedOperand { .. }
        )
    ));

    let mut r_nk = ModuleBuilder::new();
    let (rn_f, rn_b, rn_p) = r_nk.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let rn_v = prim(
        &mut r_nk,
        rn_b,
        PrimOp::RecordMake,
        &[rn_p[0], rn_p[1]],
        ZirType::Record(vec![(kx, ZirType::F64)]),
        sp,
    )?;
    r_nk.set_region_results(rn_b, &[rn_v])?;
    assert!(matches!(
        vjp_function(&r_nk.finish(), rn_f, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::MalformedOperand { .. })
    ));

    let mut d_ar = ModuleBuilder::new();
    let (da_f, da_b, da_p) = d_ar.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let da_v = prim(
        &mut d_ar,
        da_b,
        PrimOp::Add,
        &[da_p[0], da_p[1]],
        ZirType::F64,
        sp,
    )?;
    d_ar.set_region_results(da_b, &[da_v])?;
    assert!(matches!(
        vjp_function(&d_ar.finish(), da_f, &VjpConfig::strict_ieee(nd)),
        Err(VjpError::MalformedOperand { .. })
    ));

    // MissingMathCallee (Sin without Cos) + math arity mismatch
    let mut ms = ModuleBuilder::new();
    let (sin_f, sin_b, sin_p) = ms.begin_function(
        interner.intern("sin"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    ms.set_region_results(sin_b, &[sin_p[0]])?;
    let mut cat_sin = JvpMathCatalog::new();
    cat_sin.register(JvpMathOp::Sin, sin_f);
    assert!(matches!(
        vjp_module(&ms.finish(), &VjpConfig::strict_ieee(nd).with_math(cat_sin)),
        Err(VjpError::MissingMathCallee {
            op: JvpMathOp::Cos,
            ..
        })
    ));

    let mut ma = ModuleBuilder::new();
    let (bad_s, bad_b, bad_p) = ma.begin_function(
        interner.intern("bad_sin"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    ma.set_region_results(bad_b, &[bad_p[0]])?;
    let mut cat_bad = JvpMathCatalog::new();
    cat_bad.register(JvpMathOp::Sin, bad_s);
    assert!(matches!(
        vjp_module(&ma.finish(), &VjpConfig::strict_ieee(nd).with_math(cat_bad)),
        Err(VjpError::MalformedOperand { .. })
    ));
    Ok(())
}
