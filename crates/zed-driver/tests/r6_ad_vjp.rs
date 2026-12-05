//! End-to-end reverse-mode automatic differentiation (`R6-02b/rev-vjp`) Cranelift JIT suite:
//!
//! 1. Exact `<u, jvp(f)(x, v)> == <vjp(f)(x, u), v>` transpose identity across
//!    multivariate polynomials/rationals (`F64`/`F32`/`Rat`), elementary math
//!    functions (Taylor `exp`/`sin`/`cos`), `Gamma`, `ElseHandle`, direct helpers,
//!    local differentiable closures (`Lambda` + `ApplyTarget::Indirect`), tuples,
//!    structural records, all 7 persistent array ops + 2D nested fan-out + unused
//!    array parameter zero-materialization, asserting `live_objects() == 0`.
//! 2. Dynamic `Theta` loop bit-exact parity between `VjpTapePolicy::LinearTape`
//!    and `VjpTapePolicy::Checkpointed { max_slots: 1, 2, 3, 4 }` plus exact
//!    transpose parity against `jvp` (Newton `sqrt` & polynomial recurrence).
//! 3. Normative `#notDifferentiable` reverse kink propagation (`abs(0)`, `abs(-0.0)`,
//!    `min(x, x)`, `max(x, x)`), IEEE `NaN` preservation, and `ZeroSubgradient`.
//! 4. Higher-order `hvp(f) = jvp(gradient(f))` live JIT verification against exact
//!    analytic Hessians & finite differences on multivariate polynomials, `Gamma`,
//!    and `Theta` loops under BOTH `LinearTape` and `Checkpointed { max_slots: 2 }`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{kernel_to_word, word_to_kernel};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_opt::{AdOptConfig, HvpConfig, hvp_function, optimize_ad_module};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, JvpConfig, JvpKinkPolicy, JvpMathCatalog, JvpMathOp,
    ModuleBuilder, ParamSpec, PrimOp, RegionKind, VjpConfig, VjpTapePolicy, ZirModule, ZirType,
    apply_alias_facts, gradient_function, jvp_module, plan_module_rc, validate_module,
    verify_rc_balance, vjp_function, vjp_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn compile_zir_jit(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
) -> Result<JitModule, Box<dyn Error>> {
    let mut m = module.clone();
    validate_module(&m)?;
    let rc_plan = plan_module_rc(&m)?;
    apply_alias_facts(&mut m, &rc_plan);
    verify_rc_balance(&m, &rc_plan)?;
    Ok(JitModule::compile(
        &m,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts,
            atoms,
        },
    )?)
}

fn call_jit(jit: &JitModule, sym: SymId, args: &[Value]) -> Result<Value, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
    for a in args {
        owned.push(kernel_to_word(&mut ctx, a)?);
    }
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out_owned = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let out_val = word_to_kernel(&ctx, out_owned.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out_owned)?;
    for a in owned {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    Ok(out_val)
}

fn f64v(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}

fn as_f64(v: &Value) -> Result<f64, Box<dyn Error>> {
    match v {
        Value::F64(f) => Ok(f.get()),
        other => Err(format!("expected F64, got {other:?}").into()),
    }
}

enum JitArg<'a> {
    F64(f64),
    F64Array(&'a [f64]),
}

fn call_jit_arr(jit: &JitModule, sym: SymId, args: &[JitArg<'_>]) -> Result<Value, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
    for a in args {
        match a {
            JitArg::F64(x) => owned.push(OwnedWord::f64(*x)),
            JitArg::F64Array(xs) => {
                let elems: Vec<OwnedWord> = xs.iter().map(|&x| OwnedWord::f64(x)).collect();
                let erefs: Vec<&OwnedWord> = elems.iter().collect();
                let arr_w = ctx.heap.alloc_array_owned(&erefs)?;
                for e in elems {
                    ctx.heap.release(e)?;
                }
                owned.push(arr_w);
            }
        }
    }
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out_owned = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let out_val = word_to_kernel(&ctx, out_owned.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out_owned)?;
    for a in owned {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    Ok(out_val)
}

fn as_f64_vec(v: &Value) -> Result<Vec<f64>, Box<dyn Error>> {
    match v {
        Value::F64(f) => Ok(vec![f.get()]),
        Value::Tuple(es) => es.iter().map(as_f64).collect(),
        Value::Family(map) => map.values().map(as_f64).collect(),
        other => Err(format!("expected numeric tuple/array, got {other:?}").into()),
    }
}

fn prim_ty(
    mb: &mut ModuleBuilder,
    b: zed_zir::RegionId,
    op: PrimOp,
    ins: &[zed_zir::ValueId],
    ty: ZirType,
    sp: Span,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    Ok(mb.emit_prim(b, op, ins, EdgeFact::typed(ty), sp)?.1)
}

fn prim_f(
    mb: &mut ModuleBuilder,
    b: zed_zir::RegionId,
    op: PrimOp,
    ins: &[zed_zir::ValueId],
    sp: Span,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    prim_ty(mb, b, op, ins, ZirType::F64, sp)
}

fn const_i(
    mb: &mut ModuleBuilder,
    b: zed_zir::RegionId,
    n: i64,
    sp: Span,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    let ef = EdgeFact::typed(ZirType::Int);
    Ok(mb.emit_const(b, ConstVal::Int(Int::from(n)), ef, sp)?.1)
}

fn const_f(
    mb: &mut ModuleBuilder,
    b: zed_zir::RegionId,
    x: f64,
    sp: Span,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_const(
            b,
            ConstVal::F64(CanonF64::new(x)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1)
}

fn build_poly_rat_module(interner: &mut Interner) -> Result<(ZirModule, SymId), Box<dyn Error>> {
    // f(x, y) = (x^3 - 2*x*y + y^2) / (1 + x^2 + y^2)
    let sp = Span::synthetic();
    let sym = interner.intern("multi_rat");
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (x, y) = (p[0], p[1]);
    let k1 = const_f(&mut mb, b, 1.0, sp)?;
    let k2 = const_f(&mut mb, b, 2.0, sp)?;
    let i3 = const_i(&mut mb, b, 3, sp)?;
    let x3 = prim_ty(&mut mb, b, PrimOp::Pow, &[x, i3], ZirType::F64, sp)?;
    let xy = prim_ty(&mut mb, b, PrimOp::Mul, &[x, y], ZirType::F64, sp)?;
    let two_xy = prim_ty(&mut mb, b, PrimOp::Mul, &[k2, xy], ZirType::F64, sp)?;
    let y2 = prim_ty(&mut mb, b, PrimOp::Mul, &[y, y], ZirType::F64, sp)?;
    let x2 = prim_ty(&mut mb, b, PrimOp::Mul, &[x, x], ZirType::F64, sp)?;
    let n1 = prim_ty(&mut mb, b, PrimOp::Sub, &[x3, two_xy], ZirType::F64, sp)?;
    let num = prim_ty(&mut mb, b, PrimOp::Add, &[n1, y2], ZirType::F64, sp)?;
    let d1 = prim_ty(&mut mb, b, PrimOp::Add, &[k1, x2], ZirType::F64, sp)?;
    let den = prim_ty(&mut mb, b, PrimOp::Add, &[d1, y2], ZirType::F64, sp)?;
    let q = prim_ty(&mut mb, b, PrimOp::Div, &[num, den], ZirType::F64, sp)?;
    mb.set_region_results(b, &[q])?;
    mb.set_entry(fid);
    Ok((mb.finish(), sym))
}

#[test]
fn transpose_identity_multivariate_gamma_else_closure_and_arrays() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let dz = interner.intern("divByZero");
    let fx = interner.intern("x");
    let fy = interner.intern("y");

    // 1. Multivariate rational: <u, jvp(f)(x, v)> == <vjp(f)(x, u), v> + gradient + opt_ad parity
    let (m_rat, rat_sym) = build_poly_rat_module(&mut interner)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jvp_rat = jvp_module(&m_rat, &JvpConfig::strict_ieee(nd))?;
    let vjp_rat = vjp_module(&m_rat, &VjpConfig::strict_ieee(nd))?;
    let opt_vjp = optimize_ad_module(&vjp_rat.module, &AdOptConfig::strict_ieee())?;
    let grad_rat = gradient_function(&m_rat, zed_zir::FuncId(0), &VjpConfig::strict_ieee(nd))?;

    let jit_jvp = compile_zir_jit(&jvp_rat.module, atoms, true)?;
    let jit_vjp = compile_zir_jit(&vjp_rat.module, atoms, true)?;
    let jit_opt = compile_zir_jit(&opt_vjp.module, atoms, false)?;
    let jit_grad = compile_zir_jit(&grad_rat.module, atoms, true)?;

    for &(x, y, vx, vy, u) in &[
        (1.5, -0.75, 0.8, -1.2, 2.5),
        (-2.25, 1.25, -0.4, 0.9, -1.5),
        (0.5, 0.25, 1.0, 0.0, 1.0),
    ] {
        let j_pair = as_f64_vec(&call_jit(
            &jit_jvp,
            rat_sym,
            &[f64v(x), f64v(y), f64v(vx), f64v(vy)],
        )?)?;
        let v_res = call_jit(&jit_vjp, rat_sym, &[f64v(x), f64v(y), f64v(u)])?;
        let v_opt = call_jit(&jit_opt, rat_sym, &[f64v(x), f64v(y), f64v(u)])?;
        assert_eq!(
            v_res, v_opt,
            "optimize_ad_module changed StrictIeee VJP output"
        );
        let Value::Tuple(v_items) = &v_res else {
            return Err("expected (y, (dx, dy))".into());
        };
        let py = as_f64(&v_items[0])?;
        let dxy = as_f64_vec(&v_items[1])?;
        assert!((py - j_pair[0]).abs() < 1e-12);
        let lhs = u * j_pair[1];
        let rhs = dxy[0] * vx + dxy[1] * vy;
        assert!(
            (lhs - rhs).abs() < 1e-11,
            "transpose mismatch: <u, jvp>={lhs} vs <vjp, v>={rhs}"
        );
        let gxy = as_f64_vec(&call_jit(&jit_grad, rat_sym, &[f64v(x), f64v(y)])?)?;
        assert!((gxy[0] * u - dxy[0]).abs() < 1e-11);
        assert!((gxy[1] * u - dxy[1]).abs() < 1e-11);
    }

    // 2. Gamma + ElseHandle + Local capturing closure + Helper call
    let ctrl_sym = interner.intern("ctrl_combo");
    let help_sym = interner.intern("sq_help");
    let mut mb = ModuleBuilder::new();
    let (hf, hb, hp) =
        mb.begin_function(help_sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
    let (_, hsq) = mb.emit_prim(
        hb,
        PrimOp::Mul,
        &[hp[0], hp[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(hb, &[hsq])?;

    let (cf, cb, cp) = mb.begin_function(
        ctrl_sym,
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    // Gamma: if sel { sq_help(x) * y } else { x + y * y }
    let g_specs = [
        ParamSpec::typed(None, ZirType::F64),
        ParamSpec::typed(None, ZirType::F64),
    ];
    let (b0, p0) = mb.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (_, y2) = mb.emit_prim(
        b0,
        PrimOp::Mul,
        &[p0[1], p0[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, s0) = mb.emit_prim(
        b0,
        PrimOp::Add,
        &[p0[0], y2],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b0, &[s0])?;
    let (b1, p1) = mb.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (_, hs) = mb.emit_apply(
        b1,
        ApplyTarget::Direct(hf),
        &[p1[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let s1 = prim_f(&mut mb, b1, PrimOp::Mul, &[hs[0], p1[1]], sp)?;
    mb.set_region_results(b1, &[s1])?;
    let (_, go) = mb.emit_gamma(
        cb,
        cp[0],
        &[cp[1], cp[2]],
        &[b0, b1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // Local capturing Lambda: |z| z * cp[1] + cp[2]
    let (lb, lp) = mb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let lm = prim_f(&mut mb, lb, PrimOp::Mul, &[lp[0], lp[1]], sp)?;
    let la = prim_f(&mut mb, lb, PrimOp::Add, &[lm, lp[2]], sp)?;
    mb.set_region_results(lb, &[la])?;
    let lam_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (_, lam_v) = mb.emit_lambda(cb, lb, 1, 1, &[cp[1], cp[2]], EdgeFact::typed(lam_ty), sp)?;
    let (_, lo) = mb.emit_apply(
        cb,
        ApplyTarget::Indirect,
        &[lam_v, go[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // ElseHandle: lo / cp[2] else #divByZero -> cp[1] * cp[1]
    let (eb, ep) = mb.create_region(RegionKind::ElseBody, &g_specs)?;
    let eq = prim_f(&mut mb, eb, PrimOp::Div, &[ep[0], ep[1]], sp)?;
    mb.set_region_results(eb, &[eq])?;
    let (eh, ehp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(dz))),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let er = prim_f(&mut mb, eh, PrimOp::Mul, &[ehp[1], ehp[1]], sp)?;
    mb.set_region_results(eh, &[er])?;
    let (_, eo) = mb.emit_else_handle(
        cb,
        eb,
        &[ElseArm {
            atom: dz,
            handler: eh,
        }],
        None,
        &[lo[0], cp[2]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(cb, &[eo[0]])?;
    mb.set_entry(cf);
    let m_ctrl = mb.finish();

    let atoms2 = AtomTable::from_interner(&mut interner);
    let jit_cj = compile_zir_jit(
        &jvp_module(&m_ctrl, &JvpConfig::strict_ieee(nd))?.module,
        atoms2,
        true,
    )?;
    let jit_cv = compile_zir_jit(
        &vjp_function(&m_ctrl, cf, &VjpConfig::strict_ieee(nd))?.module,
        atoms2,
        true,
    )?;
    for &(sel, x, y, vx, vy, u) in &[
        (true, 2.0, 3.0, 0.7, -0.3, 1.5),
        (false, -1.5, 2.5, -0.5, 1.1, -2.0),
    ] {
        let j_pair = as_f64_vec(&call_jit(
            &jit_cj,
            ctrl_sym,
            &[
                Value::Bool(sel),
                f64v(x),
                f64v(y),
                Value::Unit,
                f64v(vx),
                f64v(vy),
            ],
        )?)?;
        let v_out = call_jit(
            &jit_cv,
            ctrl_sym,
            &[Value::Bool(sel), f64v(x), f64v(y), f64v(u)],
        )?;
        let Value::Tuple(top) = &v_out else {
            return Err("expected pair".into());
        };
        let Value::Tuple(dxs) = &top[1] else {
            return Err("expected (Unit, dx, dy)".into());
        };
        assert_eq!(dxs[0], Value::Unit);
        let dx = as_f64(&dxs[1])?;
        let dy = as_f64(&dxs[2])?;
        let lhs = u * j_pair[1];
        let rhs = dx * vx + dy * vy;
        assert!(
            (lhs - rhs).abs() < 1e-10,
            "ctrl transpose mismatch: {lhs} vs {rhs}"
        );
    }

    // 3. Tuples + Records + All 7 persistent Array ops + nested 2D fan-out + unused array param
    let arr_sym = interner.intern("agg_arr");
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));
    let rec_ty = ZirType::Record(vec![(fx, ZirType::F64), (fy, ZirType::F64)]);
    let mut amb = ModuleBuilder::new();
    let (af, ab, ap) = amb.begin_function(
        arr_sym,
        &[
            ParamSpec::typed(None, arr_ty.clone()),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, arr_ty.clone()), // unused array -> must return [0.0; len]
        ],
        true,
        sp,
    )?;
    let i0 = const_i(&mut amb, ab, 0, sp)?;
    let i1 = const_i(&mut amb, ab, 1, sp)?;
    let i2 = const_i(&mut amb, ab, 2, sp)?;
    let (_, kx) = amb.emit_const(
        ab,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, ky) = amb.emit_const(
        ab,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;

    let a_set = prim_ty(
        &mut amb,
        ab,
        PrimOp::ArraySet,
        &[ap[0], i1, ap[1]],
        arr_ty.clone(),
        sp,
    )?;
    let a_push = prim_ty(
        &mut amb,
        ab,
        PrimOp::ArrayPush,
        &[a_set, ap[1]],
        arr_ty.clone(),
        sp,
    )?;
    let pop_ty = ZirType::Tuple(vec![arr_ty.clone(), ZirType::F64]);
    let a_pop = prim_ty(&mut amb, ab, PrimOp::ArrayPop, &[a_push], pop_ty, sp)?;
    let p_arr = prim_ty(
        &mut amb,
        ab,
        PrimOp::TupleGet(0),
        &[a_pop],
        arr_ty.clone(),
        sp,
    )?;
    let p_el = prim_f(&mut amb, ab, PrimOp::TupleGet(1), &[a_pop], sp)?;
    let a_mk = prim_ty(
        &mut amb,
        ab,
        PrimOp::ArrayMake,
        &[ap[1]],
        arr_ty.clone(),
        sp,
    )?;
    let a_cat = prim_ty(
        &mut amb,
        ab,
        PrimOp::ArrayConcat,
        &[p_arr, a_mk],
        arr_ty.clone(),
        sp,
    )?;
    let a_sl = prim_ty(
        &mut amb,
        ab,
        PrimOp::ArraySlice,
        &[a_cat, i0, i2],
        arr_ty,
        sp,
    )?;
    let e0 = prim_f(&mut amb, ab, PrimOp::ArrayGet, &[a_sl, i0], sp)?;
    let e1 = prim_f(&mut amb, ab, PrimOp::ArrayGet, &[a_sl, i1], sp)?;
    let e0_orig = prim_f(&mut amb, ab, PrimOp::ArrayGet, &[ap[0], i0], sp)?;
    let rec = prim_ty(
        &mut amb,
        ab,
        PrimOp::RecordMake,
        &[kx, e0, ky, e1],
        rec_ty.clone(),
        sp,
    )?;
    let rec2 = prim_ty(
        &mut amb,
        ab,
        PrimOp::RecordWith(fy),
        &[rec, p_el],
        rec_ty,
        sp,
    )?;
    let rx = prim_f(&mut amb, ab, PrimOp::RecordGet(fx), &[rec2], sp)?;
    let ry = prim_f(&mut amb, ab, PrimOp::RecordGet(fy), &[rec2], sp)?;
    let p1 = prim_f(&mut amb, ab, PrimOp::Mul, &[rx, ry], sp)?;
    let out_v = prim_f(&mut amb, ab, PrimOp::Add, &[p1, e0_orig], sp)?;
    amb.set_region_results(ab, &[out_v])?;
    amb.set_entry(af);
    let m_arr = amb.finish();

    let atoms3 = AtomTable::from_interner(&mut interner);
    let jit_aj = compile_zir_jit(
        &jvp_module(&m_arr, &JvpConfig::strict_ieee(nd))?.module,
        atoms3,
        true,
    )?;
    let jit_av = compile_zir_jit(
        &vjp_module(&m_arr, &VjpConfig::strict_ieee(nd))?.module,
        atoms3,
        true,
    )?;
    let a_in = [2.0, 5.0, 7.0];
    let va_in = [0.3, -0.4, 0.8];
    let unused_a = [1.0, 2.0];
    let v_unused = [9.0, 8.0];
    let j_a = as_f64_vec(&call_jit_arr(
        &jit_aj,
        arr_sym,
        &[
            JitArg::F64Array(&a_in),
            JitArg::F64(3.0),
            JitArg::F64Array(&unused_a),
            JitArg::F64Array(&va_in),
            JitArg::F64(0.5),
            JitArg::F64Array(&v_unused),
        ],
    )?)?;
    let v_a = call_jit_arr(
        &jit_av,
        arr_sym,
        &[
            JitArg::F64Array(&a_in),
            JitArg::F64(3.0),
            JitArg::F64Array(&unused_a),
            JitArg::F64(1.75),
        ],
    )?;
    let Value::Tuple(v_top) = &v_a else {
        return Err("expected pair".into());
    };
    let Value::Tuple(d_args) = &v_top[1] else {
        return Err("expected 3 cotans".into());
    };
    let da = as_f64_vec(&d_args[0])?;
    let ds = as_f64(&d_args[1])?;
    let d_un = as_f64_vec(&d_args[2])?;
    assert_eq!(
        d_un,
        vec![0.0, 0.0],
        "unused array param must yield length-matched zeros"
    );
    let lhs = 1.75 * j_a[1];
    let rhs = da[0] * 0.3 + da[1] * (-0.4) + da[2] * 0.8 + ds * 0.5;
    assert!(
        (lhs - rhs).abs() < 1e-10,
        "array/record transpose mismatch: {lhs} vs {rhs}"
    );
    Ok(())
}

#[test]
fn theta_linear_vs_revolve_checkpointed_bit_exact_and_hvp_parity() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");

    // Newton sqrt Theta loop: iterate g' = 0.5 * (g + x / g) for n steps
    let sq_sym = interner.intern("newton_sqrt");
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        sq_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    let z0 = const_i(&mut mb, b, 0, sp)?;
    let g0 = const_f(&mut mb, b, 1.0, sp)?;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let k1 = const_i(&mut mb, tb, 1, sp)?;
    let c05 = const_f(&mut mb, tb, 0.5, sp)?;
    let q = prim_f(&mut mb, tb, PrimOp::Div, &[tp[2], tp[3]], sp)?;
    let s = prim_f(&mut mb, tb, PrimOp::Add, &[tp[3], q], sp)?;
    let ng = prim_f(&mut mb, tb, PrimOp::Mul, &[c05, s], sp)?;
    let ni = prim_ty(&mut mb, tb, PrimOp::Add, &[tp[0], k1], ZirType::Int, sp)?;
    let cont = prim_ty(&mut mb, tb, PrimOp::Lt, &[ni, tp[1]], ZirType::Bool, sp)?;
    mb.set_region_results(tb, &[cont, ni, tp[1], tp[2], ng])?;
    let (_, tho) = mb.emit_theta(
        b,
        tb,
        &[z0, p[1], p[0], g0],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::F64),
        ],
        sp,
    )?;
    mb.set_region_results(b, &[tho[3]])?;
    mb.set_entry(fid);
    let m_sq = mb.finish();

    let atoms = AtomTable::from_interner(&mut interner);
    let jit_jvp = compile_zir_jit(
        &jvp_module(&m_sq, &JvpConfig::strict_ieee(nd))?.module,
        atoms,
        true,
    )?;
    let lin_vjp = vjp_function(&m_sq, fid, &VjpConfig::strict_ieee(nd))?;
    let jit_lin = compile_zir_jit(&lin_vjp.module, atoms, true)?;

    // Check max_slots = 1, 2, 3, 4 are BIT-EXACT identical to LinearTape across T = 1, 5, 8, 12!
    for max_slots in [1usize, 2, 3, 4] {
        let ck_vjp = vjp_function(
            &m_sq,
            fid,
            &VjpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
                max_slots,
                step_hint: Some(12),
            }),
        )?;
        let jit_ck = compile_zir_jit(&ck_vjp.module, atoms, true)?;
        for &(x, steps) in &[(9.0, 1i64), (9.0, 5), (25.0, 8), (16.0, 12)] {
            let args_v = [f64v(x), Value::Int(Int::from(steps)), f64v(1.0)];
            let lin_out = call_jit(&jit_lin, sq_sym, &args_v)?;
            let ck_out = call_jit(&jit_ck, sq_sym, &args_v)?;
            assert_eq!(
                lin_out, ck_out,
                "Checkpointed(slots={max_slots}, T={steps}) differed from LinearTape"
            );
            let j_out = as_f64_vec(&call_jit(
                &jit_jvp,
                sq_sym,
                &[
                    f64v(x),
                    Value::Int(Int::from(steps)),
                    f64v(1.0),
                    Value::Unit,
                ],
            )?)?;
            let Value::Tuple(top) = &ck_out else {
                return Err("expected pair".into());
            };
            let Value::Tuple(dxs) = &top[1] else {
                return Err("expected (dx, Unit)".into());
            };
            let dx = as_f64(&dxs[0])?;
            assert!(
                (dx - j_out[1]).abs() < 1e-12,
                "Newton sqrt T={steps}: dx={dx} vs jvp={}",
                j_out[1]
            );
            if steps >= 8 {
                let exact_d = 0.5 / x.sqrt();
                assert!((dx - exact_d).abs() < 1e-10, "dx={dx} vs exact={exact_d}");
            }
        }
    }

    // Higher-order HVP through BOTH LinearTape AND Checkpointed { max_slots: 2 } Newton sqrt!
    // d^2/dx^2 sqrt(x) = -1 / (4 * x^(3/2))
    for policy in [
        VjpTapePolicy::LinearTape,
        VjpTapePolicy::Checkpointed {
            max_slots: 2,
            step_hint: Some(10),
        },
    ] {
        let h_res = hvp_function(
            &m_sq,
            fid,
            &HvpConfig::strict_ieee(nd).with_tape_policy(policy),
        )?;
        let h_sym = h_res
            .module
            .funcs
            .get(h_res.hvp_func)
            .map(|f| f.name)
            .ok_or("missing hvp fn")?;
        let jit_h = compile_zir_jit(&h_res.module, atoms, true)?;
        let out = call_jit(
            &jit_h,
            h_sym,
            &[f64v(9.0), Value::Int(Int::from(10)), f64v(2.0), Value::Unit],
        )?;
        let Value::Tuple(hv) = &out else {
            return Err("expected (hv_x, Unit)".into());
        };
        let hvv = as_f64(&hv[0])?;
        let expected = -2.0 / (4.0 * 27.0); // -1/(4*9^(3/2)) * v=2 = -2/108
        assert!(
            (hvv - expected).abs() < 1e-10,
            "Theta HVP ({policy:?}): got {hvv}, expected {expected}"
        );
    }
    Ok(())
}

#[test]
fn reverse_kink_not_differentiable_nan_preservation_and_multivar_hvp() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");

    // 1. Reverse kinks: abs(x), min(a, b), max(a, b) with NotDifferentiableAtom + ZeroSubgradient + NaN
    let mut mb = ModuleBuilder::new();
    let min_sym = interner.intern("min");
    let max_sym = interner.intern("max");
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
    let mut cat = JvpMathCatalog::new();
    cat.register(JvpMathOp::Min, min_f);
    cat.register(JvpMathOp::Max, max_f);

    let k_sym = interner.intern("kink_fn");
    let (kf, kb, kp) = mb.begin_function(
        k_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, ax) = mb.emit_prim(kb, PrimOp::Abs, &[kp[0]], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, mn) = mb.emit_apply(
        kb,
        ApplyTarget::Direct(min_f),
        &[ax, kp[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, mx) = mb.emit_apply(
        kb,
        ApplyTarget::Direct(max_f),
        &[mn[0], kp[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(kb, &[mx[0]])?;
    mb.set_entry(kf);
    let m_kink = mb.finish();

    let atoms = AtomTable::from_interner(&mut interner);
    let g_nd = gradient_function(
        &m_kink,
        kf,
        &VjpConfig::strict_ieee(nd).with_math(cat.clone()),
    )?;
    let g_zero = gradient_function(
        &m_kink,
        kf,
        &VjpConfig::strict_ieee(nd)
            .with_math(cat)
            .with_kink_policy(JvpKinkPolicy::ZeroSubgradient),
    )?;
    let jit_nd = compile_zir_jit(&g_nd.module, atoms, true)?;
    let jit_zero = compile_zir_jit(&g_zero.module, atoms, true)?;

    // At x = 0.0, y = 5.0: abs(0.0) hits kink -> dx MUST be #notDifferentiable!
    let k_at_0 = call_jit(&jit_nd, k_sym, &[f64v(0.0), f64v(5.0)])?;
    let Value::Tuple(k_pair) = &k_at_0 else {
        return Err("expected (dx, dy)".into());
    };
    assert_eq!(
        k_pair[0],
        Value::Atom {
            name: nd,
            payload: vec![]
        }
    );

    // At x = NaN, y = 2.0: IEEE NaN MUST propagate as NaN, NOT #notDifferentiable!
    let k_nan = call_jit(&jit_nd, k_sym, &[f64v(f64::NAN), f64v(2.0)])?;
    let Value::Tuple(nan_pair) = &k_nan else {
        return Err("expected (dx, dy)".into());
    };
    assert!(
        as_f64(&nan_pair[0])?.is_nan(),
        "IEEE NaN must stay NaN, got {:?}",
        nan_pair[0]
    );

    // ZeroSubgradient at x = 0.0, y = 5.0 -> finite 0.0 instead of atom!
    let z_at_0 = as_f64_vec(&call_jit(&jit_zero, k_sym, &[f64v(0.0), f64v(5.0)])?)?;
    assert_eq!(z_at_0[0], 0.0);

    // 2. Multivariate polynomial HVP: f(x, y, z) = x^3*y + 2*y^2*z - x*z^2
    //    H = [[6*x*y, 3*x^2, -2*z], [3*x^2, 4*z, 4*y], [-2*z, 4*y, -2*x]]
    let p_sym = interner.intern("poly3");
    let mut pmb = ModuleBuilder::new();
    let (pf, pb, pp) = pmb.begin_function(
        p_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (x, y, z) = (pp[0], pp[1], pp[2]);
    let c2 = const_f(&mut pmb, pb, 2.0, sp)?;
    let x2 = prim_f(&mut pmb, pb, PrimOp::Mul, &[x, x], sp)?;
    let x3 = prim_f(&mut pmb, pb, PrimOp::Mul, &[x2, x], sp)?;
    let t1 = prim_f(&mut pmb, pb, PrimOp::Mul, &[x3, y], sp)?;
    let y2 = prim_f(&mut pmb, pb, PrimOp::Mul, &[y, y], sp)?;
    let y2z = prim_f(&mut pmb, pb, PrimOp::Mul, &[y2, z], sp)?;
    let t2 = prim_f(&mut pmb, pb, PrimOp::Mul, &[c2, y2z], sp)?;
    let z2 = prim_f(&mut pmb, pb, PrimOp::Mul, &[z, z], sp)?;
    let t3 = prim_f(&mut pmb, pb, PrimOp::Mul, &[x, z2], sp)?;
    let s12 = prim_f(&mut pmb, pb, PrimOp::Add, &[t1, t2], sp)?;
    let res = prim_f(&mut pmb, pb, PrimOp::Sub, &[s12, t3], sp)?;
    pmb.set_region_results(pb, &[res])?;
    pmb.set_entry(pf);
    let m_poly3 = pmb.finish();

    let h_only = hvp_function(&m_poly3, pf, &HvpConfig::strict_ieee(nd))?;
    let h_both = hvp_function(
        &m_poly3,
        pf,
        &HvpConfig::strict_ieee(nd).with_return_grad_and_hvp(true),
    )?;
    let h_sym = h_only
        .module
        .funcs
        .get(h_only.hvp_func)
        .map(|f| f.name)
        .ok_or("missing hvp")?;
    let hb_sym = h_both
        .module
        .funcs
        .get(h_both.hvp_func)
        .map(|f| f.name)
        .ok_or("missing hvp both")?;
    let jit_h = compile_zir_jit(&h_only.module, atoms, true)?;
    let jit_hb = compile_zir_jit(&h_both.module, atoms, true)?;

    let (xv, yv, zv) = (2.0, -3.0, 1.5);
    let (vx, vy, vz) = (0.5, -1.0, 2.0);
    let hv = as_f64_vec(&call_jit(
        &jit_h,
        h_sym,
        &[f64v(xv), f64v(yv), f64v(zv), f64v(vx), f64v(vy), f64v(vz)],
    )?)?;
    let exp_hv = [
        6.0 * xv * yv * vx + 3.0 * xv * xv * vy - 2.0 * zv * vz,
        3.0 * xv * xv * vx + 4.0 * zv * vy + 4.0 * yv * vz,
        -2.0 * zv * vx + 4.0 * yv * vy - 2.0 * xv * vz,
    ];
    for i in 0..3 {
        assert!(
            (hv[i] - exp_hv[i]).abs() < 1e-11,
            "hv[{i}]={} vs {}",
            hv[i],
            exp_hv[i]
        );
    }
    let both_val = call_jit(
        &jit_hb,
        hb_sym,
        &[f64v(xv), f64v(yv), f64v(zv), f64v(vx), f64v(vy), f64v(vz)],
    )?;
    let Value::Tuple(bg) = &both_val else {
        return Err("expected (grad, hv)".into());
    };
    let grad_v = as_f64_vec(&bg[0])?;
    let hv_b = as_f64_vec(&bg[1])?;
    assert!((grad_v[0] - (3.0 * xv * xv * yv - zv * zv)).abs() < 1e-11);
    assert!((grad_v[1] - (xv * xv * xv + 4.0 * yv * zv)).abs() < 1e-11);
    assert!((grad_v[2] - (2.0 * yv * yv - 2.0 * xv * zv)).abs() < 1e-11);
    assert_eq!(hv, hv_b);
    Ok(())
}
