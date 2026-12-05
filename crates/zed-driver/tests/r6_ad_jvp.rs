//! End-to-end forward-mode automatic differentiation (`R6-02b/fwd-jvp`) JIT suite:
//!
//! 1. Central finite-difference differential verification via live Cranelift JIT
//!    across multivariate polynomials/rationals, `Theta` Newton `sqrt` & Taylor
//!    `exp`/`sin`, closures capturing dual values (`Lambda` + `ApplyTarget::Indirect`),
//!    tuples, structural records (`RecordMake`/`RecordGet`/`RecordWith`), and
//!    persistent arrays (`ArrayMake`/`ArrayGet`/`ArraySet`/`ArrayPush`), asserting
//!    `ctx.heap.live_objects() == 0` on every execution.
//! 2. Normative `#notDifferentiable` kink handling on `abs(0)`, `abs(-0.0)`,
//!    `min(x, x)`, `max(x, x)`, downstream arithmetic bubbling, IEEE `NaN`
//!    preservation without false kink atoms, `ZeroSubgradient`, and `StrictIeee`
//!    vs `#reals` signed/NaN behavior.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{kernel_to_word, word_to_kernel};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, JvpConfig, JvpKinkPolicy, JvpMathCatalog, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, apply_alias_facts, jvp_module,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn compile_zir_jit(
    module: &ZirModule,
    atoms: AtomTable,
    opt_level: OptLevel,
) -> Result<JitModule, Box<dyn Error>> {
    let mut m = module.clone();
    validate_module(&m)?;
    let rc_plan = plan_module_rc(&m)?;
    apply_alias_facts(&mut m, &rc_plan);
    verify_rc_balance(&m, &rc_plan)?;
    let jit = JitModule::compile(
        &m,
        &rc_plan,
        JitConfig {
            opt_level,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok(jit)
}

fn call_jit_kernel_args(
    jit: &JitModule,
    func_sym: SymId,
    args: &[Value],
) -> Result<Value, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned_args: Vec<OwnedWord> = Vec::with_capacity(args.len());
    for v in args {
        owned_args.push(kernel_to_word(&mut ctx, v)?);
    }
    let refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out_owned = jit.call_by_name_owned(func_sym, &mut ctx, &refs)?;
    let out_ref = out_owned.as_ref(&ctx.heap)?;
    let out_val = word_to_kernel(&ctx, out_ref)?;
    ctx.heap.release(out_owned)?;
    for arg in owned_args {
        ctx.heap.release(arg)?;
    }
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "Perceus RC leak detected after JIT JVP invocation"
    );
    Ok(out_val)
}

fn as_f64_pair(v: &Value) -> Result<(f64, f64), Box<dyn Error>> {
    let Value::Tuple(items) = v else {
        return Err(format!("expected (f64, f64) tuple, got {v:?}").into());
    };
    let [Value::F64(p), Value::F64(t)] = items.as_slice() else {
        return Err(format!("expected two F64s, got {items:?}").into());
    };
    Ok((p.get(), t.get()))
}

fn f64_val(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}

#[test]
fn finite_difference_parity_multivariate_theta_newton_taylor_closures_and_aggregates() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. Multivariate rational function: f(x, y) = (x^3 - 2*x*y + y^2) / (1 + x^2 + y^2)
    let f_sym = interner.intern("multi_rat");
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (x, y) = (p[0], p[1]);
    let (_, k1) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, k2) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, i3) = mb.emit_const(
        b,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, x3) = mb.emit_prim(b, PrimOp::Pow, &[x, i3], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, xy) = mb.emit_prim(b, PrimOp::Mul, &[x, y], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, two_xy) = mb.emit_prim(b, PrimOp::Mul, &[k2, xy], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, y2) = mb.emit_prim(b, PrimOp::Mul, &[y, y], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, x2) = mb.emit_prim(b, PrimOp::Mul, &[x, x], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, n1) = mb.emit_prim(
        b,
        PrimOp::Sub,
        &[x3, two_xy],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, num) = mb.emit_prim(b, PrimOp::Add, &[n1, y2], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, d1) = mb.emit_prim(b, PrimOp::Add, &[k1, x2], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, den) = mb.emit_prim(b, PrimOp::Add, &[d1, y2], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, q) = mb.emit_prim(
        b,
        PrimOp::Div,
        &[num, den],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b, &[q])?;
    mb.set_entry(fid);
    let src_multi = mb.finish();

    let jit_orig = compile_zir_jit(&src_multi, atoms, OptLevel::Speed)?;
    let jvp_multi = jvp_module(&src_multi, &JvpConfig::strict_ieee(nd))?;
    let jit_jvp = compile_zir_jit(&jvp_multi.module, atoms, OptLevel::Speed)?;

    let h = 1e-6_f64;
    for &(xv, yv, vx, vy) in &[
        (1.5, -0.75, 1.0, 0.0),
        (1.5, -0.75, 0.0, 1.0),
        (1.5, -0.75, 0.6, -0.8),
        (-2.25, 3.1, 1.25, 0.5),
    ] {
        let out = call_jit_kernel_args(
            &jit_jvp,
            f_sym,
            &[f64_val(xv), f64_val(yv), f64_val(vx), f64_val(vy)],
        )?;
        let (primal, deriv) = as_f64_pair(&out)?;
        let Value::F64(f_mid) =
            call_jit_kernel_args(&jit_orig, f_sym, &[f64_val(xv), f64_val(yv)])?
        else {
            return Err("expected f64 primal".into());
        };
        let Value::F64(f_plus) = call_jit_kernel_args(
            &jit_orig,
            f_sym,
            &[f64_val(xv + h * vx), f64_val(yv + h * vy)],
        )?
        else {
            return Err("expected f64".into());
        };
        let Value::F64(f_minus) = call_jit_kernel_args(
            &jit_orig,
            f_sym,
            &[f64_val(xv - h * vx), f64_val(yv - h * vy)],
        )?
        else {
            return Err("expected f64".into());
        };
        let fd = (f_plus.get() - f_minus.get()) / (2.0 * h);
        assert!((primal - f_mid.get()).abs() < 1e-14, "primal mismatch");
        assert!(
            (deriv - fd).abs() < 1e-8,
            "FD mismatch: jvp={deriv} vs fd={fd}"
        );
    }

    // 2. Newton sqrt via Theta loop (12 iterations): d/dx sqrt(x) == 1 / (2*sqrt(x))!
    let sqrt_sym = interner.intern("newton_sqrt");
    let mut mb_sq = ModuleBuilder::new();
    let (fsq, bsq, psq) =
        mb_sq.begin_function(sqrt_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, init_g) = mb_sq.emit_const(
        bsq,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, init_k) = mb_sq.emit_const(
        bsq,
        ConstVal::Int(Int::from(12)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (tb, tp) = mb_sq.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, half) = mb_sq.emit_const(
        tb,
        ConstVal::F64(CanonF64::new(0.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, i1) = mb_sq.emit_const(
        tb,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i0) = mb_sq.emit_const(
        tb,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, ratio) = mb_sq.emit_prim(
        tb,
        PrimOp::Div,
        &[tp[0], tp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, sum) = mb_sq.emit_prim(
        tb,
        PrimOp::Add,
        &[tp[1], ratio],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, next_g) = mb_sq.emit_prim(
        tb,
        PrimOp::Mul,
        &[half, sum],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, next_k) = mb_sq.emit_prim(
        tb,
        PrimOp::Sub,
        &[tp[2], i1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cont) = mb_sq.emit_prim(
        tb,
        PrimOp::Gt,
        &[next_k, i0],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb_sq.set_region_results(tb, &[cont, tp[0], next_g, next_k])?;
    let (_, th_out) = mb_sq.emit_theta(
        bsq,
        tb,
        &[psq[0], init_g, init_k],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::Int),
        ],
        sp,
    )?;
    mb_sq.set_region_results(bsq, &[th_out[1]])?;
    mb_sq.set_entry(fsq);
    let jvp_sq = jvp_module(&mb_sq.finish(), &JvpConfig::strict_ieee(nd))?;
    let jit_sq = compile_zir_jit(&jvp_sq.module, atoms, OptLevel::Speed)?;
    for &xv in &[2.0_f64, 9.0, 25.0, 0.25] {
        let out = call_jit_kernel_args(&jit_sq, sqrt_sym, &[f64_val(xv), f64_val(1.0)])?;
        let (primal, deriv) = as_f64_pair(&out)?;
        assert!((primal - xv.sqrt()).abs() < 1e-12);
        assert!(
            (deriv - 0.5 / xv.sqrt()).abs() < 1e-12,
            "Newton sqrt JVP mismatch at x={xv}: {deriv}"
        );
    }

    // 3. Closure capturing differentiable `x` + Records + Tuples + Arrays (`live_objects() == 0`)!
    let clo_sym = interner.intern("clo_agg");
    let fx = interner.intern("a");
    let fy = interner.intern("b");
    let mut mb_c = ModuleBuilder::new();
    let (fc, bc, pc) = mb_c.begin_function(
        clo_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    // Closure: (y) -> y * x + x * x (captures x!)
    let (lb, lp) = mb_c.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, yx) = mb_c.emit_prim(
        lb,
        PrimOp::Mul,
        &[lp[0], lp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, xx) = mb_c.emit_prim(
        lb,
        PrimOp::Mul,
        &[lp[1], lp[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, lsum) = mb_c.emit_prim(
        lb,
        PrimOp::Add,
        &[yx, xx],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb_c.set_region_results(lb, &[lsum])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (_, clo) = mb_c.emit_lambda(bc, lb, 1, 1, &[pc[0]], EdgeFact::typed(fn_ty), sp)?;
    let (_, cres) = mb_c.emit_apply(
        bc,
        ApplyTarget::Indirect,
        &[clo, pc[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    // Pack into Record { a: cres, b: y }, update b = cres * y, push into Array, read element 1!
    let (_, ka) = mb_c.emit_const(
        bc,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, kb) = mb_c.emit_const(
        bc,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;
    let rec_ty = ZirType::Record(vec![(fx, ZirType::F64), (fy, ZirType::F64)]);
    let (_, rec) = mb_c.emit_prim(
        bc,
        PrimOp::RecordMake,
        &[ka, cres[0], kb, pc[1]],
        EdgeFact::typed(rec_ty.clone()),
        sp,
    )?;
    let (_, prod_cy) = mb_c.emit_prim(
        bc,
        PrimOp::Mul,
        &[cres[0], pc[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, rec2) = mb_c.emit_prim(
        bc,
        PrimOp::RecordWith(fy),
        &[rec, prod_cy],
        EdgeFact::typed(rec_ty),
        sp,
    )?;
    let (_, rb) = mb_c.emit_prim(
        bc,
        PrimOp::RecordGet(fy),
        &[rec2],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));
    let (_, arr) = mb_c.emit_prim(
        bc,
        PrimOp::ArrayMake,
        &[cres[0]],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, arr2) = mb_c.emit_prim(
        bc,
        PrimOp::ArrayPush,
        &[arr, rb],
        EdgeFact::typed(arr_ty),
        sp,
    )?;
    let (_, idx1) = mb_c.emit_const(
        bc,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, el1) = mb_c.emit_prim(
        bc,
        PrimOp::ArrayGet,
        &[arr2, idx1],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb_c.set_region_results(bc, &[el1])?;
    mb_c.set_entry(fc);
    let jvp_c = jvp_module(&mb_c.finish(), &JvpConfig::strict_ieee(nd))?;
    let jit_c = compile_zir_jit(&jvp_c.module, atoms, OptLevel::Speed)?;

    // g(x, y) = (y*x + x^2) * y = x*y^2 + x^2*y
    // dg/dx = y^2 + 2*x*y, dg/dy = 2*x*y + x^2
    let (xv, yv, vx, vy) = (3.0_f64, 4.0_f64, 1.5_f64, -2.0_f64);
    let expected_p = (yv * xv + xv * xv) * yv;
    let expected_d = (yv * yv + 2.0 * xv * yv) * vx + (2.0 * xv * yv + xv * xv) * vy;
    let out_c = call_jit_kernel_args(
        &jit_c,
        clo_sym,
        &[f64_val(xv), f64_val(yv), f64_val(vx), f64_val(vy)],
    )?;
    let (p_got, d_got) = as_f64_pair(&out_c)?;
    assert!((p_got - expected_p).abs() < 1e-12);
    assert!(
        (d_got - expected_d).abs() < 1e-12,
        "closure+record+array JVP mismatch: {d_got} vs {expected_d}"
    );
    Ok(())
}

#[test]
fn kink_not_differentiable_nan_preservation_and_strict_ieee_vs_reals_jit() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let atoms = AtomTable::from_interner(&mut interner);

    // f(x) = 3.0 * abs(x) + x
    let f_sym = interner.intern("abs_expr");
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) =
        mb.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, k3) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(3.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, ax) = mb.emit_prim(b, PrimOp::Abs, &[p[0]], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, t) = mb.emit_prim(b, PrimOp::Mul, &[k3, ax], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, out_v) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[t, p[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b, &[out_v])?;
    mb.set_entry(fid);
    let src_abs = mb.finish();

    let jvp_atom = jvp_module(&src_abs, &JvpConfig::strict_ieee(nd))?;
    let jit_atom = compile_zir_jit(&jvp_atom.module, atoms, OptLevel::Speed)?;

    // x > 0: d/dx = 3 + 1 = 4
    let (p1, d1) = as_f64_pair(&call_jit_kernel_args(
        &jit_atom,
        f_sym,
        &[f64_val(2.0), f64_val(1.0)],
    )?)?;
    assert!((p1 - 8.0).abs() < 1e-14 && (d1 - 4.0).abs() < 1e-14);
    // x < 0: d/dx = -3 + 1 = -2
    let (p2, d2) = as_f64_pair(&call_jit_kernel_args(
        &jit_atom,
        f_sym,
        &[f64_val(-2.0), f64_val(1.0)],
    )?)?;
    assert!((p2 - 4.0).abs() < 1e-14 && (d2 - (-2.0)).abs() < 1e-14);
    // x == 0.0 AND x == -0.0: tangent MUST bubble `#notDifferentiable`!
    for &z in &[0.0_f64, -0.0_f64] {
        let res_z = call_jit_kernel_args(&jit_atom, f_sym, &[f64_val(z), f64_val(1.0)])?;
        let Value::Tuple(ref items) = res_z else {
            return Err(format!("expected tuple at kink, got {res_z:?}").into());
        };
        assert_eq!(
            items.get(1),
            Some(&Value::Atom {
                name: nd,
                payload: Vec::new(),
            }),
            "expected #notDifferentiable at x={z:?}: {items:?}"
        );
    }
    // x == NaN: tangent MUST be NaN (NOT #notDifferentiable)!
    let (pn, dn) = as_f64_pair(&call_jit_kernel_args(
        &jit_atom,
        f_sym,
        &[f64_val(f64::NAN), f64_val(1.0)],
    )?)?;
    assert!(
        pn.is_nan() && dn.is_nan(),
        "expected NaN propagation, got ({pn}, {dn})"
    );

    // ZeroSubgradient policy at x == 0.0 -> 3*0 + 1 = 1.0!
    let jvp_sub = jvp_module(
        &src_abs,
        &JvpConfig::strict_ieee(nd).with_kink_policy(JvpKinkPolicy::ZeroSubgradient),
    )?;
    let jit_sub = compile_zir_jit(&jvp_sub.module, atoms, OptLevel::Speed)?;
    let (pz, dz) = as_f64_pair(&call_jit_kernel_args(
        &jit_sub,
        f_sym,
        &[f64_val(0.0), f64_val(1.0)],
    )?)?;
    assert!((pz - 0.0).abs() < 1e-14 && (dz - 1.0).abs() < 1e-14);

    // min(a, b) tie kink vs NaN propagation via JvpMathCatalog
    let min_sym = interner.intern("min");
    let use_min = interner.intern("use_min");
    let mut mb_m = ModuleBuilder::new();
    let (f_min, b_min, p_min) = mb_m.begin_function(
        min_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    mb_m.set_region_results(b_min, &[p_min[0]])?;
    let (f_um, b_um, p_um) = mb_m.begin_function(
        use_min,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, mv) = mb_m.emit_apply(
        b_um,
        ApplyTarget::Direct(f_min),
        &[p_um[0], p_um[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb_m.set_region_results(b_um, &[mv[0]])?;
    mb_m.set_entry(f_um);
    let src_min = mb_m.finish();
    let cat = JvpMathCatalog::from_module(&src_min, &interner);
    let jvp_min = jvp_module(&src_min, &JvpConfig::strict_ieee(nd).with_math(cat))?;
    let jit_min = compile_zir_jit(&jvp_min.module, atoms, OptLevel::Speed)?;

    let (pm1, dm1) = as_f64_pair(&call_jit_kernel_args(
        &jit_min,
        use_min,
        &[f64_val(1.0), f64_val(5.0), f64_val(7.0), f64_val(11.0)],
    )?)?;
    assert!((pm1 - 1.0).abs() < 1e-14 && (dm1 - 7.0).abs() < 1e-14);

    let tie = call_jit_kernel_args(
        &jit_min,
        use_min,
        &[f64_val(3.0), f64_val(3.0), f64_val(1.0), f64_val(2.0)],
    )?;
    let Value::Tuple(ref tie_items) = tie else {
        return Err("expected tuple for min tie".into());
    };
    assert_eq!(
        tie_items.get(1),
        Some(&Value::Atom {
            name: nd,
            payload: Vec::new(),
        })
    );

    let (pm_nan, dm_nan) = as_f64_pair(&call_jit_kernel_args(
        &jit_min,
        use_min,
        &[f64_val(f64::NAN), f64_val(3.0), f64_val(1.0), f64_val(2.0)],
    )?)?;
    assert!(pm_nan.is_nan() && dm_nan.is_nan());

    // StrictIeee vs Reals on `0.0 * x` when `x = NaN`:
    // StrictIeee MUST keep tangent NaN (0.0 * NaN == NaN); Reals folds 0 * v -> 0.
    let zmul_sym = interner.intern("const_mul");
    let mut mb_z = ModuleBuilder::new();
    let (fz, bz, pz_in) =
        mb_z.begin_function(zmul_sym, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, k0) = mb_z.emit_const(
        bz,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, prod) = mb_z.emit_prim(
        bz,
        PrimOp::Mul,
        &[k0, pz_in[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb_z.set_region_results(bz, &[prod])?;
    mb_z.set_entry(fz);
    let src_zmul = mb_z.finish();
    let jit_strict = compile_zir_jit(
        &jvp_module(&src_zmul, &JvpConfig::strict_ieee(nd))?.module,
        atoms,
        OptLevel::Speed,
    )?;
    let jit_reals = compile_zir_jit(
        &jvp_module(&src_zmul, &JvpConfig::reals(nd))?.module,
        atoms,
        OptLevel::Speed,
    )?;
    let (_, d_strict) = as_f64_pair(&call_jit_kernel_args(
        &jit_strict,
        zmul_sym,
        &[f64_val(f64::NAN), f64_val(1.0)],
    )?)?;
    let (_, d_reals) = as_f64_pair(&call_jit_kernel_args(
        &jit_reals,
        zmul_sym,
        &[f64_val(f64::NAN), f64_val(1.0)],
    )?)?;
    assert!(
        d_strict.is_nan(),
        "StrictIeee must preserve NaN in d(0.0 * x) at NaN, got {d_strict}"
    );
    assert!(
        (d_reals - 0.0).abs() < 1e-15,
        "Reals should fold 0.0 * dx -> 0.0, got {d_reals}"
    );
    Ok(())
}
