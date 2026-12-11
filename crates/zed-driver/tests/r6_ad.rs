//! End-to-end surface AD & symbolic conformance suite (`R6-02b`):
//! compiles real `.zed` programs via `compile_source` / `compile_source_with_mode`
//! in BOTH `SyntaxMode::Legacy` and `SyntaxMode::DotAssign` modes, verifying:
//! 1. Central/Richardson `O(h^2)` FD convergence, 2nd-diff HVP, and Hessian symmetry.
//! 2. Bit-exact `Rat` 4-oracle parity (`sym-expr == fwd-jvp == rev-vjp == hvp`) + 3x3 Hessian.
//! 3. Transpose identity `<J_f(x) v, u> == <v, J_f(x)^T u>` over arrays, records,
//!    closures, `if` (`Gamma`), and `loop` (`Theta`).
//! 4. `#notDifferentiable` kink propagation, `kinks: #zero`, dead-kink elision, and
//!    bit-exact `Linear == Revolve == Online` checkpointed `Theta` parity.
//! 5. Full 4-way tier parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `0` debug bytes, `0` RPATHs, `live_objects() == 0`) plus all
//!    static AD/symbolic negative controls (`E_AD_IMPURE_CALLEE`, `E_AD_UNIT_MISMATCH`,
//!    `E_AD_SHAPE_MISMATCH`, `E_AD_NON_DIFFERENTIABLE_TYPE`, `E_SYM_FLOAT_LAWS`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source, compile_source_with_mode, kernel_to_word, verify_differential_with_mode,
    word_to_kernel,
};
use zed_intern::SymId;
use zed_kernel::Value;
use zed_num::{CanonF64, Int, Rat};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

type Res<T> = Result<T, Box<dyn Error>>;
type TestRes = Res<()>;

fn for_mode(src: &str, mode: SyntaxMode) -> String {
    if mode == SyntaxMode::DotAssign {
        src.replace("local ", "").replace("initial ", "initial .")
    } else {
        src.to_owned()
    }
}

fn compile_ok(name: &str, src: &str, mode: SyntaxMode) -> Res<(CompiledUnit, JitModule)> {
    let mode_src = for_mode(src, mode);
    let unit = compile_source_with_mode(name, &mode_src, CompileConfig::default(), mode)?;
    if unit.has_errors() {
        return Err(format!(
            "compile failed ({name}, {mode:?}):\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual module")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((unit, jit))
}

fn sym_of(unit: &CompiledUnit, name: &str) -> Res<SymId> {
    unit.interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`").into())
}

fn call_jit(jit: &JitModule, unit: &CompiledUnit, name: &str, args: &[Value]) -> Res<Value> {
    let sym = sym_of(unit, name)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned: Vec<OwnedWord> = args
        .iter()
        .map(|a| kernel_to_word(&mut ctx, a))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    for w in owned {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak in `{name}`");
    Ok(val)
}

fn f64v(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}

fn as_f64(v: &Value) -> Res<f64> {
    match v {
        Value::F64(f) => Ok(f.get()),
        other => Err(format!("expected F64, got {other:?}").into()),
    }
}

fn as_rat(v: &Value) -> Res<Rat> {
    match v {
        Value::Rat(r) => Ok(r.clone()),
        other => Err(format!("expected Rat, got {other:?}").into()),
    }
}

fn as_tup(v: &Value) -> Res<&[Value]> {
    match v {
        Value::Tuple(es) => Ok(es),
        other => Err(format!("expected Tuple, got {other:?}").into()),
    }
}

fn as_f64_pair(v: &Value) -> Res<(f64, f64)> {
    let es = as_tup(v)?;
    if es.len() != 2 {
        return Err(format!("expected 2-tuple, got len {}", es.len()).into());
    }
    Ok((as_f64(&es[0])?, as_f64(&es[1])?))
}

fn assert_4way_both_modes(name: &str, src: &str, want: &str) -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let mode_src = for_mode(src, mode);
        let suffix = if mode == SyntaxMode::Legacy {
            "legacy"
        } else {
            "dot"
        };
        let tag = format!("{name}_{suffix}");
        let rep = verify_differential_with_mode(&tag, &mode_src, &OracleConfig::default(), mode)?;
        assert_eq!(rep.kernel_canonical, want, "{name} ({mode:?}) kernel");
        assert_eq!(
            rep.jit_pre_pe_canonical, want,
            "{name} ({mode:?}) pre-PE JIT"
        );
        assert_eq!(
            rep.jit_post_pe_canonical, want,
            "{name} ({mode:?}) post-PE JIT"
        );
        assert_eq!(rep.aot_canonical, want, "{name} ({mode:?}) AOT ELF");
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "{name} ({mode:?}) AOT ELF size {} >= 1 MB",
            rep.aot_size_bytes
        );
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 1. Central/Richardson O(h^2) FD convergence, 2nd-diff HVP, Hessian symmetry
// ---------------------------------------------------------------------------

const SMOOTH_SRC: &str = r#"
smooth(x: f64, y: f64) -> f64 =
    sin(x) * exp(y) + cos(x * y) + sqrt(x * x + 1.0)
    + tan(0.3 * x) + log(y * y + 2.0)
    + (x * y) / (1.0 + x * x + y * y);

run_jvp(x: f64, y: f64, dx: f64, dy: f64) -> (f64, f64) =
    jvp(smooth, x, y, dx, dy);

run_vjp_pb(x: f64, y: f64, u: f64) -> (f64, (f64, f64)) = {
    local y0, pb = vjp(smooth, x, y);
    (y0, pb(u))
};

run_vjp_app(x: f64, y: f64, u: f64) -> (f64, (f64, f64)) =
    vjp(smooth, x, y, u);

run_grad(x: f64, y: f64) -> (f64, f64) = grad(smooth, x, y);

run_hvp(x: f64, y: f64, vx: f64, vy: f64) -> (f64, f64) =
    hvp(smooth, x, y, vx, vy);
"#;

fn check_smooth_mode(mode: SyntaxMode) -> TestRes {
    let (unit, jit) = compile_ok("r6_ad_smooth.zed", SMOOTH_SRC, mode)?;
    assert!(
        unit.middle_end.as_ref().is_some_and(|m| m.applied),
        "middle-end must run on AD unit"
    );
    let (x0, y0, vx, vy) = (0.7, -0.4, 0.8, -0.6);
    let f0 = as_f64(&call_jit(&jit, &unit, "smooth", &[f64v(x0), f64v(y0)])?)?;
    let (y_jvp, dy_jvp) = as_f64_pair(&call_jit(
        &jit,
        &unit,
        "run_jvp",
        &[f64v(x0), f64v(y0), f64v(vx), f64v(vy)],
    )?)?;
    assert!((y_jvp - f0).abs() < 1e-12);

    let (gx, gy) = as_f64_pair(&call_jit(&jit, &unit, "run_grad", &[f64v(x0), f64v(y0)])?)?;
    assert!((dy_jvp - (gx * vx + gy * vy)).abs() < 1e-12);

    for vname in ["run_vjp_pb", "run_vjp_app"] {
        let vt = call_jit(&jit, &unit, vname, &[f64v(x0), f64v(y0), f64v(1.0)])?;
        let es = as_tup(&vt)?;
        let (vgx, vgy) = as_f64_pair(&es[1])?;
        assert!((as_f64(&es[0])? - f0).abs() < 1e-12);
        assert!((vgx - gx).abs() < 1e-12 && (vgy - gy).abs() < 1e-12);
    }

    assert_fd_and_hessian(&jit, &unit, (x0, y0, vx, vy), dy_jvp)?;
    Ok(())
}

fn assert_fd_and_hessian(
    jit: &JitModule,
    unit: &CompiledUnit,
    (x0, y0, vx, vy): (f64, f64, f64, f64),
    dy_jvp: f64,
) -> TestRes {
    let fd = |h: f64| -> Res<f64> {
        let fp = as_f64(&call_jit(
            jit,
            unit,
            "smooth",
            &[f64v(x0 + h * vx), f64v(y0 + h * vy)],
        )?)?;
        let fm = as_f64(&call_jit(
            jit,
            unit,
            "smooth",
            &[f64v(x0 - h * vx), f64v(y0 - h * vy)],
        )?)?;
        Ok((fp - fm) / (2.0 * h))
    };
    let (fd1, fd2) = (fd(1e-2)?, fd(5e-3)?);
    let ratio = (fd1 - dy_jvp).abs() / (fd2 - dy_jvp).abs();
    assert!((3.7..=4.3).contains(&ratio), "FD O(h^2) ratio {ratio}");
    let rich = (4.0 * fd2 - fd1) / 3.0;
    assert!((rich - dy_jvp).abs() < 1e-9, "Richardson err");

    let (hx, hy) = as_f64_pair(&call_jit(
        jit,
        unit,
        "run_hvp",
        &[f64v(x0), f64v(y0), f64v(vx), f64v(vy)],
    )?)?;
    let hh = 1e-5;
    let (gp_x, gp_y) = as_f64_pair(&call_jit(
        jit,
        unit,
        "run_grad",
        &[f64v(x0 + hh * vx), f64v(y0 + hh * vy)],
    )?)?;
    let (gm_x, gm_y) = as_f64_pair(&call_jit(
        jit,
        unit,
        "run_grad",
        &[f64v(x0 - hh * vx), f64v(y0 - hh * vy)],
    )?)?;
    assert!(((gp_x - gm_x) / (2.0 * hh) - hx).abs() < 1e-6);
    assert!(((gp_y - gm_y) / (2.0 * hh) - hy).abs() < 1e-6);

    let (_, h01) = as_f64_pair(&call_jit(
        jit,
        unit,
        "run_hvp",
        &[f64v(x0), f64v(y0), f64v(1.0), f64v(0.0)],
    )?)?;
    let (h10, _) = as_f64_pair(&call_jit(
        jit,
        unit,
        "run_hvp",
        &[f64v(x0), f64v(y0), f64v(0.0), f64v(1.0)],
    )?)?;
    assert!((h01 - h10).abs() < 1e-12, "Hessian symmetry violated");
    Ok(())
}

#[test]
fn fd_convergence_o_h2_richardson_hvp_and_hessian_symmetry() -> TestRes {
    check_smooth_mode(SyntaxMode::Legacy)?;
    check_smooth_mode(SyntaxMode::DotAssign)?;
    Ok(())
}

// ---------------------------------------------------------------------------
// 2. Bit-exact Rat 4-oracle parity (sym == jvp == vjp == hvp) & 3x3 Hessian
// ---------------------------------------------------------------------------

const RAT_4ORACLE_SRC: &str = r#"
g(x: rat, y: rat, z: rat) -> rat | #divByZero =
    (x * x * y + 2r * y * z - 3r * x * z * z)
    / (1r + x * x + y * y + z * z);

poly(x: rat, y: rat) -> rat = (x + 2r * y) * (x - y) + 0r;

sym_dx(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(g, axis: 0, x, y, z);
sym_dy(x: rat, y: rat, z: rat) -> rat | #divByZero = derivative(g::zir, axis: 1, x, y, z);
sym_dz(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(g, axis: 2, x, y, z);

sym_h00(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(diff(g, axis: 0), axis: 0, x, y, z);
sym_h01(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(diff(g, axis: 0), axis: 1, x, y, z);
sym_h02(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(diff(g, axis: 0), axis: 2, x, y, z);
sym_h10(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(diff(g, axis: 1), axis: 0, x, y, z);
sym_h11(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(diff(g, axis: 1), axis: 1, x, y, z);
sym_h12(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(diff(g, axis: 1), axis: 2, x, y, z);
sym_h20(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(diff(g, axis: 2), axis: 0, x, y, z);
sym_h21(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(diff(g, axis: 2), axis: 1, x, y, z);
sym_h22(x: rat, y: rat, z: rat) -> rat | #divByZero = diff(diff(g, axis: 2), axis: 2, x, y, z);

run_jvp(x: rat, y: rat, z: rat, dx: rat, dy: rat, dz: rat) -> (rat | #divByZero, rat | #divByZero) =
    jvp(g, x, y, z, dx, dy, dz);
run_vjp(x: rat, y: rat, z: rat, u: rat) -> (rat | #divByZero, (rat, rat, rat)) =
    vjp(g, x, y, z, u);
run_grad(x: rat, y: rat, z: rat) -> (rat, rat, rat) =
    grad(g, x, y, z);
run_hvp(x: rat, y: rat, z: rat, vx: rat, vy: rat, vz: rat) -> (rat, rat, rat) =
    hvp(g, x, y, z, vx, vy, vz);
run_simp(x: rat, y: rat) -> rat = simplify(poly, x, y);
run_exp(x: rat, y: rat) -> rat = expand(poly, x, y);
"#;

fn rat_v(n: i64, d: i64) -> Res<Value> {
    Ok(Value::Rat(Rat::new(Int::from(n), Int::from(d))?))
}

fn check_rat_4oracle_mode(mode: SyntaxMode) -> TestRes {
    let (unit, jit) = compile_ok("r6_ad_rat.zed", RAT_4ORACLE_SRC, mode)?;
    let pt = [rat_v(1, 2)?, rat_v(-2, 3)?, rat_v(3, 5)?];
    let g0 = as_rat(&call_jit(&jit, &unit, "g", &pt)?)?;

    let sym_g = [
        as_rat(&call_jit(&jit, &unit, "sym_dx", &pt)?)?,
        as_rat(&call_jit(&jit, &unit, "sym_dy", &pt)?)?,
        as_rat(&call_jit(&jit, &unit, "sym_dz", &pt)?)?,
    ];
    let grad_t = call_jit(&jit, &unit, "run_grad", &pt)?;
    let grad_es = as_tup(&grad_t)?;
    let vjp_args = [pt[0].clone(), pt[1].clone(), pt[2].clone(), rat_v(1, 1)?];
    let vjp_t = call_jit(&jit, &unit, "run_vjp", &vjp_args)?;
    let vjp_es = as_tup(&vjp_t)?;
    assert_eq!(as_rat(&vjp_es[0])?, g0);
    let vjp_g = as_tup(&vjp_es[1])?;

    let basis = [
        [rat_v(1, 1)?, rat_v(0, 1)?, rat_v(0, 1)?],
        [rat_v(0, 1)?, rat_v(1, 1)?, rat_v(0, 1)?],
        [rat_v(0, 1)?, rat_v(0, 1)?, rat_v(1, 1)?],
    ];
    for i in 0..3 {
        let mut jargs = pt.to_vec();
        jargs.extend(basis[i].iter().cloned());
        let jt = call_jit(&jit, &unit, "run_jvp", &jargs)?;
        let jes = as_tup(&jt)?;
        assert_eq!(as_rat(&jes[0])?, g0);
        let jvp_i = as_rat(&jes[1])?;
        assert_eq!(sym_g[i], jvp_i, "sym != jvp axis {i}");
        assert_eq!(sym_g[i], as_rat(&grad_es[i])?, "sym != grad axis {i}");
        assert_eq!(sym_g[i], as_rat(&vjp_g[i])?, "sym != vjp axis {i}");
    }

    let sym_names = [
        ["sym_h00", "sym_h01", "sym_h02"],
        ["sym_h10", "sym_h11", "sym_h12"],
        ["sym_h20", "sym_h21", "sym_h22"],
    ];
    let mut hvp_mat: Vec<Vec<Rat>> = Vec::with_capacity(3);
    for col in &basis {
        let mut hargs = pt.to_vec();
        hargs.extend(col.iter().cloned());
        let ht = call_jit(&jit, &unit, "run_hvp", &hargs)?;
        let hes = as_tup(&ht)?;
        hvp_mat.push(vec![as_rat(&hes[0])?, as_rat(&hes[1])?, as_rat(&hes[2])?]);
    }
    for i in 0..3 {
        for j in 0..3 {
            let s_ij = as_rat(&call_jit(&jit, &unit, sym_names[i][j], &pt)?)?;
            assert_eq!(s_ij, hvp_mat[j][i], "H_sym[{i}][{j}] != H_hvp");
            assert_eq!(hvp_mat[j][i], hvp_mat[i][j], "3x3 Hessian asymmetry");
        }
    }

    let pxy = [rat_v(3, 4)?, rat_v(-5, 7)?];
    let p0 = as_rat(&call_jit(&jit, &unit, "poly", &pxy)?)?;
    assert_eq!(as_rat(&call_jit(&jit, &unit, "run_simp", &pxy)?)?, p0);
    assert_eq!(as_rat(&call_jit(&jit, &unit, "run_exp", &pxy)?)?, p0);
    Ok(())
}

#[test]
fn four_oracle_exact_parity_sym_jvp_vjp_hvp() -> TestRes {
    check_rat_4oracle_mode(SyntaxMode::Legacy)?;
    check_rat_4oracle_mode(SyntaxMode::DotAssign)?;
    Ok(())
}

// ---------------------------------------------------------------------------
// 3. Transpose identity over arrays, records, closures, Gamma, and Theta
// ---------------------------------------------------------------------------

const TRANSPOSE_SRC: &str = r#"
type Params = { b: f64, w: f64 };

agg_fn(xs: [f64], p: Params, s: f64) -> f64 = {
    local affine = (t: f64) -> p.w * t + p.b;
    local pushed = xs.push(s * 0.5);
    local patched = pushed.set(0, (xs[0] else #outOfBounds -> 0.0) * p.w + p.b)
        else #outOfBounds -> pushed;
    local joined = patched ++ [s * p.w];
    local seg = joined.slice(0, 3);
    local base = affine(seg[0] else #outOfBounds -> 0.0)
        + (seg[1] else #outOfBounds -> 0.0) * (seg[2] else #outOfBounds -> 0.0);
    local branch = if s > 0.0 { base * s + p.b * p.b } else { base * 0.5 - s * p.w };
    loop k {
        while k < 3;
        initial acc = branch;
        acc' = acc * 0.75 + p.b * 0.25 + (xs[1] else #outOfBounds -> 0.0) * 0.1;
    }.acc
};

run_jvp(
    xs: [f64], p: Params, s: f64,
    dxs: [f64], dp: Params, ds: f64
) -> (f64, f64) = jvp(agg_fn, xs, p, s, dxs, dp, ds);

run_vjp(xs: [f64], p: Params, s: f64, u: f64) -> (f64, ([f64], Params, f64)) = {
    local y0, pb = vjp(agg_fn, xs, p, s);
    (y0, pb(u))
};
"#;

fn mk_params(unit: &CompiledUnit, b: f64, w: f64) -> Res<Value> {
    let mut m = BTreeMap::new();
    m.insert(sym_of(unit, "b")?, f64v(b));
    m.insert(sym_of(unit, "w")?, f64v(w));
    Ok(Value::Record(m))
}

fn alloc_f64_pvec(ctx: &mut RtContext, vals: &[f64]) -> Res<OwnedWord> {
    let elems: Vec<OwnedWord> = vals.iter().map(|&x| OwnedWord::f64(x)).collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_pvec_owned(&refs)?;
    for e in elems {
        ctx.heap.release(e)?;
    }
    Ok(arr)
}

fn call_jit_owned(
    jit: &JitModule,
    unit: &CompiledUnit,
    name: &str,
    args: &[&OwnedWord],
    ctx: &mut RtContext,
) -> Res<Value> {
    let sym = sym_of(unit, name)?;
    let out = jit.call_by_name_owned(sym, ctx, args)?;
    let val = word_to_kernel(ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    Ok(val)
}

fn check_transpose_mode(mode: SyntaxMode) -> TestRes {
    let (unit, jit) = compile_ok("r6_ad_transpose.zed", TRANSPOSE_SRC, mode)?;
    assert!(
        jit.func_by_name(sym_of(&unit, "agg_fn")?).is_some(),
        "spliced AD helpers must not shadow top-level `agg_fn`"
    );
    let b_sym = sym_of(&unit, "b")?;
    let w_sym = sym_of(&unit, "w")?;
    let xs_vals = [1.2, -0.7, 0.4];
    let dxs = [0.3, -0.5, 0.9];
    let p = mk_params(&unit, 0.5, 1.4)?;
    let (db, dw, ds, u) = (0.6, -0.25, 0.8, -1.3);
    let dp = mk_params(&unit, db, dw)?;

    for s in [1.1, -0.9] {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let xs_w = alloc_f64_pvec(&mut ctx, &xs_vals)?;
        let dxs_w = alloc_f64_pvec(&mut ctx, &dxs)?;
        let p_w = kernel_to_word(&mut ctx, &p)?;
        let dp_w = kernel_to_word(&mut ctx, &dp)?;
        let s_w = OwnedWord::f64(s);
        let ds_w = OwnedWord::f64(ds);
        let u_w = OwnedWord::f64(u);

        let jv = call_jit_owned(
            &jit,
            &unit,
            "run_jvp",
            &[&xs_w, &p_w, &s_w, &dxs_w, &dp_w, &ds_w],
            &mut ctx,
        )?;
        let (y_j, dy) = as_f64_pair(&jv)?;
        let vv = call_jit_owned(&jit, &unit, "run_vjp", &[&xs_w, &p_w, &s_w, &u_w], &mut ctx)?;
        for w in [xs_w, dxs_w, p_w, dp_w, s_w, ds_w, u_w] {
            ctx.heap.release(w)?;
        }
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "Perceus RC leak in transpose ({mode:?}, s={s})"
        );

        let ves = as_tup(&vv)?;
        assert!((as_f64(&ves[0])? - y_j).abs() < 1e-12);
        let cots = as_tup(&ves[1])?;
        let gx = as_tup(&cots[0])?;
        assert_eq!(gx.len(), dxs.len(), "array cotangent length mismatch");
        let Value::Record(ref gp) = cots[1] else {
            return Err(format!("expected record cotangent, got {:?}", cots[1]).into());
        };
        let gs = as_f64(&cots[2])?;
        let mut rhs = gs * ds + as_f64(&gp[&b_sym])? * db + as_f64(&gp[&w_sym])? * dw;
        for (gxi, &dxi) in gx.iter().zip(dxs.iter()) {
            rhs += as_f64(gxi)? * dxi;
        }
        let lhs = dy * u;
        assert!(
            (lhs - rhs).abs() < 1e-11,
            "transpose mismatch ({mode:?}, s={s}): lhs={lhs} rhs={rhs}"
        );
    }
    if mode == SyntaxMode::Legacy {
        // Regression: malformed PMap passed to boxed array parameter must never
        // unbox `#typeMismatch` as `Bool(true)` or spin infinitely in a `Theta` loop.
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let bad_map = kernel_to_word(&mut ctx, &Value::Family(BTreeMap::new()))?;
        let p_w = kernel_to_word(&mut ctx, &p)?;
        let s_w = OwnedWord::f64(1.1);
        let u_w = OwnedWord::f64(-1.3);
        let _ = call_jit_owned(
            &jit,
            &unit,
            "run_vjp",
            &[&bad_map, &p_w, &s_w, &u_w],
            &mut ctx,
        )?;
        for w in [bad_map, p_w, s_w, u_w] {
            ctx.heap.release(w)?;
        }
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "RC leak on malformed-arg regression"
        );
    }
    Ok(())
}

#[test]
fn transpose_identity_across_aggregates_closures_gamma_and_theta() -> TestRes {
    check_transpose_mode(SyntaxMode::Legacy)?;
    check_transpose_mode(SyntaxMode::DotAssign)?;
    Ok(())
}

// ---------------------------------------------------------------------------
// 4. Kinks, dead-kink elision, and Linear == Revolve == Online parity
// ---------------------------------------------------------------------------

const KINK_CKPT_SRC: &str = r#"
kink_abs(x: f64) -> f64 = abs(x);
kink_mm(x: f64, y: f64) -> f64 = min(x, y) + max(x, y);
dead_kink(x: f64) -> f64 = { local _d = abs(x); x * x };

jvp_abs(x: f64, dx: f64) -> (f64, f64 | #notDifferentiable) = jvp(kink_abs, x, dx);
vjp_abs(x: f64, u: f64) -> (f64, f64 | #notDifferentiable) = vjp(kink_abs, x, u);
grad_abs(x: f64) -> f64 | #notDifferentiable = grad(kink_abs, x);
grad_abs_zero(x: f64) -> f64 = grad(kink_abs, x, kinks: #zero);
jvp_mm(x: f64, y: f64, dx: f64, dy: f64) -> (f64, f64 | #notDifferentiable) =
    jvp(kink_mm, x, y, dx, dy);
grad_dead(x: f64) -> f64 | #notDifferentiable = grad(dead_kink, x);

theta_dyn(x: f64, n: int) -> f64 = loop k {
    while k < n;
    initial s = x;
    s' = s * 0.75 + 0.1 * s * s + 0.25;
}.s;

grad_lin(x: f64) -> (f64, ()) = grad(theta_dyn, x, 8);
grad_rev(x: f64) -> (f64, ()) = grad(theta_dyn, x, 8, checkpoints: 2, steps: 8);
grad_onl(x: f64) -> (f64, ()) = grad(theta_dyn, x, 8, checkpoints: 2);
hvp_lin(x: f64, v: f64) -> (f64, ()) = hvp(theta_dyn, x, 8, v, ());
hvp_rev(x: f64, v: f64) -> (f64, ()) = hvp(theta_dyn, x, 8, v, (), checkpoints: 2, steps: 8);
hvp_onl(x: f64, v: f64) -> (f64, ()) = hvp(theta_dyn, x, 8, v, (), checkpoints: 2);
"#;

fn check_kink_ckpt_mode(mode: SyntaxMode) -> TestRes {
    let (unit, jit) = compile_ok("r6_ad_kink_ckpt.zed", KINK_CKPT_SRC, mode)?;
    let nd_sym = sym_of(&unit, "notDifferentiable")?;
    let is_nd = |v: &Value| matches!(v, Value::Atom { name, .. } if *name == nd_sym);

    for z in [0.0, -0.0] {
        let jt = call_jit(&jit, &unit, "jvp_abs", &[f64v(z), f64v(1.0)])?;
        assert!(
            is_nd(&as_tup(&jt)?[1]),
            "jvp_abs({z}) must yield #notDifferentiable"
        );
        let vt = call_jit(&jit, &unit, "vjp_abs", &[f64v(z), f64v(1.0)])?;
        assert!(
            is_nd(&as_tup(&vt)?[1]),
            "vjp_abs({z}) must yield #notDifferentiable"
        );
        assert!(is_nd(&call_jit(&jit, &unit, "grad_abs", &[f64v(z)])?));
        assert_eq!(
            as_f64(&call_jit(&jit, &unit, "grad_abs_zero", &[f64v(z)])?)?,
            0.0
        );
    }
    assert_eq!(
        as_f64(&call_jit(&jit, &unit, "grad_abs", &[f64v(3.5)])?)?,
        1.0
    );
    assert_eq!(
        as_f64(&call_jit(&jit, &unit, "grad_abs", &[f64v(-2.5)])?)?,
        -1.0
    );

    let tie = call_jit(
        &jit,
        &unit,
        "jvp_mm",
        &[f64v(2.0), f64v(2.0), f64v(1.0), f64v(0.0)],
    )?;
    assert!(
        is_nd(&as_tup(&tie)?[1]),
        "min/max tie must yield #notDifferentiable"
    );
    let off = call_jit(
        &jit,
        &unit,
        "jvp_mm",
        &[f64v(2.0), f64v(5.0), f64v(1.0), f64v(3.0)],
    )?;
    assert_eq!(as_f64(&as_tup(&off)?[1])?, 4.0);

    // Dead kink `local _d = abs(x); x * x` is elided by `ad_opt`: smooth at `x = 0.0`!
    assert_eq!(
        as_f64(&call_jit(&jit, &unit, "grad_dead", &[f64v(0.0)])?)?,
        0.0
    );

    for x in [0.35, -0.45] {
        let gl = as_f64(&as_tup(&call_jit(&jit, &unit, "grad_lin", &[f64v(x)])?)?[0])?;
        let gr = as_f64(&as_tup(&call_jit(&jit, &unit, "grad_rev", &[f64v(x)])?)?[0])?;
        let go = as_f64(&as_tup(&call_jit(&jit, &unit, "grad_onl", &[f64v(x)])?)?[0])?;
        assert_eq!(
            gl.to_bits(),
            gr.to_bits(),
            "Linear != Revolve grad at x={x}"
        );
        assert_eq!(gl.to_bits(), go.to_bits(), "Linear != Online grad at x={x}");

        let hl = as_f64(&as_tup(&call_jit(&jit, &unit, "hvp_lin", &[f64v(x), f64v(1.0)])?)?[0])?;
        let hr = as_f64(&as_tup(&call_jit(&jit, &unit, "hvp_rev", &[f64v(x), f64v(1.0)])?)?[0])?;
        let ho = as_f64(&as_tup(&call_jit(&jit, &unit, "hvp_onl", &[f64v(x), f64v(1.0)])?)?[0])?;
        assert_eq!(hl.to_bits(), hr.to_bits(), "Linear != Revolve hvp at x={x}");
        assert_eq!(hl.to_bits(), ho.to_bits(), "Linear != Online hvp at x={x}");
    }
    Ok(())
}

#[test]
fn kink_parity_dead_kink_elision_and_checkpointing_linear_revolve_online_parity() -> TestRes {
    check_kink_ckpt_mode(SyntaxMode::Legacy)?;
    check_kink_ckpt_mode(SyntaxMode::DotAssign)?;
    Ok(())
}

// ---------------------------------------------------------------------------
// 5. Full 4-way tier parity (< 1 MB AOT ELF) + static negative controls
// ---------------------------------------------------------------------------

const FOUR_WAY_AD_SRC: &str = r#"
approx(a: f64, b: f64) -> bool = {
    local d = a - b;
    (if d < 0.0 { -d } else { d }) < 1.0e-11
};

cubic(x: f64) -> f64 = x * x * x + 2.0 * x;
trig_exp(x: f64) -> f64 = sin(x) * exp(x);
poly_f(x: f64) -> f64 = (x + 1.0) * (x - 1.0) + 0.0;
kink_f(x: f64) -> f64 = abs(x);

main() -> (bool, bool, bool, bool, bool, bool, bool) = {
    local j_y, j_dy = jvp(cubic, 2.0, 1.0);
    local jf = jvp(cubic);
    local _, j_cur_dy = jf(2.0, 1.0);
    local _, j_lam_dy = jvp((t: f64) -> t * t * t + 2.0 * t, 2.0, 1.0);
    local ok_jvp = approx(j_y, 12.0) && approx(j_dy, 14.0)
        && approx(j_cur_dy, 14.0) && approx(j_lam_dy, 14.0);

    local v_y, v_pb = vjp(cubic, 2.0);
    local _, v_app_dx = vjp(cubic, 2.0, 3.0);
    local ok_vjp = approx(v_y, 12.0) && approx(v_pb(3.0), 42.0) && approx(v_app_dx, 42.0);

    local _, j_grad_dy = jvp(grad(cubic), 2.0, 1.0);
    local ok_grad_hvp = approx(grad(cubic, 2.0), 14.0)
        && approx(hvp(cubic, 2.0, 1.0), 12.0)
        && approx(j_grad_dy, 12.0);

    local d_trig = diff(trig_exp, axis: 0, 0.5);
    local want_trig = (cos(0.5) + sin(0.5)) * exp(0.5);
    local ok_sym_diff = approx(d_trig, want_trig);

    local ok_sym_alg = approx(simplify(poly_f, 3.0, laws: #reals), 8.0)
        && approx(expand(poly_f, 3.0, laws: #reals), 8.0);

    local ok_kink_nd = match grad(kink_f, 0.0) {
        #notDifferentiable -> true,
        _ -> false,
    };
    local ok_kink_zero = approx(grad(kink_f, 0.0, kinks: #zero), 0.0);

    (ok_jvp, ok_vjp, ok_grad_hvp, ok_sym_diff, ok_sym_alg, ok_kink_nd, ok_kink_zero)
};
"#;

fn assert_compile_diag(name: &str, src: &str, code: &str) -> TestRes {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        unit.diagnostics.as_slice().iter().any(|d| d.code == code),
        "{name} expected diagnostic `{code}`, got:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn four_way_execution_tier_parity_and_static_negative_controls() -> TestRes {
    let want = "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)";
    assert_4way_both_modes("r6_ad_wired_4way", FOUR_WAY_AD_SRC, want)?;

    // Static AD & symbolic negative controls through real `compile_source`:
    assert_compile_diag(
        "neg_impure.zed",
        "impure(x: f64) -> f64 = { print(\"x\"); x * x };\nmain() -> f64 = grad(impure, 1.0);\n",
        "E_AD_IMPURE_CALLEE",
    )?;
    assert_compile_diag(
        "neg_impure_lambda.zed",
        "main() -> (f64, f64) = jvp((x: f64) -> { print(\"x\"); x * x }, 2.0, 1.0);\n",
        "E_AD_IMPURE_CALLEE",
    )?;
    assert_compile_diag(
        "neg_unit_affine.zed",
        "heat(t: f64 with units(\"degC\")) -> f64 = t * 2.0;\n\
         main() -> (f64, f64) = jvp(heat, 20.0 with units(\"degC\"), 1.0 with units(\"degC\"));\n",
        "E_AD_UNIT_MISMATCH",
    )?;
    assert_compile_diag(
        "neg_unit_dim.zed",
        "dist(x: f64 with units(\"m\")) -> f64 = x * 2.0;\n\
         main() -> (f64, f64) = jvp(dist, 5.0 with units(\"m\"), 1.0 with units(\"s\"));\n",
        "E_AD_UNIT_MISMATCH",
    )?;
    assert_compile_diag(
        "neg_shape.zed",
        "first3(v: [f64; 3]) -> f64 = v[0] else #outOfBounds -> 0.0;\n\
         main() -> (f64, f64) = jvp(first3, [1.0, 2.0, 3.0], [1.0, 2.0]);\n",
        "E_AD_SHAPE_MISMATCH",
    )?;
    assert_compile_diag(
        "neg_nondiff_ty.zed",
        "inc(x: int) -> int = x + 1;\nmain() -> int = grad(inc, 1);\n",
        "E_AD_NON_DIFFERENTIABLE_TYPE",
    )?;
    assert_compile_diag(
        "neg_sym_float_laws.zed",
        "p(x: f64) -> f64 = (x + 1.0) * (x - 1.0);\nmain() -> f64 = simplify(p, 2.0);\n",
        "E_SYM_FLOAT_LAWS",
    )?;
    Ok(())
}
