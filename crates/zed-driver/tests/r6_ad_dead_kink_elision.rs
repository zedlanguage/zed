//! End-to-end regression and 4-way differential parity tests for dead-kink
//! elision across `grad`, `jvp`, `vjp`, and `hvp` (`StrictIeee` mode) plus
//! negative controls proving live kinks still fail closed with `#notDifferentiable`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const HELPERS: &str = r#"
slope_is(v: f64 | #notDifferentiable, expected: f64, tol: f64) -> bool = match v {
    #notDifferentiable -> false,
    x -> {
        d = x - expected;
        (if d < 0.0 { -d } else { d }) <= tol
    },
};

is_nd(v: f64 | #notDifferentiable) -> bool = match v {
    #notDifferentiable -> true,
    _ -> false,
};

pair_slopes_are(
    v: (f64 | #notDifferentiable, f64 | #notDifferentiable) | #notDifferentiable,
    ex: f64,
    ey: f64,
    tol: f64,
) -> bool = match v {
    #notDifferentiable -> false,
    (gx, gy) -> slope_is(gx, ex, tol) && slope_is(gy, ey, tol),
};

pair_is_nd(
    v: (f64 | #notDifferentiable, f64 | #notDifferentiable) | #notDifferentiable,
) -> bool = match v {
    #notDifferentiable -> true,
    (gx, gy) -> is_nd(gx) && is_nd(gy),
};
"#;

fn assert_4way_bool_true(tag: &str, body: &str) -> TestRes {
    let src = format!("{HELPERS}\n{body}");
    let want = "bool:true";
    let rep =
        verify_differential_with_mode(tag, &src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, want, "{tag} kernel");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{tag} pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, want, "{tag} post-PE JIT");
    assert_eq!(rep.aot_canonical, want, "{tag} AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag} AOT ELF size {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn dead_abs_elided_across_grad_jvp_vjp_hvp_four_way_parity() -> TestRes {
    assert_4way_bool_true(
        "r6_ad_dead_abs_4way",
        r#"
dead_abs(x: f64) -> f64 {
    _d = abs(x);
    x * x
}

main() -> bool {
    j0_y, j0_dy = jvp(dead_abs, 0.0, 1.0);
    jn_y, jn_dy = jvp(dead_abs, -0.0, 1.0);
    v0_y, v0_dx = vjp(dead_abs, 0.0, 1.0);
    vn_y, vn_dx = vjp(dead_abs, -0.0, 1.0);
    slope_is(grad(dead_abs, 0.0), 0.0, 0.0)
        && slope_is(grad(dead_abs, -0.0), 0.0, 0.0)
        && slope_is(grad(dead_abs, 1.5), 3.0, 1.0e-12)
        && slope_is(j0_y, 0.0, 0.0) && slope_is(j0_dy, 0.0, 0.0)
        && slope_is(jn_y, 0.0, 0.0) && slope_is(jn_dy, 0.0, 0.0)
        && slope_is(v0_y, 0.0, 0.0) && slope_is(v0_dx, 0.0, 0.0)
        && slope_is(vn_y, 0.0, 0.0) && slope_is(vn_dx, 0.0, 0.0)
        && slope_is(hvp(dead_abs, 0.0, 1.0, kinks: #zero), 2.0, 1.0e-12)
        && slope_is(hvp(dead_abs, -0.0, 1.0, kinks: #zero), 2.0, 1.0e-12)
}
"#,
    )
}

#[test]
fn dead_minmax_ties_elided_across_grad_jvp_vjp_hvp_four_way_parity() -> TestRes {
    assert_4way_bool_true(
        "r6_ad_dead_minmax_4way",
        r#"
dead_minmax(x: f64, y: f64) -> f64 {
    _m1 = min(x, y);
    _m2 = max(x, y);
    x * x + y * y
}

main() -> bool {
    jm_y, jm_dy = jvp(dead_minmax, 2.0, 2.0, 1.0, 0.0);
    vm_y, vm_g = vjp(dead_minmax, 2.0, 2.0, 1.0);
    hm_x, hm_y = hvp(dead_minmax, 2.0, 2.0, 1.0, 0.0, kinks: #zero);
    pair_slopes_are(grad(dead_minmax, 2.0, 2.0), 4.0, 4.0, 1.0e-12)
        && pair_slopes_are(grad(dead_minmax, 0.0, 0.0), 0.0, 0.0, 0.0)
        && slope_is(jm_y, 8.0, 1.0e-12) && slope_is(jm_dy, 4.0, 1.0e-12)
        && slope_is(vm_y, 8.0, 1.0e-12)
        && pair_slopes_are(vm_g, 4.0, 4.0, 1.0e-12)
        && slope_is(hm_x, 2.0, 1.0e-12)
        && slope_is(hm_y, 0.0, 1.0e-12)
}
"#,
    )
}

#[test]
fn live_kinks_and_zero_scaled_kinks_still_fail_closed_four_way_parity() -> TestRes {
    assert_4way_bool_true(
        "r6_ad_live_kinks_neg_ctrl_4way",
        r#"
live_abs(x: f64) -> f64 = abs(x);

live_zero_scaled_abs(x: f64) -> f64 {
    y = 0.0 * abs(x);
    y + x * x
}

live_min(x: f64, y: f64) -> f64 = min(x, y);
live_max(x: f64, y: f64) -> f64 = max(x, y);

live_closure_kink(x: f64) -> f64 {
    f = (t: f64) -> abs(t);
    f(x)
}

live_array_kink(x: f64) -> f64 {
    xs = [abs(x), x * x];
    xs[0]
}

live_branch_kink(x: f64) -> f64 = if x >= 0.0 { abs(x) } else { x * x };

main() -> bool {
    _, lj_dy = jvp(live_abs, 0.0, 1.0);
    _, lv_dx = vjp(live_abs, 0.0, 1.0);
    _, lz_dx = vjp(live_zero_scaled_abs, 0.0, 1.0);
    is_nd(grad(live_abs, 0.0))
        && is_nd(grad(live_abs, -0.0))
        && is_nd(lj_dy)
        && is_nd(lv_dx)
        && is_nd(grad(live_zero_scaled_abs, 0.0))
        && is_nd(lz_dx)
        && pair_is_nd(grad(live_min, 2.0, 2.0))
        && pair_is_nd(grad(live_max, 2.0, 2.0))
        && is_nd(grad(live_closure_kink, 0.0))
        && is_nd(grad(live_array_kink, 0.0))
        && is_nd(grad(live_branch_kink, 0.0))
}
"#,
    )
}
