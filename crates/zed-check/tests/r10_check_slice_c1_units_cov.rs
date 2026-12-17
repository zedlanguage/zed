//! Coverage closure and soundness tests for `zed-check` Slice C1 Group B:
//! `facet_wire::units_lower` (`ad_units`, `ad_sig`, `ho_fn`, `ho_fn_sub`,
//! `walk_build`, `walk_call`, `rewrites`, and `units_lower`).

#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_check::facet_wire::check_unit_bodies;
use zed_check::unit_check::UnitCheckEnv;
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::FileId;
use zed_syntax::ast::ExprId;

fn run_units(src: &str) -> (zed_check::TypedUnit, Vec<zed_diag::DiagDoc>) {
    let mut interner = Interner::new();
    let (parsed, resolved, mut typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors on:\n{src}\n{:?}",
        parsed.errors
    );
    let Ok(mut env) = UnitCheckEnv::with_prelude(&mut interner) else {
        return (typed, Vec::new());
    };
    let diags = check_unit_bodies(
        &mut env,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut typed,
        &mut interner,
    );
    for idx in 0..resolved.defs.len() {
        let _ = typed.def_unit(DefId(idx as u32));
    }
    for idx in 0..parsed.arena.expr_count() {
        let _ = typed.expr_unit(ExprId(idx as u32));
    }
    (typed, diags)
}

#[test]
fn units_lower_ad_calculus_operators_and_vjp_cotangents() {
    let src = "\
1.0 with units(\"m\");
pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = t * (2.0 with units(\"m/s\"));
pos_assumed(t: f64 with assumedUnits(\"s\")) -> f64 with assumedUnits(\"m\") = t * (2.0 with assumedUnits(\"m/s\"));
unitless_ret(x: f64 with units(\"m\")) -> f64 = {
    y = x + x;
    1.0
};
energy(x: f64 with units(\"m\"), t: f64 with units(\"s\")) -> f64 with units(\"m\") =
    x + t * (1.0 with units(\"m/s\"));
vel_fn(t: f64 with units(\"s\")) -> f64 with units(\"m/s\") = {
    v = derivative(pos);
    v(t)
};
acc_fn(t: f64 with units(\"s\")) -> f64 with units(\"m/s^2\") = {
    a = derivative(derivative(pos));
    a(t)
};
assumed_diff(t: f64 with assumedUnits(\"s\")) = {
    d = derivative(pos_assumed);
    d(t)
};
int_fn(t: f64 with units(\"s\"), c: f64 with units(\"m*s\")) -> f64 with units(\"m*s\") = {
    p = integral(pos);
    p(t, c)
};
grad1_fn(t: f64 with units(\"s\")) -> f64 with units(\"m/s\") = {
    g = gradient(pos);
    g(t)
};
grad2_fn(x: f64 with units(\"m\"), t: f64 with units(\"s\")) -> (f64, f64 with units(\"m/s\")) = {
    g = gradient(energy);
    g(x, t)
};
jvp_fn(t: f64 with units(\"s\"), dt: f64 with units(\"s\")) -> (f64 with units(\"m\"), f64 with units(\"m\")) = {
    j = jvp(pos);
    j(t, dt)
};
hvp_fn(
    x: f64 with units(\"m\"),
    t: f64 with units(\"s\"),
    dx: f64 with units(\"m\"),
    dt: f64 with units(\"s\"),
) -> (f64, f64 with units(\"m/s\")) = {
    h = hvp(energy);
    h(x, t, dx, dt)
};
simp_exp_fn(t: f64 with units(\"s\")) -> f64 with units(\"m\") = {
    s = simplify(pos);
    e = expand(pos);
    c = collect(pos);
    s(t) + e(t) + c(t)
};
vjp1_fn(t: f64 with units(\"s\"), u: f64 with units(\"s\")) -> f64 with units(\"m\") = {
    r = vjp(pos, t, u);
    r[1]
};
vjp1_unk_fn(t: f64 with units(\"s\"), u: f64) = {
    r = vjp(pos, t, u);
    r[1]
};
vjp2_fn(x: f64 with units(\"m\"), t: f64 with units(\"s\"), u: f64 with units(\"s\")) -> f64 with units(\"m\") = {
    r = vjp(energy, x, t, u);
    r[1][1]
};
vjp_direct_fn(t: f64 with units(\"s\"), u: f64 with units(\"s\")) -> f64 with units(\"m\") =
    vjp(pos, t, u)[1];
vjp_pullback_fn(t: f64 with units(\"s\")) = vjp(pos, t);
vjp_bind_dest(t: f64 with units(\"s\"), u: f64 with units(\"s\")) -> f64 with units(\"m\") = {
    (y, dx) = vjp(pos, t, u);
    dx
};
vjp_local_fn(t: f64 with units(\"s\"), u: f64 with units(\"s\")) -> f64 with units(\"m\") = {
    g = vjp(pos);
    r = g(t, u);
    r[1]
};
pow_unit(x: f64 with units(\"m\")) -> f64 with units(\"m^2\") = x ^ 2;
plain_unitless(x: f64) -> f64 = x;
const_unit(x: f64) -> f64 with units(\"m\") = 1.0 with units(\"m\");
diff_unitless(x: f64) = {
    d1 = derivative(plain_unitless);
    d2 = derivative(const_unit);
    d3 = derivative((z: f64 with units(\"s\")) -> z * (2.0 with units(\"m/s\")));
    j_a = jvp(pos_assumed);
    (d1(x), d2(x), d3(1.0 with units(\"s\")), j_a(1.0 with assumedUnits(\"s\"), 1.0 with assumedUnits(\"s\")))
};
top_inferred = (1.0 with units(\"m\")) + (2.0 with units(\"m\"));
top_vel = derivative(pos);
dimless_ret(x: f64 with units(\"m\")) -> f64 with units(\"1\") = x / (1.0 with units(\"m\"));
top_dimless_d = derivative(dimless_ret);
lam_ad_fn(t: f64 with units(\"s\")) -> f64 with units(\"m/s\") = {
    rate = 3.0 with units(\"m/s\");
    rate_annot: f64 with units(\"m/s\") = 4.0 with units(\"m/s\");
    loc_sum = (1.0 with units(\"m\")) + (2.0 with units(\"m\"));
    loc_dimless = (2.0 with units(\"m\")) / (1.0 with units(\"m\"));
    f = (z: f64 with units(\"s\"), k: f64 = 1.0) -> {
        inner = (w: f64 = 1.0) -> w;
        z * rate + z * rate_annot + (0.0 with units(\"m\")) * inner(k) + loc_sum * loc_dimless
    };
    df = derivative(f);
    df2 = derivative((z: f64 with units(\"s\")) -> {
        sub = (w: f64 = 2.0) -> w;
        z * rate + z * rate_annot + (0.0 with units(\"m\")) * sub(1.0)
    });
    df3 = derivative((t: f64 with units(\"s\")) -> { _ = (t: f64 with units(\"m\")) -> t; t * rate_annot });
    df4 = derivative(@pure pos);
    p_alias = pos;
    df5 = derivative(p_alias);
    _ = derivative(1.0);
    _ = df4(t) + df5(t);
    df(t, 1.0) + df2(t) + df3(t)
};
";
    let (_typed, _diags) = run_units(src);
}

#[test]
fn units_lower_ad_point_and_log_unit_diagnostics() {
    let src = "\
temp(t: f64 with units(\"s\")) -> f64 with units(\"degC\") = 20.0 with units(\"degC\");
gain(t: f64 with units(\"log10(mW)\")) -> f64 with units(\"log10(mW)\") = t;
bad_int_pt(t: f64 with units(\"s\"), c: f64 with units(\"s\")) = {
    p = integral(temp);
    p(t, c)
};
bad_diff_log(t: f64 with units(\"log10(mW)\")) = {
    d = derivative(gain);
    d(t)
};
bad_jvp_log(t: f64 with units(\"log10(mW)\"), dt: f64 with units(\"log10(mW)\")) = {
    j = jvp(gain);
    j(t, dt)
};
bad_vjp_log(t: f64 with units(\"log10(mW)\"), u: f64) = {
    v = vjp(gain);
    v(t, u)
};
ok_diff_pt(t: f64 with units(\"s\")) = {
    d = derivative(temp);
    d(t)
};
";
    let (_typed, diags) = run_units(src);
    assert!(
        diags.len() >= 2,
        "expected >= 2 AD unit diagnostics for point integral & log diff, got {diags:?}"
    );
}

#[test]
fn units_lower_higher_order_fn_subtyping_and_nested_tuples() {
    let src = "\
scale(x: f64 with units(\"m\")) -> f64 with units(\"s\") = x / (2.0 with units(\"m/s\"));
f64.ho_meth(self, f: (f64 with units(\"m\")) -> f64 with units(\"s\")) -> f64 with units(\"s\") = f(1.0 with units(\"m\"));
plain_id(x: f64) -> f64 = x;
plain_unannot(x: f64) = x;
ho_ret_arrow(g: (f64) -> ((f64 with units(\"s\")) -> f64 with units(\"m\"))) -> f64 with units(\"m\") =
    g(1.0)(1.0 with units(\"s\"));
ho_ret_tup(g: (f64) -> (f64 with units(\"m\"), f64)) -> f64 with units(\"m\") =
    g(1.0)[0];
ho_of_ho(
    f: ((f64 with units(\"m\")) -> f64 with units(\"s\"), f64 with units(\"m\")) -> f64 with units(\"s\"),
    x: f64 with units(\"m\"),
) -> f64 with units(\"s\") = f(scale, x);
maybe_fn(flag: bool) -> ((f64 with units(\"m\")) -> f64 with units(\"s\")) | #none =
    if flag { scale } else { #none };
apply_unit(f: (f64 with units(\"m\")) -> f64 with units(\"s\") = scale, x: f64 with units(\"m\")) -> f64 with units(\"s\") =
    f(x);
apply_ho(g: ((f64 with units(\"m\")) -> f64 with units(\"s\")) -> f64 with units(\"m\")) -> f64 with units(\"m\") =
    g(scale);
ret_fn_unit() -> ((f64 with units(\"m\")) -> f64 with units(\"s\")) =
    (x: f64 with units(\"m\")) -> x / (1.0 with units(\"m/s\"));
nested_ret(x: f64 with units(\"m\"), t: f64 with units(\"s\")) -> (f64 with units(\"m\"), (f64 with units(\"s\"), f64 with units(\"m\"))) =
    (x, (t, x));
use_all(x: f64 with units(\"m\"), t: f64 with units(\"s\"), flag: bool) -> f64 with units(\"s\") = {
    p = nested_ret(x, t);
    loc = scale;
    f1: ((f64 with units(\"m\")) -> f64 with units(\"s\")) = if flag { scale } else { ret_fn_unit() };
    f2: ((f64 with units(\"m\")) -> f64 with units(\"s\")) = match flag {
        true -> scale,
        false -> (z: f64 with units(\"m\")) -> z / (3.0 with units(\"m/s\")),
    };
    f3: ((f64 with units(\"m\")) -> f64 with units(\"s\")) = { scale };
    f4: ((f64 with units(\"m\")) -> f64 with units(\"s\")) = maybe_fn(flag) else { #none -> scale };
    f5: ((f64 with units(\"m\")) -> f64 with units(\"s\")) = @pure scale;
    f_callee = apply_unit;
    _ = f_callee(scale, x);
    _ = ho_of_ho(apply_unit, x);
    f_if_callee = if flag { apply_unit } else { apply_unit };
    _ = f_if_callee(scale, x);
    _ = (if flag { apply_unit } else { apply_unit })(scale, x);
    f_blk: ((f64 with units(\"m\")) -> f64 with units(\"s\")) = { _ = 1; scale };
    _ = apply_unit(f_blk, x);
    _ = apply_unit(if flag { scale } else { ret_fn_unit() }, x);
    _ = (1.0).ho_meth(scale);
    _ = apply_unit(derivative((z: f64 with units(\"m\")) -> z * (1.0 with units(\"s/m\"))), x);
    _ = apply_unit(f5, x);
    _ = apply_ho((h: (f64 with units(\"m\")) -> f64 with units(\"s\")) -> {
        _ = h(x);
        x
    });
    _ = apply_unit(plain_id, x);
    _ = apply_unit(plain_unannot, x);
    _ = apply_unit(f4, x);
    _ = apply_unit(loc, x);
    _ = apply_unit(f1, p[0]);
    _ = apply_unit(f2, p[1][1]);
    _ = apply_unit(f3, x);
    _ = apply_ho((h: (f64 with units(\"m\")) -> f64 with units(\"s\")) -> x);
    p[1][0]
};
plain_pair(x: f64) -> (f64, f64) = (x, x);
unit_pair(x: f64 with units(\"m\")) -> (f64 with units(\"m\"), f64 with units(\"s\")) =
    (x, x / (1.0 with units(\"m/s\")));
wrong_pair(x: f64 with units(\"m\")) -> (f64 with units(\"s\"), f64 with units(\"m\")) =
    (x / (1.0 with units(\"m/s\")), x);
apply_pair(
    f: (f64 with units(\"m\")) -> (f64 with units(\"m\"), f64 with units(\"s\")),
    x: f64 with units(\"m\"),
) -> f64 with units(\"s\") = {
    (a, b) = f(x);
    b
};
destruct_nested(x: f64 with units(\"m\"), t: f64 with units(\"s\")) -> f64 with units(\"s\") = {
    (a, bc) = nested_ret(x, t);
    (b, c) = bc;
    b
};
bad_ho_mismatch(x: f64 with units(\"m\")) -> f64 with units(\"s\") = {
    wrong = (z: f64 with units(\"s\")) -> z;
    _ = apply_unit(wrong, x);
    _ = apply_pair(unit_pair, x);
    _ = apply_pair(wrong_pair, x);
    _ = apply_pair(plain_pair, x);
    apply_unit(scale, x)
};
";
    let (_typed, diags) = run_units(src);
    assert!(
        !diags.is_empty(),
        "expected HO unit mismatch diagnostic, got empty"
    );
}

#[test]
fn t04_arrow_names_sites_fn_ret_and_record_field_shape() {
    let src = "\
id(x: i64) -> i64 = x;
apply(cb: (x: i64) -> i64) -> i64 = cb(x: 1);
make_fn() -> (x: i64) -> i64 = id;
make_rec() -> { f: (x: i64) -> i64 } = { f: id };
use_rec(r: { f: (x: i64) -> i64 }) -> i64 = apply(r.f);
use_both() -> i64 = {
    a = apply(make_fn());
    b = use_rec(make_rec());
    if a == 0 { b } else { a }
};
";
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        !typed.diags.has_errors(),
        "expected named-arrow call on fn return and record field to typecheck: {:?}",
        typed.diags
    );

    let pun_src = "\
apply(cb: (x: i64) -> i64) -> i64 = cb(x: 1);
bad_pun() -> i64 = apply(cb:);
";
    let (_p2, _r2, typed2) = check_module_source(FileId(1), pun_src, &mut interner);
    assert!(typed2.diags.has_errors(), "unresolved pun arg must error");
}

#[test]
fn join3_custom_handlers_method_free_and_error_paths() {
    let src = "\
f_free_1(a: [int], b: [Utf8String]) =
    join3(a, b, #keep, #keep, #keep, (v) -> v, (va, vb) -> va, (v) -> 0);
f_free_k(a: [int], b: [Utf8String]) =
    join3(a, b, #assertEmpty, #keep, #keep, (k, v) -> k + v, (k, va, vb) -> k + va, (k, v) -> k);
f_lit() =
    join3([1, 2], [3, 4], #keep, #keep, #keep, (v) -> v, (va, vb) -> va + vb, (v) -> v);
f_meth_1(a: [int], b: [Utf8String]) =
    a.join3(b, #keep, #keep, #keep, (v) -> v, (va, vb) -> va, (v) -> 0);
f_meth_k(a: [int], b: [Utf8String]) =
    a.join3(b, #keep, #keep, #keep, (k, v) -> k + v, (k, va, vb) -> k + va, (k, v) -> k);
";
    let mut interner = Interner::new();
    let (p_ok, _, _t_ok) = check_module_source(FileId(0), src, &mut interner);
    assert!(p_ok.errors.is_empty(), "parse errors: {:?}", p_ok.errors);

    let src_bad = "\
bad_arity(a: [int], b: [Utf8String]) =
    join3(a, b, #keep);
bad_both_kind(a: [int], b: [Utf8String]) =
    join3(a, b, #keep, #keep, #keep, (v) -> v, 42, (v) -> 0);
bad_both_param(a: [int], b: [Utf8String]) =
    join3(a, b, #keep, #keep, #keep, (v) -> v, (va: Utf8String, vb: int) -> 0, (v) -> 0);
bad_left_param(a: [int], b: [Utf8String]) =
    join3(a, b, #keep, #keep, #keep, (v: Utf8String) -> 0, (va, vb) -> va, (v) -> 0);
bad_non_coll(a: int, b: int) =
    join3(a, b, #keep, #keep, #keep, (v) -> v, (va, vb) -> va, (v) -> 0);
";
    let (p_bad, _, t_bad) = check_module_source(FileId(1), src_bad, &mut interner);
    assert!(p_bad.errors.is_empty(), "parse errors: {:?}", p_bad.errors);
    assert!(
        t_bad.diags.len() >= 4,
        "expected >= 4 join3 error diagnostics, got {:?}",
        t_bad.diags
    );
}
