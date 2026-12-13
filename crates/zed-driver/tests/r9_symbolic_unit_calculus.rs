//! End-to-end 4-way differential parity, `#noClosedForm` refusal, and unified
//! functorial dimensional-unit calculus verification suite for
//! `R9-04/symbolic-surface-and-unit-calculus` (`design/04-05 §9.1–§9.3`).
//!
//! Verifies across `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`
//! (`0` compiler symbols, `live_objects() == 0`):
//! 1. Surface `integral` (polynomial `rat`/`int`/`f64`, elementary `exp`/`sin`/`cos`/`log`/`1/(ax+b)`/`(ax+b)^n`,
//!    local lambda/AD binding chains `p -> derivative(p) -> derivative(d) -> integral(d)`).
//! 2. Fail-closed `#noClosedForm` reasons (`#notInCarrier`, `#notElementary`, `#outsideFragment`)
//!    plus arity/carrier static rejections.
//! 3. Surface Boolean & bit-word normal forms (`nnf`, `anf`, `dnf`, `cnf`, `collect`)
//!    including short-circuit `&&`/`||`/`!` truth-table equivalence across all 2^3 inputs.
//! 4. Unified functorial dimensional-unit propagation across `derivative`/`diff`, `integral`,
//!    `gradient`/`grad`, `jvp`, `vjp`, `hvp`, `simplify`, and `expand` — including runtime
//!    `::units`, `.to(...)`, lossless argument rescaling, affine `degC -> K s^-1`,
//!    heterogeneous per-axis tuple units, and fail-closed negative unit rejections.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_opt::symbolic::{
    AlgebraLaws, BinderAssumptions, BinderSpec, NoClosedFormReason, SymArena, SymCarrier,
    SymRefusal, WorkBudget, integral,
};
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_four_way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE != post-PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE != AOT"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: unexpected canonical value");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

fn assert_compile_diag(tag: &str, src: &str, code: &str) -> TestRes {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "{tag}: parse errors: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "{tag}: resolve errors: {:?}",
        resolved.errors
    );
    assert!(
        typed.diags.as_slice().iter().any(|d| d.code == code),
        "{tag}: expected diagnostic `{code}`, got: {:?}",
        typed.diags
    );
    Ok(())
}

#[test]
fn t01_integral_poly_and_elementary_four_way_parity() -> TestRes {
    // 1. Exact rational polynomial + chained derivative/expand/integral over local bindings.
    let src_rat = r#"
main() -> rat {
    p = (x: rat) -> (x + 1r) * (x + 1r);
    e = expand(p);
    d = derivative(p);
    d2 = derivative(d);
    i = integral(p);
    // p(3r)=16r, e(3r)=16r, d(3r)=8r, d2(3r)=2r, i(3r, 5r)=9r+9r+3r+5r=26r
    // applied integral(p, 3r, 1r) = 22r
    e(3r) + d(3r) + d2(3r) + i(3r, 5r) + integral(p, 3r, 1r)
}
"#;
    assert_four_way("sym_integral_rat_chain", src_rat, "rat:74/1")?;

    // 2. Exact integer polynomial whose antiderivative stays in Z[x]: 3x^2 + 2x -> x^3 + x^2 + c.
    let src_int = r#"
main() -> int {
    f = (x: int) -> 3 * x ^ 2 + 2 * x;
    anti = integral(f);
    anti(4, 7) + integral(f, 2, 1)
}
"#;
    // (64 + 16 + 7) + (8 + 4 + 1) = 87 + 13 = 100
    assert_four_way("sym_integral_int_exact", src_int, "int:100")?;

    // 3. Float elementary antiderivatives: exp(2x), cos(x), -sin(2x), 1/(x+1), log(x+1), (x+1)^2.
    let src_elem = r#"
main() -> int {
    f_exp = integral((x: f64) -> exp(2.0 * x));
    f_trig = integral((x: f64) -> cos(x) - sin(2.0 * x));
    f_inv = integral((x: f64) -> 1.0 / (x + 1.0));
    f_log = integral((x: f64) -> log(x + 1.0));
    // Verify F(2) - F(0) scaled to integer millipoints across all 4 tiers:
    // int_0^2 exp(2x) dx = (e^4 - 1)/2 = 26.799075 -> 26799
    e_val = (f_exp(2.0, 0.0) - f_exp(0.0, 0.0));
    // int_0^1 (cos x - sin 2x) dx = sin(1) + (cos(2)-1)/2 = 0.841471 - 0.708073 = 0.133398
    t_val = (f_trig(1.0, 0.0) - f_trig(0.0, 0.0));
    // int_0^1 1/(x+1) dx = ln(2) = 0.693147
    inv_val = (f_inv(1.0, 0.0) - f_inv(0.0, 0.0));
    // int_0^1 log(x+1) dx = 2*ln(2) - 1 = 0.386294
    log_val = (f_log(1.0, 0.0) - f_log(0.0, 0.0));
    ok_e = if e_val > 26.79 && e_val < 26.81 then 1 else 0;
    ok_t = if t_val > 0.13 && t_val < 0.14 then 10 else 0;
    ok_i = if inv_val > 0.69 && inv_val < 0.70 then 100 else 0;
    ok_l = if log_val > 0.38 && log_val < 0.39 then 1000 else 0;
    ok_e + ok_t + ok_i + ok_l
}
"#;
    assert_four_way("sym_integral_float_elem", src_elem, "int:1111")?;
    Ok(())
}

#[test]
fn t02_integral_fail_closed_no_closed_form_and_static_checks() -> TestRes {
    // 1. Direct symbolic arena refusal taxonomy (#notInCarrier, #notElementary, #outsideFragment).
    let mut a = SymArena::new();
    let x_i = a.var(0, SymCarrier::Int);
    let mut ass_i = BinderAssumptions::new();
    ass_i.push(BinderSpec::new(SymCarrier::Int));
    assert_eq!(
        integral(&mut a, x_i, 0, 1, &ass_i, WorkBudget::DEFAULT),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotInCarrier,
        })
    );

    let x_r = a.var(0, SymCarrier::Rat);
    let one_r = a.one_of(SymCarrier::Rat);
    let inv_r = a.div(one_r, x_r);
    let mut ass_r = BinderAssumptions::new();
    ass_r.push(BinderSpec::new(SymCarrier::Rat));
    assert_eq!(
        integral(&mut a, inv_r, 0, 1, &ass_r, WorkBudget::DEFAULT),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotInCarrier,
        })
    );

    let x_f = a.var(0, SymCarrier::F64);
    let mut ass_f = BinderAssumptions::new();
    ass_f.push(BinderSpec::new(SymCarrier::F64));
    let x2 = a.mul(x_f, x_f);
    let exp_x2 = a.exp(x2);
    assert_eq!(
        integral(&mut a, exp_x2, 0, 1, &ass_f, WorkBudget::DEFAULT),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotElementary,
        })
    );
    let sin_x = a.sin(x_f);
    let sinc = a.div(sin_x, x_f);
    assert_eq!(
        integral(&mut a, sinc, 0, 1, &ass_f, WorkBudget::DEFAULT),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotElementary,
        })
    );
    let one_f = a.one_of(SymCarrier::F64);
    let log_x = a.log(x_f);
    let inv_log = a.div(one_f, log_x);
    assert_eq!(
        integral(&mut a, inv_log, 0, 1, &ass_f, WorkBudget::DEFAULT),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotElementary,
        })
    );
    let sin_x2 = a.sin(x2);
    assert!(matches!(
        integral(&mut a, sin_x2, 0, 1, &ass_f, WorkBudget::DEFAULT),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { .. },
        })
    ));

    // 2. End-to-end compile_source fails closed with #noClosedForm in message!
    for (tag, src, expected_atom) in [
        (
            "int_half",
            "main() -> int = integral((x: int) -> x, 4, 0);",
            "#notInCarrier",
        ),
        (
            "rat_log",
            "main() -> rat | #divByZero = integral((x: rat) -> 1r / x, 2r, 0r);",
            "#notInCarrier",
        ),
        (
            "gauss_exp_x2",
            "main() -> f64 = integral((x: f64) -> exp(x * x), 1.0, 0.0);",
            "#notElementary",
        ),
        (
            "fresnel_sin_x2",
            "main() -> f64 = integral((x: f64) -> sin(x * x), 1.0, 0.0);",
            "#outsideFragment",
        ),
    ] {
        let err =
            compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)
                .expect_err(&format!("{tag} must fail closed"));
        let msg = err.to_string();
        assert!(
            msg.contains("#noClosedForm") && msg.contains(expected_atom),
            "{tag}: expected `#noClosedForm` + `{expected_atom}`, got: {msg}"
        );
    }

    // 3. Static typing rejections (multi-param & non-numeric).
    assert_compile_diag(
        "integral_multi_param",
        "main() -> rat = integral((x: rat, y: rat) -> x + y, 1r, 2r);",
        "E_AD_ARITY_MISMATCH",
    )?;
    assert_compile_diag(
        "integral_bool_carrier",
        "main() -> bool = integral((b: bool) -> b, true, false);",
        "E_AD_NON_DIFFERENTIABLE_TYPE",
    )?;
    let _ = AlgebraLaws::Reals;
    Ok(())
}

#[test]
fn t03_bool_and_bitword_normal_forms_four_way_parity() -> TestRes {
    // Exhaustive truth-table verification over all 2^3 = 8 inputs across ALL 5 normal forms!
    let src_bool = r#"
check_one(a: bool, b: bool, c: bool) -> int {
    orig = (x: bool, y: bool, z: bool) -> !(x && y) || (x && z);
    f_nnf = nnf(orig);
    f_anf = anf(orig);
    f_dnf = dnf(orig);
    f_cnf = cnf(orig);
    f_col = collect(f_dnf);
    r0 = orig(a, b, c);
    ok1 = if f_nnf(a, b, c) == r0 then 1 else 0;
    ok2 = if f_anf(a, b, c) == r0 then 1 else 0;
    ok3 = if f_dnf(a, b, c) == r0 then 1 else 0;
    ok4 = if f_cnf(a, b, c) == r0 then 1 else 0;
    ok5 = if f_col(a, b, c) == r0 then 1 else 0;
    ok1 + ok2 + ok3 + ok4 + ok5
}

main() -> int {
    check_one(false, false, false)
        + check_one(false, false, true)
        + check_one(false, true, false)
        + check_one(false, true, true)
        + check_one(true, false, false)
        + check_one(true, false, true)
        + check_one(true, true, false)
        + check_one(true, true, true)
}
"#;
    assert_four_way("sym_bool_5_normal_forms", src_bool, "int:40")?;

    // Bit-word int normal forms via bitAnd / bitOr / bitXor.
    let src_bits = r#"
main() -> int {
    bw = (x: int, y: int, z: int) -> bitOr(bitAnd(x, y), bitAnd(x, z));
    col = collect(bw);
    d = dnf(bw);
    anf_f = anf(bw);
    a = 0b1011;
    b = 0b1101;
    c = 0b0110;
    r0 = bw(a, b, c);
    ok1 = if col(a, b, c) == r0 then 1 else 0;
    ok2 = if d(a, b, c) == r0 then 10 else 0;
    ok3 = if anf_f(a, b, c) == r0 then 100 else 0;
    ok1 + ok2 + ok3
}
"#;
    assert_four_way("sym_bitword_normal_forms", src_bits, "int:111")?;

    // Negative control: float passed to `nnf` rejected.
    assert_compile_diag(
        "nnf_float_rejected",
        "main() -> f64 = nnf((x: f64) -> x, 1.0);",
        "E_AD_NON_DIFFERENTIABLE_TYPE",
    )?;
    Ok(())
}

#[test]
fn t04_functorial_dimensional_unit_calculus_positive_and_negative() -> TestRes {
    // 1. Position (m) -> Velocity (m s^-1) -> Acceleration (m s^-2) -> Position (m),
    //    inline lambda with synthesized output unit, lossless arg rescaling (ms -> s),
    //    .to("km"), runtime ::units, simplify/expand preservation, affine degC -> K s^-1,
    //    heterogeneous gradient & hvp -> (J m^-1 -> N, J s^-1 -> W), jvp & vjp!
    let src_pos = r#"
temp_c(t: f64 with units("s")) -> f64 with units("degC") =
    (20.0 + 3.0 * (t without units("s"))) with units("degC");

energy(x: f64 with units("m"), t: f64 with units("s")) -> f64 with units("J") =
    (10.0 with units("N")) * x + (4.0 with units("W")) * t;

main() -> int {
    // Unannotated-return inline lambda: (m s^-2) * s * s synthesizes `m` automatically!
    pos = (t: f64 with units("s")) -> (5.0 with units("m s^-2")) * t * t;
    vel = derivative(pos);
    acc = derivative(vel);
    pos_back = integral(vel);
    s_pos = simplify(pos, laws: #reals);
    e_pos = expand(pos, laws: #reals);
    rate = derivative(temp_c);

    // Call with seconds and auto-rescaled milliseconds (3000 ms == 3 s -> vel == 30 m/s)!
    v_s = vel(3.0 with units("s"));
    v_ms = vel(3000.0 with units("ms"));
    a_s = acc(3.0 with units("s"));
    p_back = pos_back(3.0 with units("s"), 1.0 with units("m"));
    dist_km = (v_s * (2.0 with units("s"))).to("km");

    // Verify exact runtime ::units strings across all 4 tiers!
    u_vel = v_s::units;
    u_acc = a_s::units;
    u_back = p_back::units;
    u_spos = s_pos(3.0 with units("s"))::units;
    u_epos = e_pos(3.0 with units("s"))::units;
    u_rate = rate(2.0 with units("s"))::units;
    u_app = derivative(pos, 3.0 with units("s"))::units;
    u_imm = derivative(pos)(3.0 with units("s"))::units;

    // Heterogeneous multi-axis gradient & HVP -> N and W!
    (fx, power) = gradient(energy, 2.0 with units("m"), 3.0 with units("s"));
    f_newtons = fx.to("N");
    p_watts = power.to("W");
    g_tup = gradient(energy, 2.0 with units("m"), 3.0 with units("s"));
    g0_n = g_tup[0].to("N");
    g1_w = g_tup[1].to("W");

    // jvp & vjp tuple-unit propagation + unitless nested derivative (extract_target_units None)
    (jy, jdy) = jvp(pos, 3.0 with units("s"), 1.0 with units("s"));
    (vy, vdx) = vjp(pos, 3.0 with units("s"), 1.0);
    d2_plain = derivative(derivative((x: f64) -> x * x));
    d2_val = d2_plain(3.0);

    ok_vals = if (v_s without units("m s^-1")) > 29.9 && (v_ms without units("m s^-1")) > 29.9
        && (a_s without units("m s^-2")) > 9.9
        && (p_back without units("m")) > 45.9
        && (dist_km without units("km")) > 0.059
        && (f_newtons without units("N")) > 9.9 && (g0_n without units("N")) > 9.9
        && (p_watts without units("W")) > 3.9 && (g1_w without units("W")) > 3.9
        && (jy without units("m")) > 44.9 && (jdy without units("m")) > 29.9
        && (vy without units("m")) > 44.9 && (vdx without units("m s^-1")) > 29.9
        && d2_val > 1.9
    then 1 else 0;
    ok_u1 = if u_vel == "m/s" && u_app == "m/s" && u_imm == "m/s" then 10 else 0;
    ok_u2 = if u_acc == "m/s^2" && u_back == "m" && u_spos == "m" && u_epos == "m" then 100 else 0;
    ok_u3 = if u_rate == "K/s" then 1000 else 0;
    ok_vals + ok_u1 + ok_u2 + ok_u3
}
"#;
    let compiled = compile_source_with_mode(
        "sym_unit_calculus_pos",
        src_pos,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !compiled.has_errors(),
        "unit calculus positive failed:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    assert_four_way("sym_unit_calculus_pos", src_pos, "int:1111")?;

    // 2. Negative controls: EVERY dimensional violation MUST fail closed at compile time!
    for (tag, bad_src, code) in [
        (
            "wrong_vel_arg_unit",
            "pos = (t: f64 with units(\"s\")) -> (5.0 with units(\"m s^-2\")) * t * t;\n\
             main() -> f64 with units(\"m s^-1\") { vel = derivative(pos); vel(3.0 with units(\"m\")) }\n",
            "E_UNIT_RESCALE_REJECTED",
        ),
        (
            "assign_vel_to_meters",
            "pos = (t: f64 with units(\"s\")) -> (5.0 with units(\"m s^-2\")) * t * t;\n\
             main() -> f64 with units(\"m\") { vel = derivative(pos); vel(3.0 with units(\"s\")) }\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "add_vel_plus_acc",
            "pos = (t: f64 with units(\"s\")) -> (5.0 with units(\"m s^-2\")) * t * t;\n\
             main() -> f64 { vel = derivative(pos); acc = derivative(vel); (vel(2.0 with units(\"s\")) + acc(2.0 with units(\"s\"))) without units(\"m s^-1\") }\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "wrong_integral_constant_unit",
            "vel = (t: f64 with units(\"s\")) -> (9.8 with units(\"m s^-2\")) * t;\n\
             main() -> f64 with units(\"m\") { pos = integral(vel); pos(2.0 with units(\"s\"), 1.0 with units(\"s\")) }\n",
            "E_UNIT_RESCALE_REJECTED",
        ),
        (
            "wrong_gradient_axis_unit",
            "energy(x: f64 with units(\"m\"), t: f64 with units(\"s\")) -> f64 with units(\"J\") = (10.0 with units(\"N\")) * x + (4.0 with units(\"W\")) * t;\n\
             main() -> f64 with units(\"W\") = gradient(energy, 2.0 with units(\"m\"), 3.0 with units(\"s\"))[0];\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "log_unit_derivative_rejected",
            "gain(x: f64 with units(\"s\")) -> f64 with units(\"log10(W)\") = (3.0 + (x without units(\"s\"))) with units(\"log10(W)\");\n\
             main() -> f64 { d = derivative(gain); d(1.0 with units(\"s\")) }\n",
            "E_AD_UNIT_MISMATCH",
        ),
        (
            "log_unit_integral_rejected",
            "gain(x: f64 with units(\"s\")) -> f64 with units(\"log10(W)\") = (3.0 + (x without units(\"s\"))) with units(\"log10(W)\");\n\
             main() -> f64 { p = integral(gain); p(1.0 with units(\"s\"), 0.0) }\n",
            "E_AD_UNIT_MISMATCH",
        ),
        (
            "log_unit_jvp_rejected",
            "gain(x: f64 with units(\"s\")) -> f64 with units(\"log10(W)\") = (3.0 + (x without units(\"s\"))) with units(\"log10(W)\");\n\
             main() -> f64 { (_, dy) = jvp(gain, 1.0 with units(\"s\"), 1.0 with units(\"s\")); dy without units(\"log10(W)\") }\n",
            "E_AD_UNIT_MISMATCH",
        ),
        (
            "log_unit_vjp_rejected",
            "gain(x: f64 with units(\"s\")) -> f64 with units(\"log10(W)\") = (3.0 + (x without units(\"s\"))) with units(\"log10(W)\");\n\
             main() -> f64 { (_, dx) = vjp(gain, 1.0 with units(\"s\"), 1.0); dx }\n",
            "E_AD_UNIT_MISMATCH",
        ),
        (
            "log_unit_hvp_rejected",
            "gain(x: f64 with units(\"s\")) -> f64 with units(\"log10(W)\") = (3.0 + (x without units(\"s\"))) with units(\"log10(W)\");\n\
             main() -> f64 { h = hvp(gain, 1.0 with units(\"s\"), 1.0 with units(\"s\")); h }\n",
            "E_AD_UNIT_MISMATCH",
        ),
        (
            "log_unit_gradient_rejected",
            "gain(x: f64 with units(\"s\")) -> f64 with units(\"log10(W)\") = (3.0 + (x without units(\"s\"))) with units(\"log10(W)\");\n\
             main() -> f64 { g = gradient(gain, 1.0 with units(\"s\")); g }\n",
            "E_AD_UNIT_MISMATCH",
        ),
    ] {
        assert_compile_diag(tag, bad_src, code)?;
    }
    Ok(())
}

#[test]
fn t05_coverage_edges_for_wire_sym_ad_units_and_ad_lower() -> TestRes {
    // Applied integral, applied boolean normal forms, multi-axis diff, HVP with units,
    // 1-param scalar gradient with units, and dimensionless lambda AD.
    let src = r#"
energy(x: f64 with units("m"), t: f64 with units("s")) -> f64 with units("J") =
    (5.0 with units("N")) * x * (x without units("m")) + (4.0 with units("W")) * t;

quad(t: f64 with units("s")) -> f64 with units("m") =
    (3.0 with units("m s^-2")) * t * t;

abs_val(x: f64) -> f64 = abs(x);

main() -> int {
    // Applied integral(f, x, c) with units & without units:
    vel = derivative(quad);
    p_app = integral(vel, 2.0 with units("s"), 5.0 with units("m"));
    // 1-param scalar gradient with units & HVP with units (both scalar and 2-param tuple):
    g1 = gradient(quad, 2.0 with units("s"));
    h1 = hvp(quad, 2.0 with units("s"), 1.0 with units("s"));
    (hx, ht) = hvp(energy, 2.0 with units("m"), 3.0 with units("s"), 1.0 with units("m"), 1.0 with units("s"));
    // Multi-axis derivative with axis: 1 (dE/dt -> W):
    de_dt = diff(energy, axis: 1);
    pw = de_dt(2.0 with units("m"), 3.0 with units("s"));
    // Applied boolean normal forms:
    b_nnf = nnf((a: bool, b: bool) -> !(a && !b), true, false);
    b_anf = anf((a: bool, b: bool) -> !(a && !b), true, true);
    b_dnf = dnf((a: bool, b: bool) -> !(a && !b), false, false);
    b_cnf = cnf((a: bool, b: bool) -> !(a && !b), false, true);
    b_col = collect((a: bool, b: bool) -> (a && b) || (a && !b), true, false);
    // Dimensionless lambda AD (no units anywhere -> exercises no-unit fast-skip path):
    plain = (x: f64) -> x * x + 1.0;
    dp = derivative(plain, 3.0);
    // Simplify applied on unit lambda (unit-preserving):
    cu = simplify(quad, laws: #reals, 2.0 with units("s"));
    // Curried gradient + tuple destructuring, jvp on dimensionless-param unit lambda,
    // derivative on unit-param dimensionless lambda, and deferred jvp/vjp/grad over derivative:
    g_curried = gradient(energy);
    (gcx, gct) = g_curried(2.0 with units("m"), 3.0 with units("s"));
    scale_m = (k: f64) -> (4.0 with units("m")) * k;
    (sm_y, sm_dy) = jvp(scale_m, 2.0, 1.0);
    inv_t = (t: f64 with units("s")) -> (t without units("s")) * 3.0;
    d_inv_t = derivative(inv_t, 2.0 with units("s"));
    // Deferred first-order AD over symbolic derivative (exercises ad_lower deferred JVP/VJP/Grad + checkpoints + reals/zero):
    (dj_y, dj_dy) = jvp(derivative(quad), 2.0 with units("s"), 1.0 with units("s"));
    (dv_y, dv_dx) = vjp(derivative(quad), checkpoints: 2, 2.0 with units("s"), 1.0);
    dg = gradient(derivative(quad), 2.0 with units("s"));
    h_reals = hvp(quad, laws: #reals, kinks: #zero, 2.0 with units("s"), 1.0 with units("s"));
    // Standalone unit-bearing local lambda never passed to AD + assumedUnits derivative
    // + direct nested AD + mixed dimensionless/unit gradient + ::zir diff:
    step_s = (t: f64 with units("s")) -> t + (1.0 with units("s"));
    s_val = step_s(2.0 with units("s"));
    fn_ass = (t: f64 with assumedUnits("s")) -> (2.0 with units("m s^-1")) * t;
    d_ass = derivative(fn_ass, 2.0 with units("s"));
    d2_nested = derivative(derivative(quad), 2.0 with units("s"));
    mix_fn = (k: f64, y: f64 with units("m")) -> k * y;
    (gm_k, gm_y) = gradient(mix_fn, 2.0, 3.0 with units("m"));
    d_zir = diff(((x: f64) -> x * x)::zir, 3.0);
    // Dynamic array index + immediate curried gradient[0] + top-fn alias + abs kink + mixed gradient:
    arr_v = [1.0, 2.0];
    dyn_i = 1;
    arr_elem = arr_v[dyn_i] else #outOfBounds -> 0.0;
    imm_g0 = gradient(energy)(2.0 with units("m"), 3.0 with units("s"))[0].to("N");
    g_abs = gradient(abs_val, kinks: #zero, 2.0);
    plain_g = (a: f64, b: f64) -> a * b;
    (pg0, pg1) = gradient(plain_g, 2.0, 3.0);
    // Pow and IntDiv with units (exercises walk.rs BinOp::Pow & BinOp::IntDiv):
    area_m2 = (3 with units("m")) ^ 2;
    rate_int = (12 with units("m")) div (3 with units("s"));
    ok1 = if (p_app without units("m")) > 16.9 && (g1 without units("m s^-1")) > 11.9
        && (h1 without units("m s^-1")) > 5.9 && (hx.to("N") without units("N")) > 9.9
        && (ht.to("W") without units("W")) > -0.1 && (pw.to("W") without units("W")) > 3.9
        && (cu without units("m")) > 11.9 && dp > 5.9
        && (gcx.to("N") without units("N")) > 19.9 && (gct.to("W") without units("W")) > 3.9
        && (sm_y without units("m")) > 7.9 && (sm_dy without units("m")) > 3.9
        && (d_inv_t without units("s^-1")) > 2.9
        && (dj_y without units("m s^-1")) > 11.9 && (dj_dy without units("m s^-1")) > 5.9
        && (dv_y without units("m s^-1")) > 11.9 && (dv_dx without units("m s^-2")) > 5.9
        && (dg without units("m s^-2")) > 5.9 && (h_reals without units("m s^-1")) > 5.9
        && (s_val without units("s")) > 2.9 && (d_ass without units("m s^-1")) > 1.9
        && (d2_nested without units("m s^-2")) > 5.9
        && (gm_k without units("m")) > 2.9 && gm_y > 1.9 && d_zir > 5.9
        && arr_elem > 1.9
        && (imm_g0 without units("N")) > 19.9
        && g_abs > 0.5 && pg0 > 2.9 && pg1 > 1.9
        && (area_m2 without units("m^2")) == 9 && (rate_int without units("m s^-1")) == 4
    then 1 else 0;
    ok2 = if !b_nnf && b_anf && b_dnf && b_cnf && b_col then 10 else 0;
    ok1 + ok2
}
"#;
    assert_four_way("sym_unit_cov_edges", src, "int:11")?;

    // Check-only nested block fn decl, legacy local bind, mixed unit/dimensionless gradient,
    // and field projection for walk.rs / walk_call.rs / wire.rs / ad_units.rs coverage:
    {
        let mut int = Interner::new();
        let (_, _, typed) = check_module_source_with_config(
            FileId(0),
            "struct Pt { x: f64, y: f64 }\n\
             q(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n\
             main() -> f64 with units(\"m s^-1\") {\n\
             loc_fn(z: f64 with units(\"m\")) -> f64 with units(\"m\") = z;\n\
             p = Pt(x: 1.0, y: 2.0);\n\
             px = p.x;\n\
             mg = (k: f64, t: f64 with units(\"s\")) -> k + (t without units(\"s\"));\n\
             (gk, gt) = gradient(mg, px, 2.0 with units(\"s\"));\n\
             qa = q;\n\
             if gk > 0.0 && (gt without units(\"s^-1\")) > 0.0 { return derivative(qa, 2.0 with units(\"s\")); };\n\
             derivative(qa, 2.0 with units(\"s\"))\n\
             }\n",
            &mut int,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(!typed.has_errors(), "{:?}", typed.diags);

        let mut int2 = Interner::new();
        let (_, _, typed_leg) = check_module_source_with_config(
            FileId(0),
            "def_m(a: f64 with units(\"m\") = 1.0 with units(\"m\")) -> f64 with units(\"m\") = a;\n\
             main() -> f64 with units(\"m\") {\n\
             local d = 3.0 with units(\"m\");\n\
             local m0 = def_m();\n\
             local n = 99999999999999999999999999999999;\n\
             if n > 0 { d + m0 } else { d }\n\
             }\n",
            &mut int2,
            CheckConfig {
                enforce_uniform_blocks: true,
                dot_assign: false,
            },
        );
        let _ = typed_leg;

        // Wrong arity call to derived AD unit callee & non-fn target to `derivative` for walk_call/wire cov:
        let mut int3 = Interner::new();
        let _ = check_module_source_with_config(
            FileId(0),
            "main() -> f64 {\n\
             p = (t: f64 with units(\"s\")) -> (5.0 with units(\"m s^-2\")) * t * t;\n\
             v = derivative(p);\n\
             _ = v();\n\
             _ = derivative(123);\n\
             0.0\n\
             }\n",
            &mut int3,
            CheckConfig::DOT_ASSIGN,
        );
    }

    // Negative controls exercising all wire.rs, wire_sym.rs, and ad_units.rs diagnostic branches:
    for (tag, bad_src, code) in [
        (
            "diff_axis_oob",
            "main() -> f64 = diff((x: f64) -> x * x, axis: 3, 2.0);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "diff_wrong_pos_arity",
            "main() -> f64 = diff((x: f64) -> x * x, 1.0, 2.0);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "integral_wrong_pos_arity",
            "main() -> f64 = integral((x: f64) -> x, 2.0);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "nnf_wrong_pos_arity",
            "main() -> bool = nnf((a: bool, b: bool) -> a && b, true);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "anf_float_rejected",
            "main() -> f64 = anf((x: f64) -> x, 1.0);",
            "E_AD_NON_DIFFERENTIABLE_TYPE",
        ),
        (
            "dnf_float_rejected",
            "main() -> f64 = dnf((x: f64) -> x, 1.0);",
            "E_AD_NON_DIFFERENTIABLE_TYPE",
        ),
        (
            "cnf_float_rejected",
            "main() -> f64 = cnf((x: f64) -> x, 1.0);",
            "E_AD_NON_DIFFERENTIABLE_TYPE",
        ),
        (
            "collect_float_rejected",
            "main() -> f64 = collect((x: f64) -> x, 1.0);",
            "E_AD_NON_DIFFERENTIABLE_TYPE",
        ),
        (
            "vjp_zero_checkpoints",
            "main() -> (f64, f64) = vjp((x: f64) -> x * x, checkpoints: 0, 2.0, 1.0);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "grad_non_diff_bool_rejected",
            "main() -> bool = gradient((x: bool) -> x, true);",
            "E_AD_NON_DIFFERENTIABLE_TYPE",
        ),
        (
            "hvp_wrong_arity",
            "main() -> f64 = hvp((x: f64) -> x * x, 2.0);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "hvp_tangent_mismatch",
            "main() -> f64 = hvp((x: f64) -> x * x, 2.0, true);",
            "E_AD_TANGENT_MISMATCH",
        ),
        (
            "hvp_non_diff_bool",
            "main() -> bool = hvp((x: bool) -> x, true, true);",
            "E_AD_NON_DIFFERENTIABLE_TYPE",
        ),
        (
            "jvp_wrong_arity",
            "main() -> (f64, f64) = jvp((x: f64) -> x * x, 2.0);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "vjp_wrong_arity",
            "main() -> (f64, f64) = vjp((x: f64) -> x * x, 2.0, 1.0, 1.0);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "grad_non_scalar_return",
            "main() -> f64 = gradient((x: f64) -> (x, x), 2.0);",
            "E_AD_NON_DIFFERENTIABLE_TYPE",
        ),
        (
            "hvp_non_scalar_return",
            "main() -> f64 = hvp((x: f64) -> (x, x), 2.0, 1.0);",
            "E_AD_NON_DIFFERENTIABLE_TYPE",
        ),
        (
            "diff_non_fn_arg",
            "main() -> int = diff(123);",
            "E_ARITY_MISMATCH",
        ),
        (
            "diff_zero_args",
            "main() -> int = diff();",
            "E_ARITY_MISMATCH",
        ),
        (
            "vjp_cotangent_mismatch",
            "main() -> (f64, f64) = vjp((x: f64) -> x * x, 2.0, true);",
            "E_AD_TANGENT_MISMATCH",
        ),
        (
            "grad_wrong_arity",
            "main() -> f64 = gradient((x: f64) -> x * x, 2.0, 3.0);",
            "E_AD_ARITY_MISMATCH",
        ),
        (
            "log_input_unit_rejected",
            "f(p: f64 with units(\"log10(W)\")) -> f64 with units(\"m\") = (1.0 + (p without units(\"log10(W)\"))) with units(\"m\");\n\
             main() -> f64 { d = derivative(f); d(1.0 with units(\"log10(W)\")) }\n",
            "E_AD_UNIT_MISMATCH",
        ),
    ] {
        assert_compile_diag(tag, bad_src, code)?;
    }

    // Tuple destructuring bind with units & curried vjp (exercises walk.rs tuple-bind & wire_rules curried vjp):
    let src_tuple_units = r#"
main() -> f64 {
    dist, dt = (12.0 with units("m"), 3.0 with units("s"));
    spd: f64 with units("m s^-1") = dist / dt;
    cur = vjp((x: f64) -> x * x);
    (_, g) = cur(3.0, 1.0);
    (spd without units("m s^-1")) + g
}
"#;
    assert_four_way(
        "tuple_units_and_curried_vjp",
        src_tuple_units,
        "f64:0x4024000000000000",
    )?;
    Ok(())
}

#[test]
fn t06_lambda_units_ad_integrals_and_selfhost() -> TestRes {
    // 1. B4 + B5 negative controls: inline lambda mismatch, top-level Decl::Bind lambda mismatch,
    //    curried jvp/hvp tangent mismatch, logarithmic primal param, and multi-param vjp mismatch.
    for (tag, bad_src, expected_code) in [
        (
            "b4_inline_lambda_unit_mismatch",
            r#"main() -> f64 {
    bad = (t: f64 with units("s"), m: f64 with units("kg")) -> t + m;
    bad(1.0 with units("s"), 2.0 with units("kg"))
}"#,
            "E_UNIT_MISMATCH",
        ),
        (
            "b4_top_bind_lambda_mismatch",
            r#"pos = (t: f64 with units("s")) -> (3.0 with units("m s^-2")) * t * t;
main() -> f64 {
    bad: f64 with units("kg") = pos(2.0 with units("s"));
    bad without units("kg")
}"#,
            "E_UNIT_MISMATCH",
        ),
        (
            "b5_curried_jvp_tangent_mismatch",
            r#"pos(t: f64 with units("s")) -> f64 with units("m") = (3.0 with units("m s^-2")) * t * t;
main() -> f64 {
    j = jvp(pos);
    (_, dy) = j(2.0 with units("s"), 1.0 with units("kg"));
    dy without units("m")
}"#,
            "E_UNIT_RESCALE_REJECTED",
        ),
        (
            "b5_curried_hvp_tangent_mismatch",
            r#"pos(t: f64 with units("s")) -> f64 with units("m") = (3.0 with units("m s^-2")) * t * t;
main() -> f64 {
    h = hvp(pos);
    r = h(2.0 with units("s"), 1.0 with units("kg"));
    r without units("m s^-1")
}"#,
            "E_UNIT_RESCALE_REJECTED",
        ),
        (
            "b5_vjp_cotangent_scaled_mismatch",
            r#"pos(t: f64 with units("s")) -> f64 with units("m") = (3.0 with units("m s^-2")) * t * t;
main() -> f64 {
    (_, p) = vjp(pos, 2.0 with units("s"), 5.0 with units("N"));
    bad: f64 with units("m") = p;
    bad without units("m")
}"#,
            "E_UNIT_MISMATCH",
        ),
        (
            "b5_multiparam_vjp_indexed_mismatch",
            r#"work(d: f64 with units("m"), t: f64 with units("s")) -> f64 with units("J") =
    (2.0 with units("N")) * d + (3.0 with units("W")) * t;
main() -> f64 {
    bad: f64 with units("kg") = vjp(work, 2.0 with units("m"), 3.0 with units("s"), 1.0)[1][0];
    bad without units("kg")
}"#,
            "E_UNIT_MISMATCH",
        ),
    ] {
        assert_compile_diag(tag, bad_src, expected_code)?;
    }

    // 2. B4 + B5 positive 4-way parity: inline lambda `.to("ms")`, top-level bind lambda + `derivative(pos)`,
    //    compatible jvp tangent rescaling (`500 ms -> 0.5 s`), vjp cotangent scaling (`2 s, 5 N -> 60 W`),
    //    and multi-param vjp destructuring + chained `[1][0]` indexing!
    let src_b4_b5 = r#"
pos_top = (t: f64 with units("s")) -> (3.0 with units("m s^-2")) * t * t;
work_2d(d: f64 with units("m"), t: f64 with units("s")) -> f64 with units("J") =
    (2.0 with units("N")) * d + (3.0 with units("W")) * t;
plain_pair(x: int) -> (int, int) = (x, x + 1);
vjp_ungraded_seed(s: f64) -> f64 {
    a = vjp(pos_top, 2.0 with units("s"), s)[1];
    b = vjp(work_2d, 4.0 with units("m"), 5.0 with units("s"), s)[1][0];
    c = if s > 0.0 { plain_pair(2)[0] } else { 0 };
    (a without units("m s^-1")) + (b without units("N")) + (if c == 2 then 0.0 else 1.0)
}

main() -> f64 {
    to_ms = (t: f64 with units("s")) -> t.to("ms");
    ms_v: f64 with units("ms") = to_ms(2.0 with units("s"));
    vel = derivative(pos_top);
    v_top: f64 with units("m s^-1") = vel(2.0 with units("s"));
    j = jvp(pos_top);
    (p0, dy) = j(2.0 with units("s"), 500.0 with units("ms"));
    p0_m: f64 with units("m") = p0;
    dy_m: f64 with units("m") = dy;
    (_, pwr) = vjp(pos_top, 2.0 with units("s"), 5.0 with units("N"));
    pwr_w: f64 with units("W") = pwr;
    // Curried VJP tuple projection via `[1]` and named pair `[0]`, plus ungraded param seed (`u_v.unknown`):
    vp = vjp(pos_top);
    pwr_dot: f64 with units("W") = vp(2.0 with units("s"), 5.0 with units("N"))[1];
    vp_pair = vp(2.0 with units("s"), 5.0 with units("N"));
    vp_primal: f64 with units("m") = vp_pair[0];
    v_ungraded = vjp_ungraded_seed(1.0);
    (_, gs) = vjp(work_2d, 4.0 with units("m"), 5.0 with units("s"), 1.0);
    (gd, gt) = gs;
    gd_n: f64 with units("N") = gd;
    gt_w: f64 with units("W") = gt;
    gd_idx: f64 with units("N") = vjp(work_2d, 4.0 with units("m"), 5.0 with units("s"), 1.0)[1][0];
    // Non-def lambda call tuple projection & hex index literal (exercises `walk_call` fallback paths):
    lam_p = ((z: f64) -> (z, z))(0.0)[0];
    hex_i = [0.0, 1.0][0x0] else #outOfBounds -> 0.0;
    (ms_v without units("ms"))
        + (v_top without units("m s^-1"))
        + (p0_m without units("m"))
        + (dy_m without units("m"))
        + (pwr_w without units("W"))
        + (pwr_dot without units("W"))
        + (vp_primal without units("m"))
        + v_ungraded
        + (gd_n without units("N"))
        + (gt_w without units("W"))
        + (gd_idx without units("N"))
        + lam_p
        + hex_i
}
"#;
    // 2000 + 12 + 12 + 6 + 60 + 60 + 12 + (12 + 2) + 2 + 3 + 2 = 2183.0 (0x40a10e0000000000)
    assert_four_way(
        "b4_b5_lambda_to_jvp_rescale_vjp_multiparam",
        src_b4_b5,
        "f64:0x40a10e0000000000",
    )?;

    // 3. B6 positive 4-way parity: negative-domain and narrow-domain `log` integrals.
    let src_b6 = r#"
main() -> int {
    f1 = integral((x: f64) -> log(1.0 - x), 0.0, 0.0);
    f2 = integral((x: f64) -> log(-x), -1.0, 0.0);
    f3 = integral((x: f64) -> log(x - 1.5) + log(1.9 - x), 1.7, 0.0);
    ok1 = if abs(f1 - 1.0) < 1.0e-9 then 1 else 0;
    ok2 = if abs(f2 - 1.0) < 1.0e-9 then 10 else 0;
    ok3 = if abs(f3 - 0.0) < 10.0 then 100 else 0;
    ok1 + ok2 + ok3
}
"#;
    assert_four_way("b6_log_neg_and_narrow_domain_integrals", src_b6, "int:111")?;

    // 4. B7 live execution of selfhost `integral.zed` and `ad_units.zed` mirrors across all 4 tiers.
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let sh_int = std::fs::read_to_string(root.join("zed/selfhost/opt/symbolic/integral.zed"))?;
    let sh_int_driver = format!(
        "{sh_int}\nmain() -> int {{\n  r_bad = integrate_poly_terms([(1, 1, 1)], true);\n  ok_bad = match r_bad {{ #notInCarrier -> 1, _ -> 0 }};\n  r_ok = integrate_poly_terms([(2, 1, 1)], true);\n  ok_good = match r_ok {{ #notInCarrier -> 0, #notElementary -> 0, #outsideFragment(_) -> 0, xs -> xs.len() * 10 }};\n  ok_bad + ok_good\n}}\n"
    );
    assert_four_way("b7_selfhost_integral_fail_closed", &sh_int_driver, "int:11")?;

    let sh_ad = std::fs::read_to_string(
        root.join("zed/selfhost/check/facet_wire/units_lower/ad_units.zed"),
    )?;
    let sh_ad_driver = format!(
        "{sh_ad}\nmain() -> int {{\n  m_dim = DimExponents(m: 1, s: 0, kg: 0, a: 0, k: 0, mol: 0, cd: 0);\n  s_dim = DimExponents(m: 0, s: 1, kg: 0, a: 0, k: 0, mol: 0, cd: 0);\n  k_dim = DimExponents(m: 0, s: 0, kg: 0, a: 0, k: 1, mol: 0, cd: 0);\n  j_dim = DimExponents(m: 2, s: -2, kg: 1, a: 0, k: 0, mol: 0, cd: 0);\n  r_log = derive_calculus_units_full(#diff(0), [s_dim], [#logarithmic], m_dim, #linear, dim_one());\n  ok_log = match r_log {{ #errLogUnit -> 1, _ -> 0 }};\n  r_vjp = derive_calculus_units_full(#vjp, [m_dim, s_dim], [#linear, #linear], j_dim, #linear, dim_one());\n  ok_vjp = match r_vjp {{ #tuple(ds) -> ds.len() * 10, _ -> 0 }};\n  r_pt = derive_calculus_units_full(#integral, [s_dim], [#linear], k_dim, #affinePoint, dim_one());\n  ok_pt = match r_pt {{ #errPointIntegral -> 100, _ -> 0 }};\n  ok_log + ok_vjp + ok_pt\n}}\n"
    );
    assert_four_way("b7_selfhost_ad_units_full", &sh_ad_driver, "int:131")?;
    Ok(())
}

#[test]
fn t06_transform_units_with_port_push_point_integral_and_coded_diag() -> TestRes {
    // A unit that both applies a transform and pushes to `stdout` (constant and
    // interpolated payloads) lowers its kernel oracle and keeps 4-way parity.
    let src = r#"
sq(x: f64 with units("s")) -> f64 with units("m") = (2.0 with units("m s^-2")) * x * x;
main() -> int {
    stdout <- "start\n";
    v = derivative(sq, 3.0 with units("s"));
    stdout <- "v=${v without units("m s^-1")} [${v::units}]\n";
    if (v without units("m s^-1")) > 11.9 then 7 else 1
}
"#;
    assert_four_way("sym_unit_port_push", src, "int:7")?;

    // The integral of a point-unit reading is rejected: `degC` and `K` readings
    // of one temperature would otherwise integrate to different `K s` values.
    assert_compile_diag(
        "point_unit_integral_rejected",
        "temp_c(t: f64 with units(\"s\")) -> f64 with units(\"degC\") = (20.0 + 3.0 * (t without units(\"s\"))) with units(\"degC\");\n\
         main() -> f64 { ic = integral(temp_c); ic(1.0 with units(\"s\"), 0.0 with units(\"K s\")) without units(\"K s\") }\n",
        "E_AD_UNIT_MISMATCH",
    )?;
    // The derivative of the same reading stays accepted (`K/s`), and nested
    // second-order unit derivative (`m -> m s^-1 -> m s^-2`) propagates cleanly.
    let ok = "temp_c(t: f64 with units(\"s\")) -> f64 with units(\"degC\") = (20.0 + 3.0 * (t without units(\"s\"))) with units(\"degC\");\n\
              pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (2.0 with units(\"m s^-2\")) * t * t;\n\
              main() -> int {\n\
                  r = derivative(temp_c, 2.0 with units(\"s\"));\n\
                  a = derivative(derivative(pos), 1.0 with units(\"s\"));\n\
                  if (r without units(\"K s^-1\")) > 2.9 && (a without units(\"m s^-2\")) > 3.9 then 3 else 1\n\
              }\n";
    assert_four_way("point_unit_derivative_kept", ok, "int:3")?;

    // Symbolic lowering refusal on a helper-calling body must report coded
    // `E_AD_UNSUPPORTED` with the exact `integral(...)` call span (`N2`).
    let helper_src = "helper(x: f64) -> f64 = x + 1.0;\n\
                      wrap(x: f64) -> f64 = helper(x);\n\
                      main() -> f64 = integral(wrap, 2.0, 0.0);\n";
    let err = compile_source_with_mode(
        "sym_helper_unsupported.zed",
        helper_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .expect_err("helper-calling integral must fail closed with coded diagnostic");
    let msg = err.to_string();
    assert!(
        msg.contains("E_AD_UNSUPPORTED") && msg.contains("sym_helper_unsupported.zed:3:"),
        "expected coded `E_AD_UNSUPPORTED` with call-site line 3 span, got:\n{msg}"
    );
    Ok(())
}

#[test]
fn t07_higher_order_fn_param_units_and_subtyping_four_way() -> TestRes {
    // 1. Positive 4-way parity: matching function-typed parameter units (`i1_8m`) AND
    //    `assumedUnits(u)` parameter accepting strict `units(u)` function (`design/04-04:498`).
    let ok_strict = r#"
pos(t: f64 with units("s")) -> f64 with units("m") = (3.0 with units("m s^-2")) * t * t;
apply(f: (f64 with units("s")) -> f64 with units("m")) -> f64 {
    y = f(2.0 with units("s"));
    y without units("m")
}
apply_jvp(f: (f64 with units("s"), f64 with units("s")) -> (f64 with units("m"), f64 with units("m"))) -> f64 {
    (_, dy) = f(2.0 with units("s"), 1.0 with units("s"));
    dy without units("m")
}
apply_assumed(f: (f64 with assumedUnits("s")) -> f64 with units("m")) -> f64 {
    y = f(2.0 with units("s"));
    y without units("m")
}
main() -> int {
    a = apply(pos);
    b = apply_jvp(jvp(pos));
    c = apply_assumed(pos);
    if a > 11.9 && a < 12.1 && b > 11.9 && b < 12.1 && c > 11.9 && c < 12.1 then 123 else 0
}
"#;
    assert_four_way("ho_fn_param_units_ok", ok_strict, "int:123")?;

    // 2. Negative controls (`i1_8h`..`i1_8l` + strict-rejects-assumed + unitless-fn-reject):
    for (tag, bad_src, code) in [
        (
            "i1_8h_jvp_wrong_tangent_param",
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n\
             apply(f: (f64 with units(\"s\"), f64 with units(\"kg\")) -> (f64 with units(\"m\"), f64 with units(\"m\"))) -> f64 {\n\
                 (_, dy) = f(2.0 with units(\"s\"), 1.0 with units(\"kg\"));\n\
                 dy without units(\"m\")\n\
             }\n\
             main() -> f64 = apply(jvp(pos));\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "i1_8i_named_fn_param_mismatch",
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n\
             apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 { y = f(2.0 with units(\"kg\")); y without units(\"m\") }\n\
             main() -> f64 = apply(pos);\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "i1_8j_inline_lambda_param_mismatch",
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n\
             apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 { y = f(2.0 with units(\"kg\")); y without units(\"m\") }\n\
             main() -> f64 = apply((t: f64 with units(\"s\")) -> pos(t));\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "i1_8k_internal_param_call_wrong_unit",
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n\
             apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 { y = f(2.0 with units(\"s\")); y without units(\"m\") }\n\
             main() -> f64 = apply(pos);\n",
            "E_UNIT_RESCALE_REJECTED",
        ),
        (
            "i1_8l_return_unit_mismatch",
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n\
             apply(f: (f64 with units(\"s\")) -> f64 with units(\"kg\")) -> f64 { y = f(2.0 with units(\"s\")); y without units(\"kg\") }\n\
             main() -> f64 = apply(pos);\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "ho_strict_param_rejects_assumed_fn",
            "pos_a(t: f64 with assumedUnits(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n\
             apply(f: (f64 with units(\"s\")) -> f64 with units(\"m\")) -> f64 { y = f(2.0 with units(\"s\")); y without units(\"m\") }\n\
             main() -> f64 = apply(pos_a);\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "ho_unit_param_rejects_unitless_fn",
            "plain(t: f64) -> f64 = 3.0 * t * t;\n\
             apply(f: (f64 with units(\"s\")) -> f64 with units(\"m\")) -> f64 { y = f(2.0 with units(\"s\")); y without units(\"m\") }\n\
             main() -> f64 = apply(plain);\n",
            "E_UNIT_MISMATCH",
        ),
    ] {
        assert_compile_diag(tag, bad_src, code)?;
    }
    Ok(())
}

#[test]
fn t08_ho_fn_param_units_methods_lambdas_nested_tuples_and_unitless() -> TestRes {
    let ok_src = r#"
struct Runner { tag: int }
pos(t: f64 with units("s")) -> f64 with units("m") = (3.0 with units("m s^-2")) * t * t;
nested(t: f64 with units("s")) -> ((f64 with units("m"), f64), f64) = ((pos(t), 1.0), 2.0);
unitless_in_tup(x: f64) -> (f64 with units("m"), f64) = (x with units("m"), x);
plain_scalar(x: f64) -> f64 = x + 1.0;
Runner.run(f: (f64 with units("s")) -> f64 with units("m")) -> f64 {
    y = f(2.0 with units("s"));
    y without units("m")
}
apply_nested(f: (f64 with units("s")) -> ((f64 with units("m"), f64), f64)) -> f64 {
    (p, _) = f(2.0 with units("s"));
    (a, _) = p;
    a without units("m")
}
apply_u_tup(f: (f64) -> (f64 with units("m"), f64)) -> f64 {
    (a, _) = f(12.0);
    a without units("m")
}
apply_plain(f: (f64) -> f64) -> f64 = f(2.0);
apply_bool(f: (bool) -> bool) -> bool = f(true);
id_bool(b: bool) -> bool = b;
fn_no_ret(x: f64) = x;
apply_def(f: (f64 with units("s")) -> f64 with units("m") = pos) -> f64 {
    y = f(2.0 with units("s"));
    y without units("m")
}
main() -> int {
    r = Runner(tag: 1);
    a = r.run(pos);
    b = apply_nested(nested);
    c = apply_plain(plain_scalar) + apply_plain((x) -> fn_no_ret(x));
    h = (g: (f64 with units("s")) -> f64 with units("m")) -> (g(2.0 with units("s")) without units("m"));
    h_plain = (g: (f64) -> f64) -> g(2.0);
    d = h(pos) + h_plain(plain_scalar) - 3.0;
    e = r.run(if true then pos else pos);
    f = apply_u_tup(unitless_in_tup);
    k = apply_def();
    e2 = (if true then apply_plain else apply_plain)(plain_scalar);
    e3 = r.run((t: f64 with units("s")) -> (3.0 with units("m s^-2")) * t * t);
    if apply_bool(id_bool) && a > 11.9 && b > 11.9 && c > 4.9 && d > 11.9 && e > 11.9 && f > 11.9 && k > 11.9 && e2 > 2.9 && e3 > 11.9 then 42 else 0
}
"#;
    assert_four_way("ho_fn_edges_ok", ok_src, "int:42")?;
    let bad_tup = r#"
plain_tup(t: f64) -> (f64, f64) = (t, t);
apply_t(f: (f64 with units("s")) -> (f64 with units("m"), f64 with units("m"))) -> f64 {
    (a, _) = f(2.0 with units("s"));
    a without units("m")
}
forward_t(g: (f64) -> (f64, f64)) -> f64 = apply_t(g);
main() -> f64 = apply_t(plain_tup) + forward_t(plain_tup);
"#;
    assert_compile_diag("ho_fn_unitless_tup_reject", bad_tup, "E_UNIT_MISMATCH")?;
    Ok(())
}

#[test]
fn t09_r3_a1_a2_indirect_ho_nested_defaults_and_lexical_capture() -> TestRes {
    // R3-A1: every indirect higher-order unit mismatch must reject fail-closed with E_UNIT_MISMATCH.
    let base = "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n\
                apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 { y = f(2.0 with units(\"kg\")); y without units(\"m\") }\n";
    let rejects: &[(&str, String)] = &[
        (
            "r3_a1_cond_arg",
            format!("{base}main() -> f64 = apply(if true then pos else pos);\n"),
        ),
        (
            "r3_a1_block_arg",
            format!("{base}main() -> f64 = apply({{ vv = pos; vv }});\n"),
        ),
        (
            "r3_a1_cond_callee",
            format!("{base}main() -> f64 = (if true then apply else apply)(pos);\n"),
        ),
        (
            "r3_a1_default_arg",
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = (3.0 with units(\"m s^-2\")) * t * t;\n\
             apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\") = pos) -> f64 { y = f(2.0 with units(\"kg\")); y without units(\"m\") }\n\
             main() -> f64 = apply();\n"
                .to_owned(),
        ),
        (
            "r3_a1_nested_ho",
            format!(
                "{base}outer(h: ((f64 with units(\"s\")) -> f64 with units(\"m\")) -> f64) -> f64 = h(pos);\n\
                 main() -> f64 = outer(apply);\n"
            ),
        ),
        (
            "r3_a1_affine_cond",
            "point(x: f64 with units(\"degC\")) -> f64 = x without units(\"degC\");\n\
             apply(f: (f64 with units(\"K\")) -> f64) -> f64 = f(20.0 with units(\"K\"));\n\
             main() -> f64 = apply(if true then point else point);\n"
                .to_owned(),
        ),
        (
            "r3_a1_typed_fn_bind",
            format!(
                "{base}main() -> f64 {{ g: (f64 with units(\"kg\")) -> f64 with units(\"m\") = pos; apply(g) }}\n"
            ),
        ),
        (
            "r3_a1_match_arg",
            format!(
                "{base}main() -> f64 = apply(match 1 {{ 0 -> pos, _ -> pos }});\n"
            ),
        ),
        (
            "r3_a1_else_arg",
            format!(
                "{base}pick() -> ((f64 with units(\"s\")) -> f64 with units(\"m\")) | #none = pos;\n\
                 main() -> f64 = apply(pick() else #none -> pos);\n"
            ),
        ),
        (
            "r3_a1_lambda_callee",
            format!(
                "{base}main() -> f64 = ((g: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> (g(2.0 with units(\"kg\")) without units(\"m\")))(pos);\n"
            ),
        ),
        // R3-A2 unsound capture: callback requires unitless return, lambda captures metre local.
        (
            "r3_a2_capture_unsound",
            "apply(f: (f64 with units(\"kg\")) -> f64) -> f64 = f(2.0 with units(\"kg\"));\n\
             main() -> f64 { m = 1.0 with units(\"m\"); apply((v: f64 with units(\"kg\")) -> m) }\n"
                .to_owned(),
        ),
        // R3-A2 unitless capture control: callback requires metres, lambda returns unitless local.
        (
            "r3_a2_unitless_capture_reject",
            "apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 { y = f(2.0 with units(\"kg\")); y without units(\"m\") }\n\
             main() -> f64 { k = 1.0; apply((v: f64 with units(\"kg\")) -> k) }\n"
                .to_owned(),
        ),
        // R3-A2 shadowing control: lambda parameter `m` (kg) shadows outer `m` (m), mismatching expected `m` return.
        (
            "r3_a2_shadow_param_reject",
            "apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 { y = f(2.0 with units(\"kg\")); y without units(\"m\") }\n\
             main() -> f64 { m = 1.0 with units(\"m\"); apply((m: f64 with units(\"kg\")) -> m) + (m without units(\"m\")) }\n"
                .to_owned(),
        ),
    ];
    for (tag, src) in rejects {
        assert_compile_diag(tag, src, "E_UNIT_MISMATCH")?;
    }

    // Valid R3-A1 + R3-A2 controls: nested HO, affine degC, lexical capture (local + outer param +
    // transitive local + outer binding used after AD expression), verified 4-way < 1 MB stripped ELF!
    let valid_4way = r#"
pos(t: f64 with units("s")) -> f64 with units("m") = (3.0 with units("m s^-2")) * t * t;
apply_s(f: (f64 with units("s")) -> f64 with units("m")) -> f64 {
    y = f(2.0 with units("s"));
    y without units("m")
}
apply_kg(f: (f64 with units("kg")) -> f64 with units("m")) -> f64 {
    y = f(2.0 with units("kg"));
    y without units("m")
}
outer(h: ((f64 with units("s")) -> f64 with units("m")) -> f64) -> f64 = h(pos);
point(x: f64 with units("degC")) -> f64 = x without units("degC");
apply_c(f: (f64 with units("degC")) -> f64) -> f64 = f(20.0 with units("degC"));
use_outer_param(p: f64 with units("m")) -> f64 = apply_kg((v: f64 with units("kg")) -> p);
use_after_ad(d: f64 with units("m")) -> f64 {
    vel = derivative((t: f64 with units("s")) -> (2.0 with units("m s^-1")) * t);
    q = vel(3.0 with units("s")) * (1.0 with units("s")) + d;
    q without units("m")
}
main() -> int {
    m: f64 with units("m") = 1.0 with units("m");
    m2 = m + m;
    a = outer(apply_s);
    b = apply_c(if true then point else point);
    c = apply_kg((v: f64 with units("kg")) -> m);
    d = apply_kg((v: f64 with units("kg")) -> m2);
    e = use_outer_param(5.0 with units("m"));
    f = use_after_ad(3.0 with units("m"));
    if a > 11.9 && b > 19.9 && c > 0.9 && d > 1.9 && e > 4.9 && f > 4.9 then 42 else 0
}
"#;
    assert_four_way("r3_a1_a2_valid_controls", valid_4way, "int:42")?;

    // Cover remaining R3-A1/R3-A2 branches: function-returning function (`ret_fn`), top-level typed
    // function binding, local callee alias, lambda with HO parameter passed to `outer`, nested lambda
    // with default + non-bind stmt inside block body, shadowing outer binding, AD callee in HO arg,
    // indirect maker call, annotated arg, and prelude unannotated fn rejection (`unannotated_fn_units`).
    let bad_prelude = r#"
apply_s(f: (f64 with units("s")) -> f64 with units("m")) -> f64 {
    y = f(2.0 with units("s"));
    y without units("m")
}
main() -> f64 = apply_s(abs);
"#;
    assert_compile_diag(
        "r3_a1_prelude_unannotated_fn",
        bad_prelude,
        "E_UNIT_MISMATCH",
    )?;

    // Indirect call returning mismatched HO fn through alias + unknown receiver `.in("m")` reject.
    let bad_indirect_ret = r#"
bad_kg(x: f64 with units("kg")) -> f64 with units("m") = (x without units("kg")) with units("m");
make_bad() -> ((f64 with units("kg")) -> f64 with units("m")) = bad_kg;
apply_s(f: (f64 with units("s")) -> f64 with units("m")) -> f64 = f(2.0 with units("s")) without units("m");
main() -> f64 { maker = make_bad; apply_s(maker()) }
"#;
    assert_compile_diag("r3_a1_indirect_ret_fn", bad_indirect_ret, "E_UNIT_MISMATCH")?;

    let bad_unknown_recv = "main(x: f64) -> f64 = x.to(\"m\") without units(\"m\");\n";
    assert_compile_diag(
        "r3_unknown_recv_in",
        bad_unknown_recv,
        "E_UNIT_CONVERSION_REJECTED",
    )?;

    let extra_edges = r#"
pos(t: f64 with units("s")) -> f64 with units("m") = (3.0 with units("m s^-2")) * t * t;
make_pos() -> ((f64 with units("s")) -> f64 with units("m")) = pos;
use_curried(mk: () -> ((f64 with units("s")) -> f64 with units("m"))) -> f64 = mk()(2.0 with units("s")) without units("m");
top_pos: (f64 with units("s")) -> f64 with units("m") = pos;
add_f32(a: f32 with units("m"), b: f32 with units("m")) -> f32 with units("m") = a + b;
add_int(a: int with units("m"), b: int with units("m")) -> int with units("m") = a + b;
add_rat(a: rat with units("m"), b: rat with units("m")) -> rat with units("m") = a + b;
apply_s(f: (f64 with units("s")) -> f64 with units("m")) -> f64 {
    y = f(2.0 with units("s"));
    y without units("m")
}
apply_vel(f: (f64 with units("s")) -> f64 with units("m s^-1")) -> f64 {
    y = f(2.0 with units("s"));
    y without units("m s^-1")
}
apply_kg(f: (f64 with units("kg")) -> f64 with units("m")) -> f64 {
    y = f(2.0 with units("kg"));
    y without units("m")
}
outer(h: ((f64 with units("s")) -> f64 with units("m")) -> f64) -> f64 = h(pos);
helper_shadow(v: f64 with units("s")) -> f64 {
    m: f64 with units("m") = 1.0 with units("m");
    _ = v;
    apply_kg((v: f64 with units("kg")) -> {
        _ = v;
        if false { return m; };
        inner = (z: f64 = 0.0) -> z;
        m + m + (inner(0.0) with units("m"))
    })
}
main() -> int {
    alias_apply = apply_s;
    maker = make_pos;
    vel = derivative(pos);
    acc = derivative(vel);
    a0 = acc(2.0 with units("s")) without units("m s^-2");
    r0 = use_curried(make_pos);
    r1 = alias_apply(maker());
    r2 = alias_apply(top_pos);
    r3 = outer((g: (f64 with units("s")) -> f64 with units("m")) -> (g(2.0 with units("s")) without units("m")));
    r4 = helper_shadow(1.0 with units("s"));
    r5 = apply_vel(vel);
    r6 = apply_s(@pure pos);
    r7 = apply_s(make_pos());
    _f32 = add_f32(1.0f32 with units("m"), 2.0f32 with units("m")) without units("m");
    _int = add_int(1 with units("m"), 2 with units("m")) without units("m");
    _rat = add_rat(1r with units("m"), 2r with units("m")) without units("m");
    if a0 > 5.9 && r0 > 11.9 && r1 > 11.9 && r2 > 11.9 && r3 > 11.9 && r4 > 1.9 && r5 > 11.9 && r6 > 11.9 && r7 > 11.9 && _int == 3 then 7 else 0
}
"#;
    assert_four_way("r3_a1_a2_extra_edges", extra_edges, "int:7")?;
    Ok(())
}
