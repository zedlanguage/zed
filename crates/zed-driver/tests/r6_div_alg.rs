//! End-to-end `R6-02a/div-alg` differential oracle & integration suite:
//! - Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
//!   across `zed/prelude/algebras.zed`:
//!   - Exact `ComplexInt`, `QuatInt`, `OctInt` Cayley-Dickson doubling, Hurwitz
//!     identities (`conj(x*y) == conj(y)*conj(x)` and `normSq(x*y) == normSq(x)*normSq(y)`),
//!     `Complex` commutativity, `Quat` associativity + non-commutativity, and
//!     `Oct` non-associativity + left/right alternativity + power-associativity.
//!   - `ComplexF64`, `QuatF64`, `OctF64` arithmetic, `inv`, `alg_div`, `alg_abs`,
//!     overflow-safe `hypot`, cancellation-safe `expm1`/`log1p`, and C99
//!     principal-branch `csqrt`/`cexp`/`clog`/`cpow`.
//!   - Exact flooring `isqrt`, `iroot`, `ilog2`, `ilog`.
//! - Demand-driven prelude linking, `local` privacy, hygienic user shadowing,
//!   non-shadowing of builtin `abs(int)`, and negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::algebras::{
    CdInt, E_ALG_INT_DOMAIN, E_ALG_NONCOMMUTATIVE_DIV, E_ALG_REAL_DOMAIN_NO_COMPLEX,
    E_ALG_UNIT_MISMATCH, check_ast_algebras, exact_ilog, exact_ilog2, exact_iroot, exact_isqrt,
    verify_hurwitz_int,
};
use zed_check::unit_check::UnitCheckEnv;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    embedded_prelude_exports, might_reference_embedded_prelude, prepare_source_with_prelude,
    run_tests_source, verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn r6_div_alg_exact_int_cayley_dickson_hurwitz_and_laws_4way() -> TestRes {
    let src = r#"
main() -> (bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, int, int, int) = {
    local z1 = complex(3, 4);
    local z2 = complex(1, -2);
    local z_prod = alg_mul(z1, z2);
    local z_comm = alg_eq(z_prod, alg_mul(z2, z1));
    local z_hurwitz = alg_eq(conj(z_prod), alg_mul(conj(z2), conj(z1)))
        && normSq(z_prod) == normSq(z1) * normSq(z2);
    local z_ops = re(z_prod) == 11 && im(z_prod) == -2
        && alg_eq(alg_add(z1, alg_neg(z1)), complex(0, 0))
        && alg_eq(alg_sub(alg_scale(z1, 3), z1), alg_scale(z1, 2))
        && alg_eq(alg_pow(complex(1, 1), 4), complex(-4, 0));

    local q1 = quat4(1, 2, 3, 4);
    local q2 = quat(2, [-1, 5, -3]);
    local q3 = quat4(-3, 4, -2, 1);
    local q_prod = alg_mul(q1, q2);
    local q_noncomm = !alg_eq(q_prod, alg_mul(q2, q1));
    local q_assoc = alg_eq(alg_mul(q_prod, q3), alg_mul(q1, alg_mul(q2, q3)));
    local q_hurwitz = alg_eq(conj(q_prod), alg_mul(conj(q2), conj(q1)))
        && normSq(q_prod) == normSq(q1) * normSq(q2)
        && re(q1) == 1
        && len(im(q1)) == 3
        && alg_eq(alg_add(q1, alg_neg(q1)), quat4(0, 0, 0, 0))
        && alg_eq(alg_sub(alg_scale(q1, 2), q1), q1)
        && alg_eq(alg_pow(q1, 3), alg_mul(alg_mul(q1, q1), q1));

    local o1 = oct8(1, 2, -1, 3, 0, -2, 4, 1);
    local o2 = oct(-2, [1, 3, 0, -1, 2, -1, 2]);
    local o3 = oct8(0, -1, 2, 1, 3, -1, 0, -2);
    local o_prod = alg_mul(o1, o2);
    local o_noncomm = !alg_eq(o_prod, alg_mul(o2, o1));
    local o_nonassoc = !alg_eq(alg_mul(o_prod, o3), alg_mul(o1, alg_mul(o2, o3)));
    local o_alt_left = alg_eq(alg_mul(alg_mul(o1, o1), o2), alg_mul(o1, alg_mul(o1, o2)));
    local o_alt_right = alg_eq(alg_mul(alg_mul(o1, o2), o2), alg_mul(o1, alg_mul(o2, o2)));
    local o_pow_assoc = alg_eq(alg_mul(alg_mul(o1, o1), o1), alg_mul(o1, alg_mul(o1, o1)))
        && alg_eq(alg_pow(o1, 4), alg_mul(alg_mul(o1, o1), alg_mul(o1, o1)))
        && alg_eq(conj(o_prod), alg_mul(conj(o2), conj(o1)))
        && normSq(o_prod) == normSq(o1) * normSq(o2)
        && re(o1) == 1
        && len(im(o1)) == 7
        && alg_eq(alg_add(o1, alg_neg(o1)), oct8(0, 0, 0, 0, 0, 0, 0, 0))
        && alg_eq(alg_sub(alg_scale(o1, 2), o1), o1);

    (
        z_comm,
        z_hurwitz,
        z_ops,
        q_noncomm,
        q_assoc,
        q_hurwitz,
        o_noncomm,
        o_nonassoc,
        o_alt_left,
        o_alt_right,
        o_pow_assoc,
        normSq(z1),
        normSq(q1),
        normSq(o1),
    )
};
"#;
    let rep = verify_differential("r6_div_alg_exact_int", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.aot_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,int:25,int:30,int:36)"
    );

    // Cross-check the exact same octonion witness against `zed-check`'s exact `CdInt` engine.
    let o1 = CdInt::Oct([1, 2, -1, 3, 0, -2, 4, 1].map(Int::from));
    let o2 = CdInt::Oct([-2, 1, 3, 0, -1, 2, -1, 2].map(Int::from));
    let hurwitz = verify_hurwitz_int(&o1, &o2);
    assert!(hurwitz.conj_anti_homomorphism && hurwitz.norm_multiplicative);
    assert_eq!(o1.norm_sq(), Int::from(36));
    Ok(())
}

#[test]
fn r6_div_alg_f64_inverses_division_hypot_expm1_log1p_and_c99_complex_4way() -> TestRes {
    let src = r#"
near(a: f64, b: f64, eps: f64) -> bool = alg_abs(a - b) <= eps;

c_near(x: ComplexF64, r: f64, i: f64, eps: f64) -> bool =
    near(re(x), r, eps) && near(im(x), i, eps);

main() -> (bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool) = {
    local z1 = complex(3.0, 4.0);
    local z2 = complex(1.0, -2.0);
    local z_inv_ok = c_near(alg_mul(z1, inv(z1)), 1.0, 0.0, 1.0e-12)
        && c_near(alg_mul(alg_div(z1, z2), z2), 3.0, 4.0, 1.0e-12)
        && near(alg_abs(z1), 5.0, 1.0e-12)
        && near(inv(4.0), 0.25, 1.0e-12)
        && near(conj(2.5), 2.5, 1.0e-12)
        && near(normSq(3.0), 9.0, 1.0e-12);

    local q1 = quat4(1.0, 2.0, 3.0, 4.0);
    local q2 = quat(2.0, [-1.0, 5.0, -3.0]);
    local q_id_r = alg_mul(q1, inv(q1));
    local q_id_l = alg_mul(inv(q1), q1);
    local q_left_div = alg_mul(inv(q2), q1);
    local q_right_div = alg_mul(q1, inv(q2));
    local q_inv_ok = near(re(q_id_r), 1.0, 1.0e-12)
        && near(normSq(alg_sub(q_id_r, quat4(1.0, 0.0, 0.0, 0.0))), 0.0, 1.0e-22)
        && near(normSq(alg_sub(q_id_l, quat4(1.0, 0.0, 0.0, 0.0))), 0.0, 1.0e-22)
        && normSq(alg_sub(q_left_div, q_right_div)) > 1.0e-4
        && near(alg_abs(quat4(1.0, 2.0, 2.0, 4.0)), 5.0, 1.0e-12)
        && len(im(q1)) == 3;

    local o1 = oct8(1.0, 2.0, -1.0, 3.0, 0.0, -2.0, 4.0, 1.0);
    local o2 = oct(-2.0, [1.0, 3.0, 0.0, -1.0, 2.0, -1.0, 2.0]);
    local o_id_r = alg_mul(o1, inv(o1));
    local o_id_l = alg_mul(inv(o1), o1);
    local o_inv_ok = near(re(o_id_r), 1.0, 1.0e-12)
        && near(normSq(alg_sub(o_id_r, oct8(1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0))), 0.0, 1.0e-22)
        && near(normSq(alg_sub(o_id_l, oct8(1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0))), 0.0, 1.0e-22)
        && near(alg_abs(o1), 6.0, 1.0e-12)
        && near(normSq(alg_mul(o1, o2)), normSq(o1) * normSq(o2), 1.0e-9)
        && len(im(o1)) == 7;

    local h_big = hypot(3.0e150, 4.0e150);
    local h_nan1 = hypot(0.0 / 0.0, 0.0);
    local h_nan2 = hypot(0.0, 0.0 / 0.0);
    local inf = 1.0 / 0.0;
    local hypot_ok = near(hypot(3.0, 4.0), 5.0, 1.0e-12)
        && near(hypot(0.0, 0.0), 0.0, 1.0e-15)
        && h_big > 4.999999999e150
        && h_big < 5.000000001e150
        && h_nan1 != h_nan1
        && h_nan2 != h_nan2
        && hypot(inf, 1.0) == inf
        && hypot(inf, 0.0 / 0.0) == inf
        && hypot(0.0 / 0.0, -inf) == inf
        && near(alg_abs(quat4(3.0e200, 4.0e200, 0.0, 0.0)) / 1.0e200, 5.0, 1.0e-12)
        && near(alg_abs(quat4(3.0e-200, 4.0e-200, 0.0, 0.0)) * 1.0e200, 5.0, 1.0e-12)
        && near(alg_abs(oct8(3.0e200, 4.0e200, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0)) / 1.0e200, 5.0, 1.0e-12)
        && near(alg_abs(oct8(3.0e-200, 4.0e-200, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0)) * 1.0e200, 5.0, 1.0e-12);

    local expm1_ok = near(expm1(1.0e-10), 1.0e-10 + 0.5e-20, 1.0e-22)
        && near(expm1(1.0e-4), 0.00010000500016667083, 1.0e-18)
        && near(expm1(1.0), 1.718281828459045, 1.0e-12)
        && near(expm1(0.0), 0.0, 1.0e-15);

    local log1p_ok = near(log1p(1.0e-10), 1.0e-10 - 0.5e-20, 1.0e-22)
        && near(log1p(1.0e-4), 0.00009999500033330834, 1.0e-18)
        && near(log1p(1.0), 0.6931471805599453, 1.0e-12)
        && near(log1p(0.0), 0.0, 1.0e-15);

    local cs_big_pos = csqrt(complex(1.0e308, 0.0));
    local cs_big_neg = csqrt(complex(-1.0e308, 0.0));
    local cs_inf_im = csqrt(complex(1.0, inf));
    local csqrt_neg_ok = c_near(csqrt(complex(-4.0, 0.0)), 0.0, 2.0, 1.0e-12)
        && near(re(cs_big_pos) / 1.0e154, 1.0, 1.0e-12)
        && near(im(cs_big_pos), 0.0, 1.0e-12)
        && near(re(cs_big_neg), 0.0, 1.0e-12)
        && near(im(cs_big_neg) / 1.0e154, 1.0, 1.0e-12)
        && re(cs_inf_im) == inf
        && im(cs_inf_im) == inf;
    local csqrt_q1_ok = c_near(csqrt(complex(3.0, 4.0)), 2.0, 1.0, 1.0e-12);
    local csqrt_q3_ok = c_near(csqrt(complex(-3.0, -4.0)), 1.0, -2.0, 1.0e-12)
        && c_near(csqrt(complex(0.0, 0.0)), 0.0, 0.0, 1.0e-15);

    local ce_1e6 = cexp(complex(0.0, 1.0e6));
    local ce_neg_1e6 = cexp(complex(0.0, -1.0e6));
    local ce_1e20 = cexp(complex(0.0, 1.0e20));
    local cexp_euler_ok = c_near(cexp(complex(0.0, 3.141592653589793)), -1.0, 0.0, 1.0e-12)
        && c_near(cexp(complex(1.0, 0.0)), 2.718281828459045, 0.0, 1.0e-12)
        && near(normSq(ce_1e6), 1.0, 1.0e-12)
        && near(re(ce_1e6), re(ce_neg_1e6), 1.0e-12)
        && near(im(ce_1e6), -im(ce_neg_1e6), 1.0e-12)
        && near(normSq(ce_1e20), 1.0, 1.0e-12);

    local cl_nan1 = clog(complex(0.0 / 0.0, 1.0));
    local cl_nan2 = clog(complex(0.0 / 0.0, 0.0 / 0.0));
    local cl_ninf = clog(complex(-inf, 1.0));
    local clog_neg_ok = c_near(clog(complex(-1.0, 0.0)), 0.0, 3.141592653589793, 1.0e-12)
        && c_near(clog(complex(1.0, 0.0)), 0.0, 0.0, 1.0e-12)
        && re(cl_nan1) != re(cl_nan1)
        && im(cl_nan1) != im(cl_nan1)
        && im(cl_nan2) != im(cl_nan2)
        && re(cl_ninf) == inf
        && near(im(cl_ninf), 3.141592653589793, 1.0e-12);

    local cpow_ok = c_near(cpow(complex(0.0, 1.0), complex(2.0, 0.0)), -1.0, 0.0, 1.0e-12)
        && c_near(cpow(complex(0.0, 0.0), complex(0.0, 0.0)), 1.0, 0.0, 1.0e-15)
        && c_near(cpow(complex(0.0, 0.0), complex(2.0, 0.0)), 0.0, 0.0, 1.0e-15);

    (
        z_inv_ok,
        q_inv_ok,
        o_inv_ok,
        hypot_ok,
        expm1_ok,
        log1p_ok,
        csqrt_neg_ok,
        csqrt_q1_ok,
        csqrt_q3_ok,
        cexp_euler_ok,
        clog_neg_ok,
        cpow_ok,
    )
};
"#;
    let rep = verify_differential("r6_div_alg_f64_c99", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.aot_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)"
    );
    Ok(())
}

#[test]
fn r6_div_alg_exact_integer_roots_and_logs_4way() -> TestRes {
    let src = r#"
main() -> (int, int, int, int, int, int, int, int, int, int, int, int, int, int) = (
    isqrt(0),
    isqrt(1),
    isqrt(15),
    isqrt(16),
    isqrt(1000000000000),
    iroot(3, 26),
    iroot(3, 27),
    iroot(5, 32),
    iroot(1, 999),
    iroot(60, 1000000000000),
    ilog2(1),
    ilog2(1024),
    ilog(10, 999),
    ilog(10, 1000) + conj(7) + normSq(3),
);
"#;
    let rep = verify_differential("r6_div_alg_int_roots", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.aot_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical,
        "tuple:(int:0,int:1,int:3,int:4,int:1000000,int:2,int:3,int:2,int:999,int:1,int:0,int:10,int:2,int:19)"
    );

    // Cross-check against `zed-check`'s exact arbitrary-precision functions.
    assert_eq!(
        exact_isqrt(&Int::from(1_000_000_000_000_i64)),
        Int::from(1_000_000)
    );
    assert_eq!(exact_iroot(3, &Int::from(26)), Int::from(2));
    assert_eq!(exact_iroot(3, &Int::from(27)), Int::from(3));
    assert_eq!(exact_ilog2(&Int::from(1024)), 10);
    assert_eq!(exact_ilog(&Int::from(10), &Int::from(1000)), 3);

    // Inline `test { ... }` execution using `prelude.algebras`.
    let test_src = "\
sq_floor(n: int[0..]) -> int = isqrt(n)
test { 0 -> 0, 1 -> 1, 8 -> 2, 9 -> 3, 99 -> 9, 100 -> 10 }
test_oct_norm() -> bool = normSq(oct8(1, 1, 1, 1, 1, 1, 1, 1)) == 8;
";
    let trep = run_tests_source("r6_div_alg_inline.zed", test_src, &RunConfig::default())?;
    assert_eq!((trep.passed, trep.failed), (7, 0));
    Ok(())
}

#[test]
fn r6_div_alg_prelude_privacy_shadowing_builtin_abs_and_negative_controls() -> TestRes {
    // 1. Export registry & demand-driven linking checks.
    let exports = embedded_prelude_exports();
    for sym in [
        "complex",
        "quat",
        "quat4",
        "oct",
        "oct8",
        "re",
        "im",
        "alg_eq",
        "alg_add",
        "alg_sub",
        "alg_neg",
        "alg_scale",
        "conj",
        "alg_mul",
        "alg_div",
        "normSq",
        "alg_abs",
        "inv",
        "alg_pow",
        "hypot",
        "expm1",
        "log1p",
        "csqrt",
        "cexp",
        "clog",
        "cpow",
        "isqrt",
        "iroot",
        "ilog2",
        "ilog",
    ] {
        assert!(
            exports.contains(&sym),
            "missing prelude.algebras export `{sym}`"
        );
    }
    assert!(might_reference_embedded_prelude(
        "main() -> int = isqrt(9);\n"
    ));
    assert!(might_reference_embedded_prelude(
        "main() -> int = re(complex(1, 2));\n"
    ));
    assert!(!might_reference_embedded_prelude(
        "main() -> int = 1 + 2;\n"
    ));

    let prepared = prepare_source_with_prelude("main() -> f64 = hypot(3.0, 4.0);\n", true);
    assert!(prepared.prelude_used);
    assert!(
        prepared
            .source
            .starts_with("main() -> f64 = hypot(3.0, 4.0);\n")
    );
    assert!(
        prepared.source.contains("__zed_prel_alg_f_sqrt"),
        "expected private local prelude helper to be mangled"
    );

    // 2. Hygienic user shadowing: user shadows `hypot` while calling `csqrt` (which internally uses prelude `hypot`).
    //    Also confirms builtin `abs(-7)` is NOT shadowed by `alg_abs`.
    let shadow_src = r#"
hypot(x: f64) -> f64 = x + 100.0;

main() -> (f64, int, f64, bool) = {
    local c = csqrt(complex(3.0, 4.0));
    local ok = alg_abs(re(c) - 2.0) <= 1.0e-12 && alg_abs(im(c) - 1.0) <= 1.0e-12;
    (hypot(5.0), abs(-7), alg_abs(-3.5), ok)
};
"#;
    let rep = verify_differential("r6_div_alg_shadow", shadow_src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.aot_canonical, rep.jit_post_pe_canonical);
    assert!(rep.aot_canonical.contains("int:7"));
    assert!(rep.aot_canonical.contains("bool:true"));

    // 3. Negative control: private `local` helpers cannot be called from user code.
    for priv_src in [
        "main() -> f64 = alg_f_sqrt(4.0);\n",
        "main() -> int = alg_isqrt_newton(9, 4);\n",
    ] {
        let u = compile_source("priv_alg.zed", priv_src, CompileConfig::default())?;
        assert!(u.has_errors(), "private helper leaked: {priv_src}");
    }

    // 4. Negative control: `/` / `alg_div` is deliberately omitted on non-commutative `QuatF64` / `OctF64`.
    for bad_div in [
        "main() -> QuatF64 = alg_div(quat4(1.0, 0.0, 0.0, 0.0), quat4(1.0, 0.0, 0.0, 0.0));\n",
        "main() -> OctF64 = alg_div(oct8(1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0), oct8(1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0));\n",
    ] {
        let u = compile_source("bad_div.zed", bad_div, CompileConfig::default())?;
        assert!(
            u.has_errors(),
            "non-commutative division must fail compile: {bad_div}"
        );
    }

    // 5. Negative control: compile-time AST algebra checker rejects non-commutative `/`,
    //    real-only elementary on complex, unit mismatch, and integer domain violations.
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner)?;
    for (src, expected) in [
        (
            "f(a: quat(f64), b: quat(f64)) -> quat(f64) = a / b;\n",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        (
            "f(z: complex(f64)) -> f64 = sqrt(z);\n",
            E_ALG_REAL_DOMAIN_NO_COMPLEX,
        ),
        (
            "f(x: complex(f64) with units(\"m\"), y: complex(f64) with units(\"s\")) -> complex(f64) = x + y;\n",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "f(z: complex(f64) with units(\"V\")) -> complex(f64) = { local x: complex(f64) with units(\"A\") = z; x };\n",
            E_ALG_UNIT_MISMATCH,
        ),
        ("f() -> int = isqrt(-1);\n", E_ALG_INT_DOMAIN),
        ("f() -> int = iroot(0, 8);\n", E_ALG_INT_DOMAIN),
        ("f() -> int = ilog2(0);\n", E_ALG_INT_DOMAIN),
        ("f() -> int = ilog(1, 8);\n", E_ALG_INT_DOMAIN),
    ] {
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "parse failed: {src}");
        let checked = check_ast_algebras(&mut env, &parsed.arena, &parsed.top_decls, &mut interner);
        assert!(
            checked
                .diagnostics
                .iter()
                .any(|d| d.code.as_str() == expected),
            "expected {expected} for `{src}`, got {:?}",
            checked.diagnostics
        );
    }

    // 6. Disabling prelude rejects `isqrt` cleanly with exact user line span.
    let no_prel = compile_source(
        "no_alg_prel.zed",
        "ok() -> int = 1;\nbad() -> int = isqrt(9);\n",
        CompileConfig {
            use_prelude: false,
            ..CompileConfig::default()
        },
    )?;
    assert!(no_prel.has_errors());
    assert!(!no_prel.prelude_used);
    let rendered = no_prel.render_diagnostics(DiagFormat::Plain);
    assert!(
        rendered.contains("no_alg_prel.zed:2:"),
        "expected line 2 diagnostic:\n{rendered}"
    );
    Ok(())
}
