//! Failing-first reproducer and regression suite for tuple-destructuring `Real`
//! refinement, division-algebra field projection, bounded interval, and unit
//! propagation in `zed-check` (`check_ast_algebras` + full `check_module`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::algebras::{
    DivisionAlgebraKind, E_ALG_CARRIER_MISMATCH, E_ALG_INT_DOMAIN, E_ALG_INVALID_OP,
    E_ALG_UNIT_MISMATCH, ScalarCarrier, check_ast_algebras,
};
use zed_check::unit_check::UnitCheckEnv;
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn run_ast(src: &str) -> Result<zed_check::algebras::AstAlgebraCheckReport, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner)?;
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors for:\n{src}\n{:?}",
        parsed.errors
    );
    Ok(check_ast_algebras(
        &mut env,
        &parsed.arena,
        &parsed.top_decls,
        &mut interner,
    ))
}

#[test]
fn tuple_destructure_preserves_real_refinement_and_field_projections() -> TestRes {
    let src = r#"
struct ComplexF64 { c_re: f64, c_im: f64 }
struct ComplexInt { c_re: int, c_im: int }
struct QuatF64 { q_lo: ComplexF64, q_hi: ComplexF64 }
struct OctF64 { o_lo: QuatF64, o_hi: QuatF64 }

complex(r: f64, i: f64) -> ComplexF64 = ComplexF64(c_re: r, c_im: i);
complex(r: int, i: int) -> ComplexInt = ComplexInt(c_re: r, c_im: i);
quat4(w: f64, x: f64, y: f64, z: f64) -> QuatF64 = QuatF64(
    q_lo: complex(w, x),
    q_hi: complex(y, z),
);

split_c(z: ComplexF64) -> (f64, f64) = (z.c_re, z.c_im);

csqrt_like(z: ComplexF64) -> ComplexF64 = {
    (a, b) = (z.c_re, z.c_im);
    inf = 1.0 / 0.0;
    if b == inf { complex(inf, b) } else { complex(a, b) }
};

from_literals() -> ComplexF64 = {
    (a, b) = (1.0, 2.0);
    inf = 1.0 / 0.0;
    _ = complex(inf, b);
    complex(a, b)
};

with_leading_wild(z: ComplexF64) -> ComplexF64 = {
    (_, b) = (z.c_re, z.c_im);
    complex(1.0, b)
};

from_tuple_var(z: ComplexF64) -> ComplexF64 = {
    p = (z.c_re, z.c_im);
    (a, b) = p;
    complex(a, b)
};

from_tuple_ret(z: ComplexF64) -> ComplexF64 = {
    (a, b) = split_c(z);
    complex(a, b)
};

from_annotated_tuple(z: ComplexF64) -> ComplexF64 = {
    (a, b): (f64, f64) = (z.c_re, z.c_im);
    complex(a, b)
};

from_if_tuple(c: bool, z: ComplexF64) -> ComplexF64 = {
    (a, b) = if c { (z.c_re, z.c_im) } else { (1.0, 2.0) };
    complex(a, b)
};

from_quat_and_oct(q: QuatF64, o: OctF64) -> QuatF64 = {
    (w, x, y, z) = (q.q_lo.c_re, q.q_lo.c_im, q.q_hi.c_re, q.q_hi.c_im);
    (lo, hi) = (o.o_lo, o.o_hi);
    _ = re(lo) + re(hi);
    quat4(w, x, y, z)
};

from_complex_int(z: ComplexInt) -> ComplexInt = {
    (a, b) = (z.c_re, z.c_im);
    complex(a, b)
};

from_intervals(n: int[0..=100], k: int[1..=4]) -> int = {
    (a, b) = (n, k);
    iroot(b, a)
};

from_units(x: f64 with units("V"), y: f64 with units("V")) -> complex(f64) with units("V") = {
    (a, b) = (x, y);
    complex(a, b)
};

(top_a, top_b) = (1.0, 2.0);
top_z: complex(f64) = complex(top_a, top_b);
"#;
    let rep = run_ast(src)?;
    assert!(
        rep.diagnostics.is_empty(),
        "unexpected algebra diagnostics: {:?}",
        rep.diagnostics
    );
    assert!(rep.expr_types.values().any(|bt| matches!(
        bt.as_algebra(),
        Some(t) if t.kind == DivisionAlgebraKind::Complex && t.carrier == ScalarCarrier::F64
    )));
    Ok(())
}

#[test]
fn tuple_destructure_full_check_module_accepts_complex_destructure() {
    let src = r#"
struct ComplexF64 { c_re: f64, c_im: f64 }
complex(r: f64, i: f64) -> ComplexF64 = ComplexF64(c_re: r, c_im: i);

f(z: ComplexF64) -> ComplexF64 = {
    (a, b) = (z.c_re, z.c_im);
    inf = 1.0 / 0.0;
    if b == inf { complex(inf, b) } else { complex(a, b) }
};
"#;
    let mut interner = Interner::new();
    let (_p, _r, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        typed.diags.as_slice().is_empty(),
        "unexpected full check_module diagnostics: {:?}",
        typed.diags.as_slice()
    );
}

#[test]
fn tuple_destructure_negative_controls_reject_invalid_slots() -> TestRes {
    let neg_cases = [
        (
            "complex in tuple slot 0 passed to complex()",
            "f() = { (a, b) = (complex(1.0, 2.0), 3.0); complex(a, b) };",
            E_ALG_INVALID_OP,
        ),
        (
            "complex in tuple slot 1 passed to complex()",
            "f() = { (a, b) = (1.0, complex(2.0, 3.0)); complex(a, b) };",
            E_ALG_INVALID_OP,
        ),
        (
            "carrier mismatch across destructured tuple slots",
            "f() = { (a, b) = (1.0f32, 2.0); complex(a, b) };",
            E_ALG_CARRIER_MISMATCH,
        ),
        (
            "unit mismatch across destructured tuple slots",
            "f() = { (a, b) = (1.0 with units(\"V\"), 2.0 with units(\"A\")); complex(a, b) };",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "annotated tuple narrows complex into f64 in slot 1",
            "f() = { (a, b): (f64, f64) = (1.0, complex(2.0, 3.0)); a };",
            E_ALG_INVALID_OP,
        ),
        (
            "annotated tuple unit mismatch in slot 1",
            concat!(
                "f() = { (a, b): (f64 with units(\"V\"), f64 with units(\"V\")) = ",
                "(1.0 with units(\"V\"), 2.0 with units(\"A\")); a };",
            ),
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "negative int interval preserved through tuple destructuring",
            "f() = { (a, b) = (-5, 2); isqrt(a) };",
            E_ALG_INT_DOMAIN,
        ),
        (
            "non-algebra tuple slot rejected by complex()",
            "f(flag: bool) = { (a, b) = (1.0, flag); complex(a, b) };",
            E_ALG_INVALID_OP,
        ),
    ];

    for (label, src, expected_code) in neg_cases {
        let rep = run_ast(src)?;
        assert!(
            rep.diagnostics.iter().any(|d| d.code.0 == expected_code),
            "negative control `{label}` expected `{expected_code}`, got: {:?}",
            rep.diagnostics
        );
    }
    Ok(())
}
