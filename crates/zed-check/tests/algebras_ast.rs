//! Iterative surface Zed AST division-algebra checker conformance and negative
//! controls (`check_ast_algebras`, `design/04-05 §8.1`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::algebras::{
    DivisionAlgebraKind, E_ALG_CARRIER_MISMATCH, E_ALG_FLOAT_LAW_REASSOC, E_ALG_INT_DOMAIN,
    E_ALG_INVALID_OP, E_ALG_NONASSOC_REDUCTION, E_ALG_NONCOMMUTATIVE_DIV,
    E_ALG_REAL_DOMAIN_NO_COMPLEX, E_ALG_UNIT_MISMATCH, ReductionDecision, ScalarCarrier,
    check_ast_algebras,
};
use zed_check::unit_check::UnitCheckEnv;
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
fn ast_check_valid_algebras_units_reductions_and_exact_int_domains() -> TestRes {
    let src = r#"
@pure
top_v: f64 with units("V") = 3.0 with units("V");
top_c: complex(f64) with units("V") = complex(top_v, 4.0 with units("V"));

struct Holder { x: int }
Holder.eval(z: complex(f64) with units("V")) -> f64 = {
    local c = conj(z);
    local nsq = normSq(c);
    local mag = abs(z);
    local rz = re(z);
    local iz = im(z);
    local inv_z = inv(z);
    _ = z * inv_z;
    local p3 = z ^ 3;
    _ = -z;
    _ = mag + rz + iz;
    nsq
};

check_ops(
    q: quat(rat),
    o: oct(rat),
    qs: [quat(rat)],
    os: [oct(rat)],
    a: f64,
    b: f32,
    c16: f16,
    cbf: bf16,
    n0: int[0..=100],
    n1: int[1..=64],
    k1: int[1..=4],
    b2: int[2..=10],
    ci: ComplexInt,
    cf: ComplexF64,
    qi: QuatInt,
    qf: QuatF64,
    oi: OctInt,
    of: OctF64
) -> int = {
    _ = complex(1.0, 2.0) / 2.0;
    _ = q * inv(q);
    _ = inv(o) * o;
    _ = o ^ 4;
    _ = qs >< (*);
    _ = os >< (+);
    _ = foldl(os, o);
    _ = foldr(os, o);
    _ = quat(1.0, [2.0, 3.0, 4.0]);
    _ = oct(1.0, [2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0]);
    _ = quat(1r, 2r, 3r, 4r);
    _ = csqrt(complex(a, a));
    _ = cexp(complex(a, a));
    _ = clog(complex(a, a));
    _ = cpow(complex(a, a), a);
    _ = hypot(a, a);
    _ = log1p(a);
    _ = expm1(a);
    _ = sqrt(a);
    _ = reassociate_add(q);
    _ = reassociate_mul(q);
    _ = (a + a) with laws(#reals);
    _ = 1.0f32 + b;
    _ = (1.0f16 + c16) * 0.0f16;
    _ = 1.0bf16 + cbf;
    _ = ci + qi + oi;
    _ = cf + qf + of;
    _ = 1r + 2r;
    _ = q - q;
    _ = quat(re(q), im(q));
    _ = oct(re(o), im(o));
    _ = quat4(1.0, 2.0, 3.0, 4.0);
    local s0 = isqrt(n0);
    local s1 = iroot(k1, n0);
    local s2 = ilog2(n1);
    local s3 = ilog(b2, n1);
    _ = isqrt(16);
    _ = isqrt(-(-25));
    s0 + s1 + s2 + s3
};

top_expr_ok = 1 + 2;
1 + 2;
"#;
    let rep = run_ast(src)?;
    assert!(
        rep.diagnostics.is_empty(),
        "unexpected algebra diagnostics: {:?}",
        rep.diagnostics
    );
    assert!(rep.checked_decls >= 5);
    assert!(rep.checked_exprs >= 40);
    assert!(
        rep.reduction_decisions
            .values()
            .any(|&d| d == ReductionDecision::OrderedAssociativeReadsLevelOrder)
    );
    assert!(
        rep.reduction_decisions
            .values()
            .any(|&d| d == ReductionDecision::CommutativeAssociative)
    );
    assert!(
        rep.reduction_decisions
            .values()
            .any(|&d| d == ReductionDecision::SequentialFoldOnly)
    );
    assert!(rep.expr_types.values().any(|bt| matches!(
        bt.as_algebra(),
        Some(t) if t.kind == DivisionAlgebraKind::Complex && t.carrier == ScalarCarrier::F64
    )));
    Ok(())
}

#[test]
fn ast_check_negative_controls_catch_all_division_algebra_violations() -> TestRes {
    let cases = [
        (
            "mismatched carrier complex(f32) * f64",
            "f(z: complex(f32), x: f64) = z * x;",
            E_ALG_CARRIER_MISMATCH,
        ),
        (
            "mismatched carrier inside complex ctor",
            "f(a: f32, b: f64) = complex(a, b);",
            E_ALG_CARRIER_MISMATCH,
        ),
        (
            "quat `/` rejected",
            "f(a: quat(f64), b: quat(f64)) = a / b;",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        (
            "oct `/` rejected",
            "f(a: oct(rat), b: oct(rat)) = a / b;",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        (
            "oct `>< (*)` rejected",
            "f(os: [oct(rat)]) = os >< (*);",
            E_ALG_NONASSOC_REDUCTION,
        ),
        (
            "float additive reassociation rejected without opt-in",
            "f(x: f64) = reassociate_add(x);",
            E_ALG_FLOAT_LAW_REASSOC,
        ),
        (
            "float multiplicative reassociation rejected without opt-in",
            "f(z: complex(f64)) = reassociate_mul(z);",
            E_ALG_FLOAT_LAW_REASSOC,
        ),
        (
            "oct multiplicative reassociation rejected",
            "f(o: oct(rat)) = reassociate_mul(o);",
            E_ALG_NONASSOC_REDUCTION,
        ),
        (
            "differing re/im units on complex rejected",
            "f(v: f64 with units(\"V\"), a: f64 with units(\"A\")) = complex(v, a);",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "mismatched units on complex add rejected",
            "f(v: complex(f64) with units(\"V\"), a: complex(f64) with units(\"A\")) = v + a;",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "real sqrt on complex rejected without silent promotion",
            "f(z: complex(f64)) = sqrt(z);",
            E_ALG_REAL_DOMAIN_NO_COMPLEX,
        ),
        (
            "out-of-domain isqrt(-1) rejected",
            "f() = isqrt(-1);",
            E_ALG_INT_DOMAIN,
        ),
        (
            "out-of-domain ilog2(0) rejected",
            "f() = ilog2(0);",
            E_ALG_INT_DOMAIN,
        ),
        (
            "out-of-domain ilog(1, 8) rejected",
            "f() = ilog(1, 8);",
            E_ALG_INT_DOMAIN,
        ),
        (
            "out-of-domain iroot(0, 8) rejected",
            "f() = iroot(0, 8);",
            E_ALG_INT_DOMAIN,
        ),
        (
            "wrong quat imag array length rejected",
            "f() = quat(1.0, [2.0, 3.0]);",
            E_ALG_INVALID_OP,
        ),
        (
            "negative pow on int complex rejected",
            "f(z: complex(int)) = z ^ -2;",
            E_ALG_INVALID_OP,
        ),
        (
            "inv on int quat rejected",
            "f(q: quat(int)) = inv(q);",
            E_ALG_INVALID_OP,
        ),
        (
            "bad unit text on type facet reported",
            "f(x: f64 with units(\"notAUnit\")) = x;",
            zed_check::E_UNIT_INVALID_TEXT,
        ),
        (
            "bad unit text on expr facet reported",
            "f() = 1.0 with units(\"notAUnit\");",
            zed_check::E_UNIT_INVALID_TEXT,
        ),
        (
            "negating affine point unit rejected",
            "f() = -(20.0 with units(\"°C\"));",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "im on affine point quat rejected",
            "f(q: quat(f64) with units(\"°C\")) = im(q);",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "mismatched units inside array literal rejected",
            "f() = [1.0 with units(\"m\"), 2.0 with units(\"s\")];",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "mismatched carrier in quat4 rejected",
            "f() = quat4(1.0, 2.0f32, 3.0, 4.0);",
            E_ALG_CARRIER_MISMATCH,
        ),
    ];

    for (label, src, expected_code) in cases {
        let rep = run_ast(src)?;
        assert!(
            rep.diagnostics.iter().any(|d| d.code.0 == expected_code),
            "case `{label}` expected `{expected_code}`, got: {:?}",
            rep.diagnostics
        );
    }

    // Cover benign AST edges (empty block, non-neg unary, unknown call, non-algebra ops, non-matching facets).
    let edges = r#"
top_tuple = (1, 2);
f(
    x: int,
    n_below: int[0..<10],
    n_open: int[0..],
    im_vec: [f64],
    flag: bool,
    s: Utf8String,
    other_f: f64 with otherFacet(1),
    bad_u1: f64 with units(1, 2),
    bad_u2: f64 with units(1),
    bad_c: complex(bool),
    bad_c_arr: complex([int]),
    other_apply: Map(int, int),
    nested_arr: [[int]],
    bool_arr: [bool],
    pair: (int, int)
) = {
    1 + 2;
    _ = !flag;
    _ = x == 1;
    _ = [];
    _ = [flag, 1];
    _ = unknown_fn(x);
    _ = (unknown_fn)(x);
    _ = (x, s);
    _ = x with otherFacet(1);
    _ = { _ = 1; };
    _ = 1 >< (+);
    _ = [1, 2] >< (-);
    _ = foldl(x, 1);
    _ = reassociate_add(flag);
    _ = conj(flag);
    _ = complex(flag, flag);
    _ = quat(1.0, im_vec);
    _ = sqrt(flag);
    _ = "hi" with units("m");
    _ = -flag;
    _ = flag + 1;
    _ = 1 + flag;
    _ = x ^ x;
    _ = x ^ (-x);
    _ = -n_open;
    _ = -(-n_open);
    _ = isqrt(n_below);
    _ = isqrt(im_vec);
    _ = (other_f, bad_u1, bad_u2, bad_c, bad_c_arr, other_apply, nested_arr, bool_arr, pair);
};
"#;
    let rep_edges = run_ast(edges)?;
    // `x ^ x`, `x ^ (-x)` (`int ^ unconstrained int`), and `isqrt(im_vec)` each produce a diagnostic.
    assert!(
        rep_edges
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_ALG_INT_DOMAIN)
    );
    assert!(
        rep_edges
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_ALG_INVALID_OP)
    );
    Ok(())
}

#[test]
fn round2_pow_traversal_scope_ctor_and_unit_facet_regressions() -> TestRes {
    // 1. Positive checks: scoped inner shadowing does NOT leak out of blocks; runtime nonneg int
    //    pow on `int`, runtime float pow, UFCS algebra calls, and valid `if`/`else`/`lambda`/local `fn`.
    let valid_src = r#"
scope_and_compound_ok(
    c: bool,
    v: complex(f64) with units("V"),
    a: complex(f64) with units("A"),
    z_int: complex(int),
    n_nonneg: int[0..],
    x: f64,
    y: f64
) -> f64 = {
    local x_v: complex(f64) with units("V") = v;
    _ = {
        local x_v: complex(f64) with units("A") = a;
        x_v + a
    };
    // Outer `x_v` must still be `"V"` (inner `"A"` binding did not leak!).
    _ = x_v + v;
    _ = if c { v } else { v };
    _ = if c { v };
    _ = z_int ^ n_nonneg;
    _ = x ^ y;
    _ = v.conj();
    _ = (x ~hypot~ y);
    _ = (v else #err -> v);
    _ = (p: complex(f64)) -> p.normSq();
    @pure local helper(u: complex(f64)) -> f64 = u.re();
    @doc("bind") bound_v: complex(f64) with units("V") = v;
    @doc("expr") bound_v + v;
    local struct LocalTag { a: int }
    _ = helper(v);
    _ = { k: 1, m: v };
    _ = { 1, 2 };
    _ = { 1 -> v };
    _ = { };
    _ = (1..=5);
    _ = (1..);
    _ = "val=${x}";
    _ = (v.c_re, v?.c_re, v::units, [1, 2][0], v with { c_re = x }, x is f64);
    _ = match c { true where c -> x, false -> y };
    _ = for i in 0..<3 where i >= 0 { i };
    _ = loop { initial s = 0; while s < 1; until s >= 1; break; return s; };
    _ = {
        local arr[i in 0..<2] = i with arr[-1] = 0;
        obj.push_it(x);
        obj*.bump(x);
        x ~custom_in~ y;
        port_out <- x;
        x
    };
    x
};
"#;
    let rep_ok = run_ast(valid_src)?;
    assert!(
        rep_ok.diagnostics.is_empty(),
        "expected 0 diagnostics on valid compound/scoped program, got: {:?}",
        rep_ok.diagnostics
    );

    // 2. Negative controls for Defects 3 & 4 (every single reproducer MUST be caught!).
    let neg_cases = [
        // Defect 3: `Pow` exponent & unit checks
        (
            "runtime int pow on unit-bearing complex rejected",
            "f(z: complex(f64) with units(\"m\"), n: int) = z ^ n;",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "unit-bearing exponent rejected",
            "f(z: complex(f64), e: int with units(\"s\")) = z ^ e;",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "potentially negative runtime int exponent on int complex rejected",
            "f(z: complex(int), n: int) = z ^ n;",
            E_ALG_INVALID_OP,
        ),
        (
            "quat ^ quat rejected",
            "f(q: quat(f64)) = q ^ q;",
            E_ALG_INVALID_OP,
        ),
        (
            "real float ^ complex rejected as real-domain-no-complex",
            "f(x: f64, z: complex(f64)) = x ^ z;",
            E_ALG_REAL_DOMAIN_NO_COMPLEX,
        ),
        (
            "unit-bearing real float ^ runtime float rejected",
            "f(x: f64 with units(\"m\"), y: f64) = x ^ y;",
            E_ALG_UNIT_MISMATCH,
        ),
        // Defect 4a: compound expression & statement traversal blind spots
        (
            "quat / quat inside if branch caught",
            "f(c: bool, a: quat(f64), b: quat(f64)) = if c { a / b } else { a };",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        (
            "sqrt(z) inside tuple caught",
            "f(z: complex(f64)) = (sqrt(z), 1);",
            E_ALG_REAL_DOMAIN_NO_COMPLEX,
        ),
        (
            "isqrt(-1) inside tuple caught",
            "f(z: complex(f64)) = (z, isqrt(-1));",
            E_ALG_INT_DOMAIN,
        ),
        (
            "quat / quat inside match arm caught",
            "f(c: bool, a: quat(f64), b: quat(f64)) = match c { true -> a / b, false -> a };",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        (
            "quat / quat inside lambda body caught",
            "f() = (a: quat(f64), b: quat(f64)) -> a / b;",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        (
            "isqrt(-1) inside else fallback caught",
            "f(x: int) = x else #err -> isqrt(-1);",
            E_ALG_INT_DOMAIN,
        ),
        (
            "quat / quat inside for body caught",
            "f(a: quat(f64), b: quat(f64)) = for i in 0..<2 { a / b };",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        (
            "isqrt(-1) inside loop body caught",
            "f() = loop { initial s = isqrt(-1); until true; };",
            E_ALG_INT_DOMAIN,
        ),
        (
            "UFCS z.sqrt() caught as real-domain-no-complex",
            "f(z: complex(f64)) = z.sqrt();",
            E_ALG_REAL_DOMAIN_NO_COMPLEX,
        ),
        (
            "quat / quat inside non-algebra method arg caught",
            "f(obj: int, a: quat(f64), b: quat(f64)) = obj.foo(a / b);",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        (
            "quat / quat inside block-local fn decl caught",
            "f(a: quat(f64), b: quat(f64)) = { local g() = a / b; g() };",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        (
            "non-linear unit inside `is` type test caught",
            "f(z: complex(f64)) = z is (complex(f64) with units(\"°C\"));",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "quat / quat inside `is` operand caught",
            "f(a: quat(f64), b: quat(f64)) = (a / b) is quat(f64);",
            E_ALG_NONCOMMUTATIVE_DIV,
        ),
        // Defect 4b: strict ctor arity & Real-component checks
        (
            "complex with 4 args rejected",
            "f() = complex(1.0, 2.0, 3.0, 4.0);",
            E_ALG_INVALID_OP,
        ),
        (
            "complex with complex real component rejected",
            "f() = complex(complex(1.0, 2.0), 3.0);",
            E_ALG_INVALID_OP,
        ),
        (
            "complex with complex imag component rejected",
            "f() = complex(1.0, complex(2.0, 3.0));",
            E_ALG_INVALID_OP,
        ),
        (
            "quat4 with array argument rejected",
            "f() = quat4(1.0, [2.0, 3.0, 4.0]);",
            E_ALG_INVALID_OP,
        ),
        (
            "quat with complex-element imag array rejected",
            "f() = quat(1.0, [complex(1.0, 2.0), complex(1.0, 2.0), complex(1.0, 2.0)]);",
            E_ALG_INVALID_OP,
        ),
        (
            "oct8 with array argument rejected",
            "f() = oct8(1.0, [2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0]);",
            E_ALG_INVALID_OP,
        ),
        (
            "complex with non-algebra second component rejected",
            "f(flag: bool) = complex(1.0, flag);",
            E_ALG_INVALID_OP,
        ),
        // Defect 4c: annotation compatibility & non-linear division-algebra unit facets
        (
            "mismatched unit annotation vs initializer rejected",
            "f(z: complex(f64) with units(\"V\")) = { local x: complex(f64) with units(\"A\") = z; x };",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "narrowing complex into real annotation rejected",
            "f(z: complex(f64)) = { local x: f64 = z; x };",
            E_ALG_INVALID_OP,
        ),
        (
            "mismatched carrier annotation vs initializer rejected",
            "f(z: complex(f32)) = { local x: complex(f64) = z; x };",
            E_ALG_CARRIER_MISMATCH,
        ),
        (
            "non-linear point unit on complex expr facet rejected",
            "f() = complex(1.0, 2.0) with units(\"°C\");",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "non-linear point unit on complex param type facet rejected",
            "f(z: complex(f64) with units(\"°C\")) = z;",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "non-linear point unit on ComplexF64 param rejected",
            "f(z: ComplexF64 with units(\"°C\")) = z;",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "non-linear point unit on pow base/exp rejected",
            "f() = (20.0 with units(\"°C\")) ^ (20.0 with units(\"°C\"));",
            E_ALG_UNIT_MISMATCH,
        ),
        (
            "non-linear point unit on runtime pow base rejected",
            "f(n: int) = (20.0 with units(\"°C\")) ^ n;",
            E_ALG_UNIT_MISMATCH,
        ),
    ];

    for (label, src, expected_code) in neg_cases {
        let rep = run_ast(src)?;
        assert!(
            rep.diagnostics.iter().any(|d| d.code.0 == expected_code),
            "regression `{label}` expected `{expected_code}`, got: {:?}",
            rep.diagnostics
        );
    }
    Ok(())
}
