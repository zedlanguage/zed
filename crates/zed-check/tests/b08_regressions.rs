//! Regression tests for `zed-check` coherence, facet checking,
//! disjunction union narrowing, list `..rest` length shifting, and
//! bidirectional polymorphic numeric literals.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{E_INEXACT_LITERAL, check_module_source};
use zed_domains::{FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64};
use zed_span::FileId;
use zed_syntax::ast::{Expr, ExprId, UnaryOp};
use zed_types::{FloatDomain, TypeNode};

type TestRes = Result<(), Box<dyn Error>>;

fn diag_codes(src: &str) -> Vec<(String, String)> {
    let mut interner = Interner::new();
    let (_, res, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(res.errors.is_empty(), "resolve errors: {:?}", res.errors);
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| (d.code.to_string(), d.headline.clone()))
        .collect()
}

fn assert_clean(src: &str, label: &str) {
    let diags = diag_codes(src);
    assert!(diags.is_empty(), "{label}: unexpected diags: {diags:?}");
}

fn assert_has_code(src: &str, code: &str, label: &str) {
    let diags = diag_codes(src);
    assert!(
        diags.iter().any(|(c, _)| c == code),
        "{label}: expected `{code}`, got {diags:?}"
    );
}

#[test]
fn with_facet_and_read_facet_check_subexpressions() -> TestRes {
    // Positive controls: valid base, valid args, chained facets preserve base type.
    assert_clean(
        r#"
ok_chain(p: int) -> int = (p with taint(1)) with order(#asc);
ok_read(p: int) = p::taint;
"#,
        "valid WithFacet and ReadFacet",
    );

    // Negative controls: ill-typed base, ill-typed facet arg, ill-typed receiver,
    // and return-type mismatch on base type preserved through WithFacet.
    assert_has_code(
        r#"bad_base() = (1 + "a") with taint(#secret);"#,
        "E_INVALID_OPERATOR",
        "bad WithFacet base",
    );
    assert_has_code(
        r#"bad_arg(x: int) = x with taint(1 + "a");"#,
        "E_INVALID_OPERATOR",
        "bad WithFacet arg",
    );
    assert_has_code(
        r#"bad_read() = (1 + "a")::taint;"#,
        "E_INVALID_OPERATOR",
        "bad ReadFacet receiver",
    );
    assert_has_code(
        r#"bad_ret(s: Utf8String) -> int = s with taint(#secret);"#,
        "E_RETURN_TYPE_MISMATCH",
        "WithFacet preserves base type instead of collapsing to any",
    );
    Ok(())
}

#[test]
fn disjunction_union_narrowing_for_or_not_and_par_bool() -> TestRes {
    assert_clean(
        r#"
or_narrow(x: int | Utf8String | bool) -> int | Utf8String =
    if (x is int) || (x is Utf8String) { x } else { 0 };

de_morgan_and(x: int | Utf8String | bool) -> int | Utf8String =
    if !(x is not int && x is not Utf8String) { x } else { 0 };

par_or_narrow(x: int | Utf8String | bool) -> int | Utf8String =
    if (x is int) ||| (x is Utf8String) { x } else { 0 };

par_not_and(x: int | Utf8String | bool) -> int | Utf8String =
    if !(x is not int &&& x is not Utf8String) { x } else { 0 };

nested_pre_narrowed(x: int | Utf8String | bool) -> int | Utf8String =
    if x is not bool {
        if (x is int) || (x is Utf8String) { x } else { 0 }
    } else {
        0
    };

single_reachable_disj(x: int | Utf8String) -> int =
    if (x is int) || false { x } else { 0 };

all_unreachable_disj(x: int) -> int =
    if (x is Utf8String) || (x is bool) { "dead" } else { x };
"#,
        "valid disjunction union narrowings",
    );

    // Precision negative controls: must NOT over-narrow to `int` alone or across
    // a branch that leaves `x` unconstrained.
    assert_has_code(
        r#"
bad_union_too_narrow(x: int | Utf8String | bool) -> int =
    if (x is int) || (x is Utf8String) { x } else { 0 };
"#,
        "E_RETURN_TYPE_MISMATCH",
        "disjunction must retain Utf8String in union",
    );
    assert_has_code(
        r#"
bad_partial_disj(x: int | Utf8String | bool, b: bool) -> int =
    if (x is int) || b { x } else { 0 };
"#,
        "E_RETURN_TYPE_MISMATCH",
        "unconstrained disjunct must prevent narrowing x",
    );
    Ok(())
}

#[test]
fn list_rest_pattern_shifts_array_length_domain() -> TestRes {
    assert_clean(
        r#"
tail_exact(xs: [int; 3], fb: [int; 2]) -> [int; 2] =
    match xs { [a, ..rest] -> rest, _ -> fb };
tail_empty(xs: [int; 3], fb: [int; 0]) -> [int; 0] =
    match xs { [a, b, c, ..rest] -> rest, _ -> fb };
tail_zero_prefix(xs: [int; 3]) -> [int; 3] =
    match xs { [..rest] -> rest, _ -> xs };
tail_unbounded(xs: [int]) -> [int] =
    match xs { [a, ..rest] -> rest, _ -> [] };
tail_union(xs: [int; 3] | [int; 5], fb: [int; 2]) -> [int; 2] | [int; 4] =
    match xs { [a, ..rest] -> rest, _ -> fb };
"#,
        "list ..rest shifts sized-array length accurately",
    );

    // Array literal `[10, 20, 30]` lowers to `TypeNode::Array { len: Some({3}) }`;
    // `[a, ..rest]` must shift `rest`'s length domain to `{2}` (`[int; 2]`), NOT `{3}`.
    let lit_src = r#"
tail_lit() = match [10, 20, 30] { [a, ..rest] -> rest, _ -> [0, 0] };
"#;
    let mut interner = Interner::new();
    let (_, res, typed) = check_module_source(FileId(0), lit_src, &mut interner);
    assert!(res.errors.is_empty());
    assert!(
        !typed.has_errors(),
        "tail_lit had errors: {:?}",
        typed.diags.as_slice()
    );
    let has_len_2_rest = typed.expr_types.iter().any(|(_, &tid)| {
        matches!(
            typed.arena.get(tid),
            Some(zed_types::TypeNode::Array { len: Some(dom), .. })
                if dom.interval().as_singleton() == Some(&zed_num::Int::from(2))
        )
    });
    assert!(
        has_len_2_rest,
        "array literal ..rest must bind with exact shifted length 2"
    );

    // Precision negative control: `[a, ..rest]` on `[int; 3]` has length 2, NOT 3.
    assert_has_code(
        r#"
tail_wrong_len(xs: [int; 3]) -> [int; 3] = match xs { [a, ..rest] -> rest, _ -> xs };
"#,
        "E_RETURN_TYPE_MISMATCH",
        "rest of [int; 3] must not type as [int; 3]",
    );
    Ok(())
}

#[test]
fn polymorphic_numeric_literals_exact_adoption() -> TestRes {
    assert_clean(
        r#"
int_in_f64_bind() -> f64 = { local x: f64 = 1; x };
int_in_f64_ret() -> f64 = 1;
neg_int_in_f64() -> f64 = -1;
neg_int_in_int() -> int = -1;
neg_var(x: int) -> int = -x;
int_in_f32() -> f32 = 1;
int_in_f16() -> f16 = 1;
int_in_bf16() -> bf16 = 1;
int_in_rat() -> rat = 1;
float_in_rat() -> rat = 0.5;
neg_float_in_rat() -> rat = -0.5;
neg_float_in_f64() -> f64 = -0.5;
neg_float_in_f32() -> f32 = -0.5;
float_in_f32() -> f32 = 0.5;
float_in_f16() -> f16 = 0.5;
float_in_bf16() -> bf16 = 0.5;
default_int() -> int = { local x = 1; x };
exact_2_53() -> f64 = 9007199254740992;
"#,
        "exact polymorphic numeric literals",
    );
    Ok(())
}

#[test]
fn inexact_numeric_literals_emit_e_inexact_literal_and_reject_mismatches() -> TestRes {
    // 2^53 + 1 is not exact in f64 -> E_INEXACT_LITERAL with 4 normative repair options.
    let mut interner = Interner::new();
    let (_, res, typed) = check_module_source(
        FileId(0),
        r#"inexact_f64() -> f64 = { local x: f64 = 9007199254740993; x };"#,
        &mut interner,
    );
    assert!(res.errors.is_empty());
    let inexact = typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_INEXACT_LITERAL);
    assert!(
        inexact.is_some(),
        "expected {E_INEXACT_LITERAL}, got {:?}",
        typed.diags.as_slice()
    );
    if let Some(d) = inexact {
        let notes = d.notes.join("\n");
        assert!(notes.contains("`int`"), "missing int repair: {notes}");
        assert!(notes.contains("`rat`"), "missing rat repair: {notes}");
        assert!(
            notes.contains("9007199254740992"),
            "missing nearest representable repair: {notes}"
        );
        assert!(
            notes.contains("inexact()"),
            "missing explicit inexact() repair: {notes}"
        );
    }

    assert_has_code(
        r#"inexact_neg_f64() -> f64 = -9007199254740993;"#,
        E_INEXACT_LITERAL,
        "negative inexact integer in f64",
    );
    assert_has_code(
        r#"inexact_f32() -> f32 = 16777217;"#,
        E_INEXACT_LITERAL,
        "2^24 + 1 inexact in f32",
    );
    assert_has_code(
        r#"explicit_suffix_mismatch() -> f64 = 0.5f32;"#,
        "E_RETURN_TYPE_MISMATCH",
        "explicit float suffix must not coerce",
    );
    assert_has_code(
        r#"exact_float_out_of_range() -> f64[0.0..=10.0] = 20;"#,
        "E_RETURN_TYPE_MISMATCH",
        "exact integer out of refined float range must emit E_RETURN_TYPE_MISMATCH",
    );
    let huge_digits = "9".repeat(320);
    assert_has_code(
        &format!("overflow_int_in_f64() -> f64 = {huge_digits};"),
        E_INEXACT_LITERAL,
        "overflowing integer in f64 must emit E_INEXACT_LITERAL",
    );
    assert_has_code(
        r#"neg_float_in_str() -> Utf8String = -0.5;"#,
        "E_RETURN_TYPE_MISMATCH",
        "negative float in non-numeric context must emit E_RETURN_TYPE_MISMATCH",
    );
    assert_has_code(
        r#"neg_int_in_str() -> Utf8String = -1;"#,
        "E_RETURN_TYPE_MISMATCH",
        "negative int in non-numeric context must emit E_RETURN_TYPE_MISMATCH",
    );
    Ok(())
}

#[test]
fn record_and_float_overload_coherence_precision() -> TestRes {
    assert_clean(
        r#"
struct S0 { tag: #t0, x: int }
struct S1 { tag: #t1, x: int }
handle(s: S0) -> int = s.x;
handle(s: S1) -> int = s.x + 1;

band(x: f64[0.0..=1.0]) -> int = 0;
band(x: f64[2.0..=3.0]) -> int = 1;

covered(x: f64[0.0..=2.0]) -> int = 0;
covered(x: f64[1.0..=3.0]) -> int = 1;
covered(x: f64[1.0..=2.0]) -> int = 2;
"#,
        "disjoint struct, disjoint float, and covered float overloads",
    );

    assert_has_code(
        r#"
struct A { a: int }
struct B { b: int }
ov_rec(x: A) -> int = x.a;
ov_rec(x: B) -> int = x.b;
"#,
        "E_OVERLOAD_OVERLAP",
        "open records lacking disjoint atom discriminant must overlap",
    );
    assert_has_code(
        r#"
ov_flt(x: f64[0.0..=2.0]) -> int = 0;
ov_flt(x: f64[1.0..=3.0]) -> int = 1;
"#,
        "E_OVERLOAD_OVERLAP",
        "overlapping float intervals without specialization must fail",
    );
    Ok(())
}

fn assert_neg_lit_pair(src: &str, expected_outer: TypeNode, expected_inner: TypeNode) {
    let mut interner = Interner::new();
    let (parsed, res, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(res.errors.is_empty(), "resolve errors on `{src}`");
    assert!(
        !typed.has_errors(),
        "type errors on `{src}`: {:?}",
        typed.diags.as_slice()
    );
    let mut found = 0usize;
    for raw in 0..parsed.arena.expr_count() {
        let eid = ExprId(raw as u32);
        if let Some(Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        }) = parsed.arena.expr(eid)
        {
            let outer_ty = typed.expr_type(eid);
            let inner_ty = typed.expr_type(*operand);
            assert!(outer_ty.is_some(), "missing outer expr_type on `{src}`");
            assert!(inner_ty.is_some(), "missing operand expr_type on `{src}`");
            if let (Some(o), Some(i)) = (outer_ty, inner_ty) {
                assert_eq!(
                    typed.arena.get(o),
                    Some(&expected_outer),
                    "outer unary neg type mismatch on `{src}`"
                );
                assert_eq!(
                    typed.arena.get(i),
                    Some(&expected_inner),
                    "inner positive literal operand type mismatch on `{src}`"
                );
            }
            found += 1;
        }
    }
    assert_eq!(found, 1, "expected exactly 1 unary neg expr in `{src}`");
}

#[test]
fn neg_literal_adoption_records_positive_operand_singleton() {
    assert_neg_lit_pair(
        "neg_int_in_f64() -> f64 = -1;",
        TypeNode::Float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
            -1.0,
        )))),
        TypeNode::Float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
            1.0,
        )))),
    );
    assert_neg_lit_pair(
        "neg_float_in_f32() -> f32 = -0.5;",
        TypeNode::Float(FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(
            -0.5,
        )))),
        TypeNode::Float(FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(
            0.5,
        )))),
    );
    assert_neg_lit_pair(
        "neg_int_in_f16() -> f16 = -1;",
        TypeNode::Float(FloatDomain::F16(FloatInterval16::singleton(
            CanonF16::from_f64(-1.0),
        ))),
        TypeNode::Float(FloatDomain::F16(FloatInterval16::singleton(
            CanonF16::from_f64(1.0),
        ))),
    );
    assert_neg_lit_pair(
        "neg_float_in_bf16() -> bf16 = -0.5;",
        TypeNode::Float(FloatDomain::Bf16(FloatIntervalBf16::singleton(
            CanonBf16::from_f64(-0.5),
        ))),
        TypeNode::Float(FloatDomain::Bf16(FloatIntervalBf16::singleton(
            CanonBf16::from_f64(0.5),
        ))),
    );
    assert_neg_lit_pair(
        "neg_zero_in_f32() -> f32 = -0.0;",
        TypeNode::Float(FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(
            -0.0,
        )))),
        TypeNode::Float(FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(
            0.0,
        )))),
    );
    assert_neg_lit_pair(
        "neg_int_in_rat() -> rat = -1;",
        TypeNode::Rat,
        TypeNode::Rat,
    );
}
