//! Comprehensive edge-case tests covering float/rat/bytes/array operators,
//! literal parsing, narrowing edge cases, failure/pattern helpers, repair
//! fallback selection, declarations, inline tests, and diagnostics.

use zed_check::check_module_source;
use zed_check::diag::{E_NOT_CALLABLE, E_TYPE_REFUSAL, refusal_diag};
use zed_check::failure::{
    CheckExpectation, ElsePatKind, bind_pat_type, check_subtype_with_repairs, classify_else_pat,
    extract_payload_for_tag,
};
use zed_check::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
use zed_check::lit::{
    eval_const_f64, eval_const_int, parse_float_lexeme, parse_float_singleton, parse_int_lexeme,
};
use zed_check::repairs::{
    FailureRepairRequest, synthesize_failure_repairs, synthesize_mismatch_repairs, wrap_span_repair,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, Pat, PatField};
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeRefusal};

fn check(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

#[test]
fn literal_parsers_and_float_range_bounds() {
    let mut arena = TypeArena::new();

    assert_eq!(parse_int_lexeme("", false), None);
    assert_eq!(parse_int_lexeme("0x", false), None);
    assert_eq!(parse_int_lexeme("0o", false), None);
    assert_eq!(parse_int_lexeme("0b", false), None);
    assert_eq!(parse_int_lexeme("123", true), Some(Int::from(-123)));
    assert_eq!(parse_int_lexeme("0x10", true), Some(Int::from(-16)));
    assert_eq!(parse_int_lexeme("0o10", false), Some(Int::from(8)));
    assert_eq!(parse_int_lexeme("0O10", false), Some(Int::from(8)));
    assert_eq!(parse_int_lexeme("0b101", false), Some(Int::from(5)));
    assert_eq!(parse_int_lexeme("0B101", false), Some(Int::from(5)));
    assert_eq!(parse_int_lexeme("0X10", false), Some(Int::from(16)));
    assert!(parse_int_lexeme("999999999999999999999999999999999", true).is_some());
    assert_eq!(
        parse_int_lexeme("99999999999999999999999999999999z", false),
        None
    );

    let mut lit_interner = Interner::new();
    let mut lit_ast = AstArena::new();
    let sp0 = Span::synthetic();
    let bad_sym = lit_interner.intern("not_a_num");
    let e_bool = lit_ast.alloc_expr(zed_syntax::ast::Expr::Bool(true), sp0);
    let e_bad_int = lit_ast.alloc_expr(zed_syntax::ast::Expr::Int(bad_sym), sp0);
    let e_bad_flt = lit_ast.alloc_expr(zed_syntax::ast::Expr::Float(bad_sym), sp0);
    assert_eq!(
        eval_const_int(&lit_ast, &lit_interner, zed_syntax::ast::ExprId(999)),
        None
    );
    assert_eq!(eval_const_int(&lit_ast, &lit_interner, e_bool), None);
    assert_eq!(
        eval_const_f64(&lit_ast, &lit_interner, zed_syntax::ast::ExprId(999)),
        None
    );
    assert_eq!(eval_const_f64(&lit_ast, &lit_interner, e_bool), None);
    assert_eq!(eval_const_f64(&lit_ast, &lit_interner, e_bad_int), None);
    assert_eq!(eval_const_f64(&lit_ast, &lit_interner, e_bad_flt), None);

    assert!(parse_float_lexeme("1.5f64", false).is_some());
    assert!(parse_float_lexeme("1.5f32", true).is_some());
    assert!(parse_float_lexeme("1.5f16", false).is_some());
    assert!(parse_float_lexeme("1.5bf16", true).is_some());
    assert!(parse_float_lexeme("not_a_float", false).is_none());

    assert!(parse_float_singleton(&mut arena, "1.5f64", true).is_some());
    assert!(parse_float_singleton(&mut arena, "1.5f32", true).is_some());
    assert!(parse_float_singleton(&mut arena, "1.5f16", true).is_some());
    assert!(parse_float_singleton(&mut arena, "1.5bf16", true).is_some());
    assert!(parse_float_singleton(&mut arena, "bad", false).is_none());

    // Negative & integer bounds on float ranges (`f64`, `f16`, `bf16`),
    // plus literal types, partial arrow, `_`, record type, multi-arg atom type.
    let src = r#"
type F64Neg = f64[-1.5..=2.5];
type F64IntBound = f64[-1..=2];
type F16Rng = f16[0.0..=1.0];
type Bf16Rng = bf16[0.0..=1.0];
type PartialMap = int ->? Utf8String;
type LitTypes = 1.5 | 1.5r | "ok" | #tag() | #pair(int, bool);
type WildRec = _ | { a: int };

f(
    a: F64Neg,
    b: F64IntBound,
    c: F16Rng,
    d: Bf16Rng,
    m: PartialMap,
    l: LitTypes,
    w: WildRec,
) -> Utf8String | #notFound = m[0];
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn float_precision_ops_concat_pow_and_atom_bubbling() {
    let src = r#"
f32_all(a: f32, b: f32) -> f32 = (-a + b) - (a * b) / b;
f16_all(a: f16, b: f16) -> f16 = (-a + b) - (a * b) / b;
bf16_all(a: bf16, b: bf16) -> bf16 = (-a + b) - (a * b) / b;
f64_union(cond: bool, a: f64[1.0..=2.0], b: f64[3.0..=4.0]) -> f64 =
    (if cond { a } else { b }) + 1.0;
f32_union(cond: bool, a: f32[0.0..=1.0], b: f32[2.0..=3.0]) -> f32 =
    (if cond { a } else { b }) + 1.0f32;
f16_union(cond: bool, a: f16[0.0..=1.0], b: f16[2.0..=3.0]) -> f16 =
    (if cond { a } else { b }) + 1.0f16;
bf16_union(cond: bool, a: bf16[0.0..=1.0], b: bf16[2.0..=3.0]) -> bf16 =
    (if cond { a } else { b }) + 1.0bf16;
int_union(cond: bool) -> int[2..=6] = (if cond { 1 } else { 5 }) + 1;
mixed_flt(cond: bool, a: f32, b: f64) -> f32 | f64 = if cond { a } else { b };

bytes_cat(a: Bytes, b: Bytes) -> Bytes = a ++ b;
arr_cat(a: [int], b: [bool]) -> [int | bool] = a ++ b;

pow_const() -> 8 = 2 ^ 3;
pow_unbounded(a: int, b: int) -> int | #invalid = a ^ b;

range_bubble(x: int, y: int) -> Range(int) | #divByZero = (x / y)..=10;
unary_only_atom() -> #err = -#err;
binary_only_atom() -> #err = #err + 1;
bad_ord() -> bool = true < false;
"#;
    let (_interner, typed) = check(src);
    // Exercise `extract_float_domain` on `f32 | f64` and `f64 | int` (`None`).
    let mut tmp_arena = TypeArena::new();
    let mix = tmp_arena.union([tmp_arena.f32_ty, tmp_arena.f64_ty]);
    assert!(zed_check::ops::extract_float_domain(&tmp_arena, mix).is_none());
    let mix_int = tmp_arena.union([tmp_arena.f64_ty, tmp_arena.int_ty]);
    assert!(zed_check::ops::extract_float_domain(&tmp_arena, mix_int).is_none());
    // Only `bad_ord` should produce an error (`E_INVALID_OPERATOR`).
    assert_eq!(
        typed.diags.error_count(),
        1,
        "expected exactly 1 error (bad_ord), got: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
}

#[test]
fn narrowing_edge_cases_and_flipped_comparisons() {
    let src = r#"
flipped_guards(x: int[0..=20], y: int[5..=10]) -> int = {
    local a = if 10 >= x + y { x } else { 0 };
    local b = if 5 <= x - y { x } else { 0 };
    local c = if 10 >= 2 * x { x } else { 0 };
    local d = if 10 == x { x } else { 0 };
    local e = if 10 != x { x } else { 0 };
    local f = if 10 <= x { x } else { 0 };
    local g = if 10 > x { x } else { 0 };
    a + b + c + d + e + f + g
};

mod_edges(x: int) -> int = {
    local a = if x mod 2 != 1 { x } else { 0 };
    local b = (if x mod 0 == 0 { x } else { 0 }) else #divByZero -> 0;
    local c = if x mod 3 != 0 { x } else { 0 };
    a + b + c
};

empty_two_var(x: int[0..=2], y: int[5..=10]) -> int[5..=10] =
    if x > y { 999 } else { y };

non_narrowable_guards(x: int, y: int, f: f64) -> int = {
    local a = if true { 1 } else { 2 };
    local b = if (x + 1) is int { 1 } else { 2 };
    local c = if x < x { 1 } else { 2 };
    local d = if (x + 1) + (y + 1) < 10 { 1 } else { 2 };
    local e = if (1 - x) < 10 { 1 } else { 2 };
    local g = if (x * y) < 10 { 1 } else { 2 };
    local h = if f < 10.0 { 1 } else { 2 };
    a + b + c + d + e + g + h
};
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn calls_decls_infix_blocks_and_inline_tests() {
    let src = r#"
@checked
@invariant(true)

sig_fn: int -> int;

struct Point { x: int, y: int }

@inline
add_pair(a: int, b: int = 1) -> int = a + b test { (1, 2) -> 3 };

ov_arity(x: int) -> int = x;
ov_arity(x: int, y: int = 0) -> int = x + y;

1 + 2;

use_calls(x: int, y: int, f: f64, fn_val: int -> int, any_v: any) -> int = {
    add_pair(1, 2);
    local t0 = #empty_ctor();
    local a = add_pair(x / y, 1) else #divByZero -> 0;
    local b = fn_val(x / y) else #divByZero -> 0;
    local c = add_pair(a: 10, 2);
    local d = abs(f);
    local e = min(f, f);
    local g = max(f, f);
    local h = x ~add_pair~ y;
    local idx_any = any_v[0] else #outOfBounds -> 0;
    local rec = { k: 1 };
    local no_else = if x > 0 { 1 };
    local no_tail = { z = 1; };
    local u, v = any_v;
    a + b + c + h
};

bad_calls(x: int) -> int = {
    local a = add_pair(bogus: 1);
    local b = add_pair(a: 1, a: 2);
    local c = ov_arity(5);
    local d = x.no_such_method();
    0
};
"#;
    let (_interner, typed) = check(src);
    let codes: Vec<&str> = typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        codes.contains(&E_NOT_CALLABLE),
        "expected E_NOT_CALLABLE for missing UFCS method, got {codes:?}"
    );
}

#[test]
fn failure_patterns_repairs_and_refusal_diagnostics() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();

    // Test `default_fallback_for_expected` across every carrier type and edge cases.
    let err_sym = interner.intern("err");
    let sp = Span::new(FileId(0), BytePos(0), BytePos(5));
    let sample = "a / b";
    for exp_ty in [
        arena.int_ty,
        arena.f64_ty,
        arena.f32_ty,
        arena.rat_ty,
        arena.bool_ty,
        arena.str_ty,
        arena.unit,
        arena.any,
    ] {
        let repairs = synthesize_failure_repairs(
            &arena,
            &interner,
            FailureRepairRequest {
                source: Some(sample),
                expr_span: sp,
                expected: exp_ty,
                unhandled_tags: &[err_sym],
                ret_annot_span: None,
                div_origin: None,
            },
        );
        assert_eq!(repairs.len(), 1);
    }

    // Empty tags -> empty repairs; `source: None` -> valid span check; empty source + empty span -> rejected.
    let empty_tags = synthesize_failure_repairs(
        &arena,
        &interner,
        FailureRepairRequest {
            source: Some(sample),
            expr_span: sp,
            expected: arena.int_ty,
            unhandled_tags: &[],
            ret_annot_span: None,
            div_origin: None,
        },
    );
    assert!(empty_tags.is_empty());

    let no_src = synthesize_failure_repairs(
        &arena,
        &interner,
        FailureRepairRequest {
            source: None,
            expr_span: sp,
            expected: arena.int_ty,
            unhandled_tags: &[err_sym],
            ret_annot_span: None,
            div_origin: None,
        },
    );
    assert_eq!(no_src.len(), 1);

    let zero_sp = Span::new(FileId(0), BytePos(0), BytePos(0));
    assert!(wrap_span_repair(zero_sp, "(", ")", "empty", Some("")).is_none());
    let oob_sp = Span::new(FileId(0), BytePos(0), BytePos(999));
    assert!(wrap_span_repair(oob_sp, "(", ")", "oob", Some("hi")).is_none());

    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    assert!(
        synthesize_mismatch_repairs(&mut arena, &interner, Some(sample), None, int_ty, bool_ty)
            .is_empty()
    );
    let same = synthesize_mismatch_repairs(
        &mut arena,
        &interner,
        Some(sample),
        Some(sp),
        int_ty,
        int_ty,
    );
    assert_eq!(same.len(), 1);

    // Test `refusal_diag` and `extract_payload_for_tag` on `Diff` and missing tag.
    let refusal = TypeRefusal::capacity_overflow("structural test");
    let rdiag = refusal_diag(sp, &refusal);
    assert_eq!(rdiag.code, E_TYPE_REFUSAL);

    let tag_a = interner.intern("a");
    let tag_b = interner.intern("b");
    let pay_a = arena.atom_payload(tag_a, arena.int_ty);
    let atom_b = arena.atom(tag_b);
    let diff_ty = arena.diff(pay_a, atom_b);
    assert_eq!(
        extract_payload_for_tag(&mut arena, diff_ty, tag_a),
        arena.int_ty
    );
    assert_eq!(
        extract_payload_for_tag(&mut arena, atom_b, tag_a),
        arena.any
    );

    // Direct `classify_else_pat` & `bind_pat_type` coverage for field/or/is/other pats.
    let mut ast = AstArena::new();
    let x_sym = interner.intern("x");
    let name_pat = ast.alloc_pat(Pat::Name(x_sym), sp);
    let field_atom = ast.alloc_pat(
        Pat::Atom {
            name: tag_a,
            positional: Vec::new(),
            fields: vec![PatField {
                name: x_sym,
                pat: Some(name_pat),
                span: sp,
            }],
        },
        sp,
    );
    assert!(matches!(
        classify_else_pat(&ast, Some(field_atom)),
        ElsePatKind::Invalid { .. }
    ));
    let lit_pat = ast.alloc_pat(Pat::Bool(true), sp);
    assert!(matches!(
        classify_else_pat(&ast, Some(lit_pat)),
        ElsePatKind::Invalid { .. }
    ));

    let or_pat = ast.alloc_pat(Pat::Or(vec![name_pat, field_atom]), sp);
    let tup_pat = ast.alloc_pat(Pat::Tuple(vec![name_pat]), sp);
    let is_pat = ast.alloc_pat(
        Pat::Is {
            binder: Some(x_sym),
            ty: zed_syntax::ast::TypeId(0),
        },
        sp,
    );

    let parsed = parse_module(FileId(0), "", &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = zed_check::TypeEnv::new(&resolved, &mut interner);
    let env_int = env.arena.int_ty;
    let env_tup = env.arena.tuple([env_int, env.arena.bool_ty]);
    assert!(matches!(
        classify_else_pat(&ast, Some(zed_syntax::ast::PatId(999))),
        ElsePatKind::Tags { .. }
    ));
    bind_pat_type(
        &mut env,
        &ast,
        &resolved,
        zed_syntax::ast::PatId(999),
        env_int,
    );
    bind_pat_type(&mut env, &ast, &resolved, or_pat, env_int);
    bind_pat_type(&mut env, &ast, &resolved, tup_pat, env_tup);
    bind_pat_type(&mut env, &ast, &resolved, tup_pat, env_int);
    bind_pat_type(&mut env, &ast, &resolved, is_pat, env_int);

    // Exercise missing `ExprId` fallback in `check_expr_iter`.
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(""),
    };
    let miss = check_expr_iter(
        &mut env,
        &inputs,
        zed_syntax::ast::ExprId(999),
        CheckMode::Synth,
        FnContext::default(),
    );
    assert_eq!(miss, env.arena.never);

    let ok = check_subtype_with_repairs(
        &mut env,
        &interner,
        Some(sample),
        env_int,
        CheckExpectation {
            expected: env_int,
            expr_id: None,
            span: sp,
            annot_span: None,
            context: "ok",
            is_return: false,
        },
    );
    assert!(ok);
}
