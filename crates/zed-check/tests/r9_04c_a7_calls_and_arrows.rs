//! Conformance, edge-case, and diagnostic tests for `R9-04c` Bucket `A7`:
//! - Dropping the `positional` keyword (`37 -> 36` keywords; `positional` as identifier),
//! - Universal positional / named / positional-prefix + named-suffix calls across
//!   direct, UFCS, overloaded, punned, curried (`...`), `A8` sibling-defaulted,
//!   indirect function-value, and built-in collection/scan calls,
//! - All 6 diagnostics (`E_POSITIONAL_AFTER_NAMED`, `E_DUPLICATE_ARG`, `E_UNKNOWN_ARG`,
//!   `E_HALF_NAMED_ARROW`, `E_AMBIGUOUS_OVERLOAD`, `E_PARAM_NAME_OVERLAP_MISMATCH`),
//! - All 9 `ArrowNameShape` checking sites (including multi-`_` wildcards, punned args,
//!   tuple literals & destructuring, iterative field chains, unnamed-outer HOF overloads),
//! - Strict struct exemption (`E_POSITIONAL_CTOR` untouched).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::arrow_names::slots::{
    SlotAssignError, assign_named_slots, emit_slot_error_diag, format_slot_error_reason,
    validate_call_arg_order,
};
use zed_check::arrow_names::{
    ArrowNameShape, E_AMBIGUOUS_OVERLOAD, E_DUPLICATE_ARG, E_HALF_NAMED_ARROW,
    E_PARAM_NAME_OVERLAP_MISMATCH, E_POSITIONAL_AFTER_NAMED, E_UNKNOWN_ARG,
    arrow_name_mismatch_diag, check_arrow_name_compat, join_arrow_shapes,
};
use zed_check::calls::{CallSite, ResolvedCallArg, resolve_call};
use zed_check::diag::{E_AMBIGUOUS_CALL, E_ARITY_MISMATCH, E_DUPLICATE_FIELD, E_POSITIONAL_CTOR};
use zed_check::{TypeEnv, TypedUnit, check_module_source};
use zed_intern::{Interner, SymId};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{ArrowParam, AstArena, Type as AstType};
use zed_syntax::token::{Keyword, SyntaxError};
use zed_syntax::{parse_module, parse_type};

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> (Interner, zed_syntax::ParseOutput, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, parsed, typed)
}

fn diag_codes(typed: &TypedUnit) -> Vec<String> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.to_string())
        .collect()
}

fn assert_clean(tag: &str, src: &str) {
    let (_interner, parsed, typed) = check_src(src);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse errors: {:?}",
        parsed.errors
    );
    assert!(
        !typed.has_errors(),
        "[{tag}] unexpected type errors: {:?}",
        typed.diags.as_slice()
    );
}

fn assert_has_code(tag: &str, src: &str, code: &str) -> TypedUnit {
    let (_interner, parsed, typed) = check_src(src);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse errors: {:?}",
        parsed.errors
    );
    let codes = diag_codes(&typed);
    assert!(
        codes.iter().any(|c| c == code),
        "[{tag}] expected `{code}`, got {codes:?} ({:?})",
        typed.diags.as_slice()
    );
    typed
}

#[test]
fn positional_is_normal_identifier_across_all_positions() -> TestRes {
    assert_eq!(Keyword::lookup("positional"), None);
    let src = r#"
struct positional { positional: int }
type positional_t = positional;
positional_fn(positional: int, extra: int = 1) -> int = positional + extra;
main() -> int = {
    local p = positional(positional: 5);
    local positional = 10;
    positional_fn(positional:) + positional_fn(positional: 2, extra: 3) + p.positional
};
"#;
    assert_clean("positional_ident", src);
    Ok(())
}

#[test]
fn universal_calls_direct_ufcs_punning_currying_defaults_and_builtins() -> TestRes {
    let src = r#"
sub(a: int, b: int) -> int = a - b;
tri(a: int, b: int = a + 1, c: int = b * 2) -> int = a * 100 + b * 10 + c;
struct Vec2 { x: int, y: int }
Vec2.scale(factor: int, bias: int = 0) -> int = this.x * factor + this.y + bias;

main() -> int = {
    local a = 10;
    local b = 3;
    local p = Vec2(x: 4, y: 5);
    local arr = [1, 2, 3, 4];
    local arr2 = arr.set(value: 99, index: 0);
    local sl = arr2.slice(end: 3, start: 1);
    local sc = sl.scan(f: (acc: int, v: int) -> acc + v, init: 0);
    local inc = (n: int) -> n + 1;
    local mapped1 = sc.map(f: inc);
    local mapped2 = mapped1.map(inc:);
    local r1 = sub(10, 3) + sub(a: 10, b: 3) + sub(b: 3, a: 10) + sub(10, b: 3) + sub(b:, a:);
    local r2 = 10.sub(3) + 10.sub(b: 3);
    local r3 = p.scale(2) + p.scale(2, bias: 1) + p.scale(bias: 1, factor: 2);
    local r4 = tri(1) + tri(1, c: 5) + tri(c: 5, a: 1);
    r1 + r2 + r3 + r4 + mapped2.len
};
"#;
    assert_clean("universal_calls_ok", src);
    let mut interner = Interner::new();
    let cur_parsed = parse_module(
        FileId(0),
        "sub(a: int, b: int) -> int = a - b;\nc() = (sub(10, ...), sub(a: 10, ...));\n",
        &mut interner,
    );
    assert!(
        cur_parsed.errors.is_empty(),
        "currying syntax parse errors: {:?}",
        cur_parsed.errors
    );
    Ok(())
}

#[test]
fn call_site_positional_after_named_and_duplicate_arg_diagnostics() -> TestRes {
    let pos_cases = [
        (
            "pos_direct",
            "f(a: int, b: int) -> int = a + b;\nmain() -> int = f(a: 1, 2);\n",
        ),
        (
            "pos_ufcs",
            "f(a: int, b: int, c: int) -> int = a + b + c;\nmain() -> int = 1.f(b: 2, 3);\n",
        ),
        (
            "pos_indirect",
            "run(cb: (a: int, b: int) -> int) -> int = cb(a: 1, 2);\n",
        ),
        (
            "pos_alias",
            "ov(a: int, b: int) -> int = a + b;\nov(a: Utf8String, b: int) -> int = b;\nmain() -> int = { local g = ov; g(a: 1, 2) };\n",
        ),
        (
            "pos_builtin",
            "main(xs: [int]) -> [int] | #outOfBounds = xs.set(value: 9, 0);\n",
        ),
    ];
    for (tag, src) in pos_cases {
        assert_has_code(tag, src, E_POSITIONAL_AFTER_NAMED);
    }
    let dup_cases = [
        (
            "dup_label",
            "f(a: int, b: int) -> int = a + b;\nmain() -> int = f(a: 1, a: 2);\n",
        ),
        (
            "dup_pos_named",
            "f(a: int, b: int) -> int = a + b;\nmain() -> int = f(1, a: 2);\n",
        ),
        (
            "dup_ufcs_recv",
            "sub(a: int, b: int) -> int = a - b;\nmain() -> int = 10.sub(a: 3);\n",
        ),
        (
            "dup_indirect",
            "run(cb: (a: int, b: int) -> int) -> int = cb(1, a: 2);\n",
        ),
        (
            "dup_builtin",
            "main(xs: [int]) -> [int] | #outOfBounds = xs.set(index: 0, index: 1);\n",
        ),
    ];
    for (tag, src) in dup_cases {
        assert_has_code(tag, src, E_DUPLICATE_ARG);
    }
    Ok(())
}

#[test]
fn call_site_unknown_arg_typo_notes_and_arity_diagnostics() -> TestRes {
    let typo_unit = assert_has_code(
        "unknown_typo",
        "greet(alpha: int, beta: int) -> int = alpha + beta;\nmain() -> int = greet(alpa: 1, beta: 2);\n",
        E_UNKNOWN_ARG,
    );
    let typo_notes: String = typo_unit
        .diags
        .as_slice()
        .iter()
        .flat_map(|d| d.notes.iter())
        .cloned()
        .collect::<Vec<_>>()
        .join(" ");
    assert!(
        typo_notes.contains("did you mean `alpha:`"),
        "expected Levenshtein typo suggestion, got: {typo_notes}"
    );
    assert_has_code(
        "method_recv_label_blocked",
        "struct Pt { x: int }\nPt.inc(delta: int) -> int = this.x + delta;\nmain() -> int = Pt(x: 1).inc(Pt: Pt(x: 2));\n",
        E_UNKNOWN_ARG,
    );
    let unnamed_unit = assert_has_code(
        "unknown_unnamed_arrow",
        "run(cb: (int, int) -> int) -> int = cb(a: 1, b: 2);\n",
        E_UNKNOWN_ARG,
    );
    assert!(
        unnamed_unit
            .diags
            .as_slice()
            .iter()
            .any(|d| d.headline.contains("unnamed function type")),
        "expected unnamed-arrow headline: {:?}",
        unnamed_unit.diags.as_slice()
    );
    assert_has_code(
        "unknown_builtin_set",
        "main(xs: [int]) -> [int] | #outOfBounds = xs.set(bogus: 0, value: 1);\n",
        E_UNKNOWN_ARG,
    );
    assert_has_code(
        "unknown_builtin_get",
        "main() -> int | #notFound = Map((\"a\", 1)).get(bogus: \"a\");\n",
        E_UNKNOWN_ARG,
    );
    assert_has_code(
        "multi_ov_uniform_unknown",
        "f(a: int) -> int = a;\nf(b: bool) -> int = 1;\nmain() -> int = f(zzz: 1);\n",
        E_UNKNOWN_ARG,
    );
    assert_has_code(
        "single_too_many_args",
        "f(a: int) -> int = a;\nmain() -> int = f(1, 2);\n",
        E_ARITY_MISMATCH,
    );
    assert_has_code(
        "single_missing_required",
        "f(a: int, b: int) -> int = a + b;\nmain() -> int = f(a: 1);\n",
        E_ARITY_MISMATCH,
    );
    Ok(())
}

#[test]
fn half_named_arrows_multi_wildcards_and_duplicate_arrow_params() -> TestRes {
    for bad in ["(a: int, int) -> int", "(int, b: int) -> int"] {
        let mut interner = Interner::new();
        let (_, _, errs) = parse_type(FileId(0), bad, &mut interner);
        assert!(
            errs.iter()
                .any(|e| matches!(e, SyntaxError::HalfNamedArrow { .. })),
            "expected HalfNamedArrow for `{bad}`, got {errs:?}"
        );
    }
    let mut interner = Interner::new();
    let mut ast = AstArena::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(10));
    let t_int = ast.alloc_type(AstType::Name(vec![interner.intern("int")]), sp);
    let half_ty = ast.alloc_type(
        AstType::Arrow {
            params: vec![
                ArrowParam {
                    name: Some(interner.intern("a")),
                    ty: t_int,
                },
                ArrowParam {
                    name: None,
                    ty: t_int,
                },
            ],
            partial: false,
            ret: t_int,
        },
        sp,
    );
    let decl = ast.alloc_decl(
        zed_syntax::ast::Decl::Signature {
            local: false,
            name: interner.intern("f"),
            ty: half_ty,
        },
        sp,
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&ast, &[decl], &interner, &prelude);
    let typed = zed_check::check_unit(&ast, &[decl], &resolved, &mut interner, None);
    assert!(diag_codes(&typed).iter().any(|c| c == E_HALF_NAMED_ARROW));

    // P0-1 regression: multiple `_` wildcard params in arrow types are legal; duplicate names fail.
    assert_clean(
        "multi_wildcard_arrow_params",
        r#"
sub(a: int, b: int) -> int = a - b;
tri(x: int, a: int, y: int) -> int = x + a + y;
w2: (_: int, _: int) -> int = sub;
w3: (_: int, a: int, _: int) -> int = tri;
w3_end: (_: int, _: int, a: int) -> int = (x: int, y: int, a: int) -> x + y + a;
main() -> int = w2(10, 3) + w3(1, 2, 3) + w3_end(1, 2, a: 3);
"#,
    );
    assert_has_code(
        "dup_arrow_param",
        "f: (a: int, a: int) -> int;\n",
        E_DUPLICATE_FIELD,
    );
    Ok(())
}

#[test]
fn overload_disambiguation_by_names_and_unnamed_outer_hof() -> TestRes {
    assert_clean(
        "distinct_name_overloads_named_call",
        "pick(a: int) -> int = a + 1;\npick(b: int) -> int = b + 2;\nmain() -> int = pick(a: 10) + pick(b: 20);\n",
    );
    let amb = assert_has_code(
        "distinct_name_overloads_pos_call",
        "pick(a: int) -> int = a + 1;\npick(b: int) -> int = b + 2;\nmain() -> int = pick(10);\n",
        E_AMBIGUOUS_OVERLOAD,
    );
    assert!(
        amb.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_AMBIGUOUS_OVERLOAD && d.repairs.len() == 2)
    );
    assert_has_code(
        "same_name_ambiguous_call",
        "ov(x: { a: int }) -> int = x.a;\nov(x: { b: int }) -> int = x.b;\nmain() -> int = ov({ a: 1, b: 2 });\n",
        E_AMBIGUOUS_CALL,
    );
    // P0-4b regression: unnamed outer arrow carrying nested named param shapes selects/rejects arms.
    assert_clean(
        "unnamed_outer_hof_overload_select",
        r#"
sub(a: int, b: int) -> int = a - b;
h(f: (a: int, b: int) -> int) -> int = f(a: 10, b: 3);
h(g: (b: int, a: int) -> int) -> int = g(b: 3, a: 10);
sel_h: ((a: int, b: int) -> int) -> int = h;
main() -> int = sel_h(sub);
"#,
    );
    assert_has_code(
        "unnamed_outer_hof_overload_reject",
        r#"
h(f: (b: int, a: int) -> int) -> int = f(b: 3, a: 10);
h(x: int) -> int = x;
bad_h: ((a: int, b: int) -> int) -> int = h;
"#,
        E_PARAM_NAME_OVERLAP_MISMATCH,
    );
    assert_has_code(
        "unnamed_outer_hof_overload_ambiguous",
        r#"
h(f: (x: int, y: int) -> int) -> int = f(x: 1, y: 2);
h(g: (p: int, q: int) -> int) -> int = g(p: 1, q: 2);
amb_h: ((a: int, b: int) -> int) -> int = h;
"#,
        E_AMBIGUOUS_OVERLOAD,
    );
    Ok(())
}

#[test]
fn arrow_name_overlap_positive_matrix_across_all_nine_sites() -> TestRes {
    let positive = r#"
sub(a: int, b: int) -> int = a - b;
add_xy(x: int, y: int) -> int = x + y;
type BinOp = (a: int, b: int) -> int;
struct Box { op: BinOp, tag: int = 0 }
struct BoxDef { op: BinOp = sub }
g_exact: (a: int, b: int) -> int = sub;
g_disjoint: (x: int, y: int) -> int = sub;
g_wild_l: (_: int, b: int) -> int = sub;
g_wild_r: (a: int, _: int) -> int = sub;
g_unnamed: (int, int) -> int = sub;
g_override_ok: (b: int, a: int) -> int = g_disjoint;
make_op(flag: bool) -> (a: int, b: int) -> int = {
    if flag { return sub; };
    add_xy
};
make_inferred() = sub;
apply(op: (a: int, b: int) -> int = sub, x: int = 10, y: int = 3) -> int = op(b: y, a: x);
ho_apply(h: (f: (a: int, b: int) -> int) -> int) -> int = h(f: sub);
ho_consumer(f: (a: int, b: int) -> int) -> int = f(b: 2, a: 9);
ov(a: int) -> int = a + 10;
ov(b: int) -> int = b + 200;
sel_a: (a: int) -> int = ov;
sel_b: (b: int) -> int = ov;
top_pair: ((a: int, b: int) -> int, int) = (sub, 1);
top_cb, _ = top_pair;
main(flag: bool) -> int = {
    local loc_ok: (x: int, y: int) -> int = sub;
    local rec = { op: sub };
    local nested = { inner: { op: sub } };
    local { op } = rec;
    local rec_upd = rec with { op = add_xy };
    local bx = Box(op: sub);
    local bd = BoxDef();
    local (tcb, _) = top_pair;
    local joined_same = if flag { sub } else { g_exact };
    local joined_diff = if flag { sub } else { add_xy };
    local m_same = match flag { true -> sub, false -> g_exact };
    local ho = (a: int, f: (int) -> int) -> f(a);
    local v_bidir = ho(f: x -> x + 1, a: 5);
    local lfn(cb: (a: int, b: int) -> int = sub) -> (a: int, b: int) -> int = cb;
    apply() + apply(op: add_xy) + apply(op:) + (Box(op:).op)(b: 1, a: 2)
        + ho_apply(ho_consumer) + g_wild_l(10, b: 3) + g_wild_r(10, 3) + g_unnamed(10, 3)
        + g_override_ok(a: 3, b: 10) + make_op(flag)(b: 3, a: 10) + make_inferred()(b: 3, a: 10)
        + loc_ok(y: 3, x: 10) + op(b: 3, a: 10) + (nested.inner.op)(b: 3, a: 10)
        + (rec_upd.op)(y: 3, x: 10) + (bx.op)(b: 3, a: 10) + (bd.op)(b: 3, a: 10)
        + top_cb(b: 3, a: 10) + tcb(b: 3, a: 10) + joined_same(b: 3, a: 10)
        + joined_diff(10, 3) + m_same(b: 3, a: 10) + lfn()(b: 3, a: 10)
        + sel_a(a: 1) + sel_b(b: 2) + v_bidir
};
"#;
    assert_clean("arrow_overlap_all_9_positive", positive);
    Ok(())
}

#[test]
fn arrow_name_overlap_negative_matrix_binds_returns_and_calls() -> TestRes {
    let neg_cases: &[(&str, &str)] = &[
        (
            "s1_swap",
            "sub(a: int, b: int) -> int = a - b;\ng: (b: int, a: int) -> int = sub;\n",
        ),
        (
            "s1_partial",
            "sub(a: int, b: int) -> int = a - b;\ng: (a: int, c: int) -> int = sub;\n",
        ),
        (
            "s1_wild_swap",
            "f(x: (_: int, a: int) -> int) -> (a: int, _: int) -> int = x;\n",
        ),
        (
            "s1_wild_mis",
            "sub(a: int, b: int) -> int = a - b;\ng: (b: int, _: int) -> int = sub;\n",
        ),
        (
            "s2_local_swap",
            "sub(a: int, b: int) -> int = a - b;\nmain() -> int = { local g: (b: int, a: int) -> int = sub; g(b: 1, a: 2) };\n",
        ),
        (
            "s3_body_swap",
            "sub(a: int, b: int) -> int = a - b;\nmk() -> (b: int, a: int) -> int = sub;\n",
        ),
        (
            "s3_ret_swap",
            "sub(a: int, b: int) -> int = a - b;\nmk() -> (b: int, a: int) -> int { return sub; }\n",
        ),
        (
            "s3_lfn_swap",
            "sub(a: int, b: int) -> int = a - b;\nmain() -> int = { local mk() -> (b: int, a: int) -> int = sub; mk()(b: 1, a: 2) };\n",
        ),
        (
            "s4_direct_swap",
            "sub(a: int, b: int) -> int = a - b;\napply(op: (b: int, a: int) -> int) -> int = op(b: 1, a: 2);\nmain() -> int = apply(sub);\n",
        ),
        (
            "s4_ind_swap",
            "sub(a: int, b: int) -> int = a - b;\nrun(h: (op: (b: int, a: int) -> int) -> int) -> int = h(op: sub);\n",
        ),
        (
            "s4_contra_ho",
            "cons(f: (b: int, a: int) -> int) -> int = f(b: 1, a: 2);\nho(h: (f: (a: int, b: int) -> int) -> int) -> int = h(f: (a: int, b: int) -> a - b);\nmain() -> int = ho(cons);\n",
        ),
        (
            "s5_def_swap",
            "sub(a: int, b: int) -> int = a - b;\napply(op: (b: int, a: int) -> int = sub) -> int = op(b: 1, a: 2);\n",
        ),
        (
            "s5_ldef_swap",
            "sub(a: int, b: int) -> int = a - b;\nmain() -> int = { local apply(op: (b: int, a: int) -> int = sub) -> int = op(b: 1, a: 2); apply() };\n",
        ),
    ];
    for &(tag, src) in neg_cases {
        assert_has_code(tag, src, E_PARAM_NAME_OVERLAP_MISMATCH);
    }
    Ok(())
}

#[test]
fn arrow_name_overlap_negative_matrix_structs_puns_tuples_and_branches() -> TestRes {
    let neg_cases: &[(&str, &str)] = &[
        (
            "s6_sdef_swap",
            "sub(a: int, b: int) -> int = a - b;\nstruct BadBox { op: (b: int, a: int) -> int = sub }\n",
        ),
        (
            "s6_ctor_swap",
            "sub(a: int, b: int) -> int = a - b;\nstruct Box { op: (b: int, a: int) -> int }\nmain() -> int = (Box(op: sub).op)(b: 1, a: 2);\n",
        ),
        (
            "s6_with_swap",
            "sub(a: int, b: int) -> int = a - b;\nflip(b: int, a: int) -> int = b - a;\nmain() -> int = { local r = { op: sub }; local r2 = r with { op = flip }; (r2.op)(1, 2) };\n",
        ),
        (
            "s7_ov_swap",
            "ov(a: int, b: int) -> int = a - b;\nov(a: Utf8String, b: Utf8String) -> Utf8String = a;\ng: (b: int, a: int) -> int = ov;\n",
        ),
        // P0-2 regressions: punned args on direct call, indirect HOF call, and struct ctor!
        (
            "p02_pun_direct",
            "sub_ba(b: int, a: int) -> int = b - a;\napply(op: (a: int, b: int) -> int) -> int = op(a: 1, b: 2);\nmain() -> int = { local op = sub_ba; apply(op:) };\n",
        ),
        (
            "p02_pun_indirect",
            "sub_ba(b: int, a: int) -> int = b - a;\nrun(h: (op: (a: int, b: int) -> int) -> int) -> int = { local op = sub_ba; h(op:) };\n",
        ),
        (
            "p02_pun_ctor",
            "sub_ba(b: int, a: int) -> int = b - a;\nstruct Box { op: (a: int, b: int) -> int }\nmain() -> int = { local op = sub_ba; (Box(op:).op)(a: 1, b: 2) };\n",
        ),
        // P0-3 regressions: tuple literal top-level/local shape check & destructured cb mismatch!
        (
            "p03_top_tuple",
            "sub_ba(b: int, a: int) -> int = b - a;\npair: ((a: int, b: int) -> int, int) = (sub_ba, 1);\n",
        ),
        (
            "p03_local_tuple",
            "sub_ba(b: int, a: int) -> int = b - a;\nmain() -> int = { local pair: ((a: int, b: int) -> int, int) = (sub_ba, 1); local (_, v) = pair; v };\n",
        ),
    ];
    for &(tag, src) in neg_cases {
        assert_has_code(tag, src, E_PARAM_NAME_OVERLAP_MISMATCH);
    }
    assert_has_code(
        "s7_ov_ambiguous",
        "ov(a: int) -> int = a + 1;\nov(b: int) -> int = b + 2;\ng: (z: int) -> int = ov;\n",
        E_AMBIGUOUS_OVERLOAD,
    );
    assert_has_code(
        "joined_diff_branch_unnamed",
        "f1(a: int, b: int) -> int = a - b;\nf2(x: int, y: int) -> int = x + y;\nmain(c: bool) -> int = { local g = if c { f1 } else { f2 }; g(a: 1, b: 2) };\n",
        E_UNKNOWN_ARG,
    );
    // P0-3 iterative `SafeField` resolution on optional record.
    assert_clean(
        "p03_safe_field_iter",
        "sub(a: int, b: int) -> int = a - b;\nmain(flag: bool) -> int = { local opt = if flag { { op: sub } } else { #none }; local f = opt?.op; (f else #none -> sub)(10, 2) };\n",
    );
    Ok(())
}

#[test]
fn struct_exemption_and_large_arity_slots_unit_api() -> TestRes {
    assert_has_code(
        "struct_all_pos",
        "struct Point { x: int, y: int }\nmain() -> int = Point(1, 2).x;\n",
        E_POSITIONAL_CTOR,
    );
    assert_has_code(
        "struct_mixed_pos_named",
        "struct Point { x: int, y: int }\nmain() -> int = Point(1, y: 2).x;\n",
        E_POSITIONAL_CTOR,
    );
    let mut interner = Interner::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(4));
    let syms: Vec<SymId> = (0..24).map(|i| interner.intern(&format!("p{i}"))).collect();
    let rev_syms: Vec<SymId> = syms.iter().copied().rev().collect();
    let defaults = vec![false; 24];
    let parsed = parse_module(FileId(0), "", &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let ty = env.arena.int_ty;
    let mut dup_args: Vec<ResolvedCallArg> = syms
        .iter()
        .map(|&s| ResolvedCallArg {
            label: Some(s),
            ty,
            span: sp,
        })
        .collect();
    dup_args.push(ResolvedCallArg {
        label: Some(syms[0]),
        ty,
        span: sp,
    });
    assert!(!validate_call_arg_order(&mut env, &interner, &dup_args));

    let rev_args: Vec<ResolvedCallArg> = rev_syms
        .iter()
        .map(|&s| ResolvedCallArg {
            label: Some(s),
            ty,
            span: sp,
        })
        .collect();
    assert!(assign_named_slots(Some(&syms), &defaults, &rev_args, false).is_ok());
    let mut pos_after = rev_args.clone();
    pos_after[20].label = None;
    assert!(matches!(
        assign_named_slots(Some(&syms), &defaults, &pos_after, false),
        Err(SlotAssignError::PositionalAfterNamed { .. })
    ));
    let mut extra = rev_args;
    extra.push(ResolvedCallArg {
        label: Some(interner.intern("missing_big")),
        ty,
        span: sp,
    });
    assert!(matches!(
        assign_named_slots(Some(&syms), &defaults, &extra, false),
        Err(SlotAssignError::UnknownArg {
            unnamed_callee: false,
            ..
        })
    ));
    Ok(())
}

#[test]
fn large_arity_arrow_compat_join_and_source_check() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(4));
    let wild = interner.intern("_");
    let syms: Vec<SymId> = (0..24).map(|i| interner.intern(&format!("p{i}"))).collect();
    let rev_syms: Vec<SymId> = syms.iter().copied().rev().collect();
    let mk_arrow = |ns: &[SymId]| ArrowNameShape::Arrow {
        param_names: Some(ns.to_vec().into_boxed_slice()),
        param_shapes: vec![ArrowNameShape::None; ns.len()].into_boxed_slice(),
        ret_shape: Box::new(ArrowNameShape::None),
    };
    let (s_fwd, s_rev) = (mk_arrow(&syms), mk_arrow(&rev_syms));
    assert!(check_arrow_name_compat(&s_fwd, &s_fwd, wild).is_ok());
    let mm = check_arrow_name_compat(&s_fwd, &s_rev, wild)
        .err()
        .ok_or("expected large-arity mismatch")?;
    let diag = arrow_name_mismatch_diag(&interner, &mm, sp, Some(sp));
    assert_eq!(diag.code.as_str(), E_PARAM_NAME_OVERLAP_MISMATCH);

    let (f_sym, g_sym) = (interner.intern("f"), interner.intern("g"));
    let rec_a = ArrowNameShape::Record(Box::new([(f_sym, s_fwd.clone()), (g_sym, s_fwd)]));
    let rec_b = ArrowNameShape::Record(Box::new([(f_sym, s_rev.clone()), (g_sym, s_rev)]));
    let tup_a = ArrowNameShape::Tuple(Box::new([rec_a, ArrowNameShape::None]));
    let tup_b = ArrowNameShape::Tuple(Box::new([rec_b, ArrowNameShape::None]));
    assert!(matches!(
        join_arrow_shapes(&tup_a, &tup_b),
        ArrowNameShape::Tuple(_)
    ));
    assert!(
        join_arrow_shapes(
            &ArrowNameShape::Tuple(Box::new([ArrowNameShape::None])),
            &ArrowNameShape::Tuple(Box::new([ArrowNameShape::None])),
        )
        .is_none()
    );

    let mut big_src = String::from("big(");
    for i in 0..20 {
        if i > 0 {
            big_src.push_str(", ");
        }
        let _ = write!(big_src, "p{i}: int");
    }
    big_src.push_str(") -> int = p0 + p19;\nmain() -> int = { local cb = big; big(");
    for i in (0..20).rev() {
        if i < 19 {
            big_src.push_str(", ");
        }
        let _ = write!(big_src, "p{i}: {i}");
    }
    big_src.push_str(") + cb(");
    for i in (0..20).rev() {
        if i < 19 {
            big_src.push_str(", ");
        }
        let _ = write!(big_src, "p{i}: {i}");
    }
    big_src.push_str(") };\n");
    assert_clean("large_arity_direct_and_indirect", &big_src);
    Ok(())
}

#[test]
fn builtin_named_matrix_and_typo_levenshtein_edges() -> TestRes {
    assert_clean(
        "builtin_named_matrix",
        r#"
struct DualBox { f1: (a: int, b: int) -> int, f2: (a: int, b: int) -> int }
type DualRec = { f1: (a: int, b: int) -> int, f2: (a: int, b: int) -> int };
use_dual(b: DualBox, r: DualRec) -> int = (b.f1)(b: 1, a: 2) + (r.f2)(b: 1, a: 2);
main() -> int = {
    local arr = [1, 2, 3];
    local a2 = arr.push(value: 4);
    local a3 = a2.set(0, value: 99);
    local a4 = a3.concat(other: [5]);
    local f = a4.filter(f: x -> x > 0);
    local g = f[0] else #outOfBounds -> 0;
    local rng = 1..<5;
    local rg = rng.get(index: 1) else #outOfBounds -> 0;
    local s = Set(1, 2).insert(value: 3);
    local has = s.contains(value: 1);
    local m = Map(("a", 1));
    local mv = m.get(key: "a") else #notFound -> 0;
    local m2 = m.remove(key: "a");
    if has { g + rg + mv + m2.len } else { 0 }
};
"#,
    );
    assert_has_code(
        "builtin_pos_named_dup",
        "main(xs: [int]) -> [int] | #outOfBounds = xs.set(0, index: 1);\n",
        E_DUPLICATE_ARG,
    );
    assert_has_code(
        "builtin_excess_pos_then_named",
        "main(xs: [int]) -> [int] | #outOfBounds = xs.set(0, 1, index: 2);\n",
        E_ARITY_MISMATCH,
    );
    let closer = assert_has_code(
        "typo_closer_match",
        "f(abxx: int, abxy: int) -> int = abxx + abxy;\nmain() -> int = f(abxz: 1, abxx: 2);\n",
        E_UNKNOWN_ARG,
    );
    assert!(
        closer
            .diags
            .as_slice()
            .iter()
            .flat_map(|d| d.notes.iter())
            .any(|n| n.contains("abxy:") || n.contains("available parameters"))
    );
    assert_has_code(
        "typo_tiebreak",
        "f(abx: int, aby: int) -> int = abx + aby;\nmain() -> int = f(abz: 1, aby: 2);\n",
        E_UNKNOWN_ARG,
    );
    assert_has_code(
        "multi_ov_uniform_dup",
        "ov(a: int, b: int) -> int = a + b;\nov(a: Utf8String, b: Utf8String) -> Utf8String = a;\nmain() -> int = ov(1, a: 2);\n",
        E_DUPLICATE_ARG,
    );
    Ok(())
}

#[test]
fn nested_compat_and_slot_error_formatting_unit_api() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(4));
    let (wild, a, b, f_sym) = (
        interner.intern("_"),
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("f"),
    );
    let arr_ab = ArrowNameShape::Arrow {
        param_names: Some(Box::new([a, b])),
        param_shapes: Box::new([ArrowNameShape::None, ArrowNameShape::None]),
        ret_shape: Box::new(ArrowNameShape::None),
    };
    let arr_ba = ArrowNameShape::Arrow {
        param_names: Some(Box::new([b, a])),
        param_shapes: Box::new([ArrowNameShape::None, ArrowNameShape::None]),
        ret_shape: Box::new(ArrowNameShape::None),
    };
    assert!(arr_ab.arrow_ret_shape().is_some() && ArrowNameShape::None.arrow_ret_shape().is_none());
    let (tup_a, tup_b) = (
        ArrowNameShape::Tuple(Box::new([arr_ab.clone()])),
        ArrowNameShape::Tuple(Box::new([arr_ba.clone()])),
    );
    assert!(check_arrow_name_compat(&tup_a, &tup_b, wild).is_err());
    let (rec_a, rec_b) = (
        ArrowNameShape::Record(Box::new([(f_sym, arr_ab)])),
        ArrowNameShape::Record(Box::new([(f_sym, arr_ba)])),
    );
    assert!(check_arrow_name_compat(&rec_a, &rec_b, wild).is_err());

    let parsed = parse_module(FileId(0), "", &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let errs = [
        SlotAssignError::PositionalAfterNamed {
            arg_idx: 1,
            span: sp,
        },
        SlotAssignError::DuplicateArg {
            slot: 0,
            label: None,
            first_span: sp,
            dup_span: sp,
        },
        SlotAssignError::UnknownArg {
            label: a,
            span: sp,
            unnamed_callee: true,
        },
        SlotAssignError::MissingRequired {
            slot: 0,
            name: None,
        },
    ];
    for e in &errs {
        assert!(!format_slot_error_reason(&interner, e).is_empty());
        emit_slot_error_diag(&mut env, &interner, f_sym, None, false, e, sp);
    }
    Ok(())
}

#[test]
fn ufcs_fallback_resolve_call_unit_api() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(4));
    let parsed = parse_module(FileId(0), "inc(x: int) -> int = x + 1;\n", &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let (inc_sym, int_ty) = (interner.intern("inc"), env.arena.int_ty);
    if let Some(d) = resolved.decl_def(parsed.top_decls[0]) {
        let sig = zed_check::FnSig {
            def_id: d,
            name: inc_sym,
            params: vec![zed_check::ParamSig {
                name: interner.intern("x"),
                ty: int_ty,
                has_default: false,
                span: sp,
            }],
            ret_ty: int_ty,
            is_method: false,
            is_prelude: false,
            span: sp,
            ret_span: None,
        };
        env.fn_sigs.insert(d, sig);
        env.ufcs_by_name.entry(inc_sym).or_default().push(d);
    }
    let ufcs_ret = resolve_call(
        &mut env,
        &parsed.arena,
        &resolved,
        &interner,
        CallSite {
            call_id: zed_syntax::ast::ExprId(999),
            callee_expr: None,
            callee_ty: None,
            callee_name: inc_sym,
            span: sp,
        },
        &[ResolvedCallArg {
            label: None,
            ty: int_ty,
            span: sp,
        }],
    );
    assert_eq!(ufcs_ret, int_ty);
    Ok(())
}
