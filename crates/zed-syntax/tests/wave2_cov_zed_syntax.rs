//! Wave 2 coverage tests for `zed-syntax` (`ast/gen_walk_expr.rs`,
//! `parser/remap.rs`, `parser/grammar_block.rs`).

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{analyze_loop_syntax, parse_expr, parse_module, parse_type};

fn parse_loop_and_analyze(src: &str) -> zed_syntax::LoopSyntaxSummary {
    let mut interner = Interner::new();
    let (arena, expr, _errors) = parse_expr(FileId(0), src, &mut interner);
    analyze_loop_syntax(&arena, &interner, expr)
}

#[test]
fn gen_walk_expr_all_frames_and_expr_children() {
    // Comprehensive loop body exercising every Expr variant in gen_walk_expr.rs:
    // - try_visit_frames_lookback:
    //   1. `x::frames[t - 1]` (Index + ReadFacet frames, no bound facet)
    //   2. `(x::frames with bound(4))[t - 1]` (Index + WithFacet + ReadFacet frames -> hits push_call_arg_values on facet args!)
    //   3. `(x::frames with bound(4))` (standalone WithFacet on frames, no Index)
    //   4. `x::frames` (standalone ReadFacet frames, no Index/WithFacet)
    //   5. `(a.b)::frames[0]` (expr_name -> None branch)
    // - push_generic_expr_children:
    //   Unary, Annotated, Is, Field, SafeField, ReadFacet (non-frames),
    //   Binary, InfixCall, Index (non-frames), Range (bounded + unbounded),
    //   Call (with positional + named + shorthand args), MethodCall, WithFacet (non-frames),
    //   Without (with and without args!), Remap, Tuple, Array, ParBool, Display::Set,
    //   StringInterp (text + hole), Record (value Some + value None), Display::Map,
    // - push_control_expr_children:
    //   If (with else + without else), Else (multiple arms), Match (with guard + without guard),
    //   With (record update), fallthrough literal/name.
    let src = r#"loop t {
        let a = x::frames[t - 1];
        let b = (x::frames with bound(4))[t - 1];
        let c = x::frames with bound(2, k: 3);
        let d = x::frames;
        let e = (rec.sub)::frames[0];
        let u = -a;
        let an = (a : int);
        let is_ok = a is int;
        let fld = rec.x;
        let sfld = rec?.y;
        let rf = rec::meta;
        let bin = a + b;
        let inf = a `add` b;
        let idx = arr[0];
        let r1 = 0..10;
        let r2 = 0..;
        let cl = f(a, k: b, flag:);
        let mc = arr.map(a);
        let wf = rec with tag(a);
        let wo1 = rec without tag;
        let wo2 = rec without tag(a, k: b);
        let rm = m as k -> v into k -> v + 1;
        let tup = (a, b);
        let ar = [a, b];
        let pb = (a == 1) &&& (b == 2);
        let st = {a, b};
        let si = "hello {a} world";
        let rc = { p: a, q: };
        let mp = { a -> b, c -> d };
        let i1 = if a > 0 { b } else { c };
        let i2 = if a > 0 { b };
        let el = a else { #notFound -> 0, _ -> 1 };
        let mt = match a { 0 if b > 0 -> 1, _ -> 2 };
        let wu = rec with { x = a, y = b };
        wu
    }"#;
    let sum = parse_loop_and_analyze(src);
    assert!(sum.frame_lookbacks.len() >= 5);
}

#[test]
fn parser_remap_all_forms_and_error_recovery() {
    let valid_cases = [
        // Standard chained keys -> val
        "m as k1 -> k2 -> v into k2 -> k1 -> v",
        // Underscore binders in `as`
        "m as _ -> _ into 1 -> 2",
        // Wrapped parenthesized `as (...)` and `into (...)` + postfix suffix on wrapped into
        "m as (k -> v) into (k -> v + 1).len()",
        // Input tupled keys -> val
        "m as (k1, k2) -> v into (k2, k1) -> v",
        // Output labeled tuple keys (with both labeled & unlabeled elements, nested parens/brackets, labeled & unlabeled val!)
        "m as (k1, k2) -> v into (row: f(k1, arr[0]), k2) -> val: v + 1",
        "m as (k1, k2) -> v into (row: k1, col: k2) -> v >< +",
        // Output labeled non-tuple levels
        "m as k -> v into a: k -> b: v",
        // All bare reducer ops + general postfix reducer + Binary Reduce inside parens
        "m as k -> v into k -> v >< +",
        "m as k -> v into k -> v >< *",
        "m as k -> v into k -> v >< ++",
        "m as k -> v into k -> v >< &&",
        "m as k -> v into k -> v >< ||",
        "m as k -> v into k -> v >< combine",
        "m as k -> v into k -> (v >< combine)",
        // Wrapped paren that contains nested parens/brackets/braces before `->`
        "m as (k -> v) into (f([1], {a: 1}) -> v)",
        // Non-wrapped tuple key whose inner expr is NOT a label tuple (hits unpack_single_tuple_key)
        "m as k -> v into (k + 1, k + 2) -> v",
        // Parenthesized expression without top-level arrow inside `into`
        "m as k -> v into (k + 1) -> v",
    ];
    for src in valid_cases {
        let mut interner = Interner::new();
        let (_arena, _expr, errors) = parse_expr(FileId(0), src, &mut interner);
        assert!(
            errors.is_empty(),
            "unexpected parse errors for `{src}`: {errors:?}"
        );
    }

    // Error recovery cases hitting every error branch in parser/remap.rs:
    let error_cases = [
        // Bad binder in `as`
        "m as 123 into k -> v",
        // Single-element tuple in `as` (binders.len() < 2)
        "m as (k) -> v into k -> v",
        // Bad binder inside tuple in `as`
        "m as (k1, 123) -> v into k1 -> v",
        // Missing `->` in `as` (binders.len() < 2)
        "m as k into k -> v",
        // Missing `into`
        "m as k -> v",
        // Missing `->` in `into` (levels.is_empty())
        "m as k -> v into 123",
        // Single labeled tuple key with trailing comma `(a: k1,) -> v` (keys.len() < 2 -> None!)
        "m as (k1, k2) -> v into (a: k1,) -> v",
        // Unclosed paren in `as` and `into` (find_matching_paren == None!)
        "m as (k -> v",
        "m as k -> v into (k -> v",
        "m as k -> v into (a: k, b: v",
        // Missing `->` after labeled tuple keys
        "m as (k1, k2) -> v into (a: k1, b: k2) v",
    ];
    for src in error_cases {
        let mut interner = Interner::new();
        let (_arena, _expr, errors) = parse_expr(FileId(0), src, &mut interner);
        assert!(
            !errors.is_empty(),
            "expected error for malformed remap `{src}`"
        );
    }
}

#[test]
fn parser_grammar_block_all_constructs_and_errors() {
    let valid_modules = [
        // struct grammar with labels, quantifiers (*, +, ?), sep, multiple `with facet(...)`,
        // unary minus inside facet args (after `(`, `[`, `,`, `:`), dots, `::`, string lit,
        // `bytes(...)`, rule refs, grouped alternation `(|)`.
        r#"struct Packet grammar {
            hdr: "PKT" payload: bytes(4, align: -1, range: [-2, -3], mod::f(a.b, -4))
            | items: (item+ sep ",")* opt: tag? with check(a, b: -1) with limit(10)
        }"#,
        // type matching grammar suffix
        r#"type Email = string matching grammar { user: ident "@" host: (ident sep ".")+ };"#,
    ];
    for src in valid_modules {
        let mut interner = Interner::new();
        let out = parse_module(FileId(0), src, &mut interner);
        assert!(
            out.errors.is_empty(),
            "unexpected grammar parse errors for `{src}`: {:?}",
            out.errors
        );
    }

    // Type parsing directly with matching grammar
    {
        let mut interner = Interner::new();
        let (_a, _t, errs) = parse_type(
            FileId(0),
            r#"string matching grammar { "ok" }"#,
            &mut interner,
        );
        assert!(errs.is_empty());
        let (_a2, _t2, bad_errs) = parse_type(FileId(0), "string matching 123", &mut interner);
        assert!(!bad_errs.is_empty());
    }

    // All error & recovery paths in grammar_block.rs:
    let error_modules = [
        // Missing `{` after `grammar`
        "struct S1 grammar 123",
        // Unexpected trailing tokens inside `{ ... }` WITH matching `}` (lines 40-43)
        r#"struct S2 grammar { "a" 123 }"#,
        // Missing closing `}` (lines 44-46)
        r#"struct S3 grammar { "a""#,
        // Empty sequence / trailing `|` (lines 70-73)
        r#"struct S4 grammar { "a" | }"#,
        // Missing facet name after `with` (lines 127-129)
        r#"struct S5 grammar { "a" with 123 }"#,
        // Missing `(` after facet name (lines 134-136)
        r#"struct S6 grammar { "a" with check 123 }"#,
        // Unclosed `(` in facet call (lines 140-142)
        r#"struct S7 grammar { "a" with check(1, 2 }"#,
        // Unclosed `(` in `bytes(` (lines 213-215)
        r#"struct S8 grammar { bytes(4 }"#,
        // Unexpected token in primary after `sep` (lines 234-237)
        r#"struct S9 grammar { "a" sep 123 }"#,
    ];
    for src in error_modules {
        let mut interner = Interner::new();
        let out = parse_module(FileId(0), src, &mut interner);
        assert!(!out.errors.is_empty(), "expected grammar error for `{src}`");
    }

    // Depth-limit inside parenthesized grammar primary (lines 225-227)
    let mut deep_g = String::from("struct Deep grammar { ");
    for _ in 0..390 {
        deep_g.push('(');
    }
    deep_g.push_str(r#""x""#);
    for _ in 0..390 {
        deep_g.push(')');
    }
    deep_g.push_str(" }");
    let mut interner = Interner::new();
    let out = parse_module(FileId(0), &deep_g, &mut interner);
    assert!(!out.errors.is_empty());
}

#[test]
fn remap_depth_exhaustion_terminates_without_infinite_loop() {
    // Regression test for parser/remap.rs: `as` at MAX_PARSE_DEPTH (384) must
    // advance past `as` rather than spinning forever in the Pratt loop.
    let mut deep = String::from("f(m: int) -> int = ");
    for _ in 0..384 {
        deep.push('(');
    }
    deep.push_str("m as k -> v into k -> v");
    for _ in 0..384 {
        deep.push(')');
    }
    let mut interner = Interner::new();
    let out = parse_module(FileId(0), &deep, &mut interner);
    assert!(!out.errors.is_empty());
}
