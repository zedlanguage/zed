//! Adversarial soundness, deep-nesting DoS protection, error-recovery progress,
//! `CanonFmt` idempotence/AST-preservation, and edge-branch coverage tests for
//! `zed-syntax` Slice B (`ast/`, `parser/`, `format/`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::BinOp as RichBinOp;
use zed_syntax::{
    SyntaxError, SyntaxMode, check_modules_structurally_equal_with_mode,
    format_source_canonical_with_mode, parse_expr_with_mode, parse_module_with_mode, parse_pat,
    parse_type,
};

fn parse_mod(src: &str, mode: SyntaxMode) -> (zed_syntax::ParseOutput, Interner) {
    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    (out, interner)
}

#[test]
fn slice_b_deep_nesting_dos_protection_all_grammars() {
    // 1. Deeply nested parenthesized expressions (> MAX_PARSE_DEPTH = 288).
    let deep_expr = format!("{}1{}", "(".repeat(400), ")".repeat(400));
    let mut interner = Interner::new();
    let (_, _, errs_e) =
        parse_expr_with_mode(FileId(0), &deep_expr, &mut interner, SyntaxMode::DotAssign);
    assert!(
        errs_e
            .iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
        "expected NestingTooDeep on 400-deep expr, got {:?}",
        errs_e
    );

    // 2. Deeply nested array & parenthesized types (> MAX_PARSE_DEPTH = 288).
    let deep_ty = format!("{}int{}", "[".repeat(400), "]".repeat(400));
    let mut interner_ty = Interner::new();
    let (_, _, errs_ty) = parse_type(FileId(0), &deep_ty, &mut interner_ty);
    assert!(
        errs_ty
            .iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
        "expected NestingTooDeep on 400-deep array type"
    );

    // 3. Deeply nested tuple patterns (> MAX_PAT_DEPTH = 1024).
    let deep_pat = format!("{}x{}", "(".repeat(1200), ")".repeat(1200));
    let mut interner_pat = Interner::new();
    let (_, _, errs_pat) = parse_pat(FileId(0), &deep_pat, &mut interner_pat);
    assert!(
        errs_pat
            .iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
        "expected NestingTooDeep on 1200-deep pattern"
    );

    // 4. Deeply nested braced if/else expressions (> MAX_PARSE_DEPTH = 288).
    let mut deep_if = String::from("f(c: bool) -> int = ");
    for _ in 0..350 {
        deep_if.push_str("if c { ");
    }
    deep_if.push('1');
    for _ in 0..350 {
        deep_if.push_str(" } else { 0 }");
    }
    deep_if.push(';');
    let (out_if, _) = parse_mod(&deep_if, SyntaxMode::DotAssign);
    assert!(
        out_if
            .errors
            .iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
        "expected NestingTooDeep on 350-deep if/else"
    );
}

#[test]
fn slice_b_error_recovery_always_terminates_without_panic() {
    let adversarial_inputs = [
        "",
        ";;;",
        "))))))",
        "[[[[[[",
        "{{{{{{",
        "f(x: int) -> int = (((1 + ;",
        ". = 1; x' = ; .a' = ;;;",
        "type BadArr = [int;];",
        "type BadArr2 = [int; 3 4];",
        "type BadBounds1 = int for 123;",
        "type BadBounds2 = int for A 123;",
        "type BadFacet = int with 123(x);",
        "type BadRange = int | bool .. int -> int;",
        "f(x: int) -> int { match x { 1 -> ; -> 2 } }",
        "loop i { initial .a = ; while ; a' = }",
    ];

    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for src in adversarial_inputs {
            let (out, _) = parse_mod(src, mode);
            if !src.is_empty() && src != ";;;" {
                assert!(
                    !out.errors.is_empty(),
                    "expected error on malformed input `{src}` under {mode:?}"
                );
            }
        }
    }
}

#[test]
fn slice_b_ty_ext_edge_branches_and_bounds_facets_merge() {
    // 1. Empty array shape dims `[int;]` -> error_unexpected("array shape dimension after `;`").
    let (out_empty, _) = parse_mod("type E = [int;];", SyntaxMode::DotAssign);
    assert!(!out_empty.errors.is_empty());

    // 2. Missing comma in array shape dims `[int; 3 4]` -> finish_delim_item breaks cleanly.
    let (out_nocomma, _) = parse_mod("type NC = [int; 3 4];", SyntaxMode::DotAssign);
    assert!(!out_nocomma.errors.is_empty());

    // 3. Malformed `for` bounds: missing ident after `for` and missing `in` after `for A`.
    let (out_for1, _) = parse_mod("type F1 = A -> A for 123;", SyntaxMode::DotAssign);
    assert!(!out_for1.errors.is_empty());
    let (out_for2, _) = parse_mod("type F2 = A -> A for A 123;", SyntaxMode::DotAssign);
    assert!(!out_for2.errors.is_empty());

    // 4. `with` followed by non-ident and `(` -> `eat_type_facet_head` returns None cleanly.
    let (out_w, _) = parse_mod("type W = int with 123(x);", SyntaxMode::DotAssign);
    assert!(!out_w.errors.is_empty());

    // 5. Chained parenthesized `for` bounds & chained `with` facets merging onto existing metadata.
    let (out_merge_bounds, _) = parse_mod(
        "type MB = (A -> B for A in int) for B in bool;",
        SyntaxMode::DotAssign,
    );
    assert!(
        out_merge_bounds.errors.is_empty(),
        "unexpected errors on merged bounds: {:?}",
        out_merge_bounds.errors
    );
    let (out_merge_facets, _) = parse_mod(
        "type MF = (int with unit(m)) with range(0, 10);",
        SyntaxMode::DotAssign,
    );
    assert!(
        out_merge_facets.errors.is_empty(),
        "unexpected errors on merged facets: {:?}",
        out_merge_facets.errors
    );

    // 6. Named shape dimension + wildcard extent `[f64; rows: 4, cols: _]` and valid ranged arrow.
    let (out_valid, _) = parse_mod(
        "type M = [f64; rows: 4, cols: _];\ntype R = (int | bool) .. int -> int;",
        SyntaxMode::DotAssign,
    );
    assert!(
        out_valid.errors.is_empty(),
        "unexpected errors on valid ty_ext forms: {:?}",
        out_valid.errors
    );
}

#[test]
fn slice_b_binop_as_str_and_canon_fmt_idempotence_and_ast_eq() {
    // Exercise every BinOp::as_str arm including parallel booleans and power.
    assert_eq!(RichBinOp::Or.as_str(), "||");
    assert_eq!(RichBinOp::And.as_str(), "&&");
    assert_eq!(RichBinOp::ParOr.as_str(), "|||");
    assert_eq!(RichBinOp::ParAnd.as_str(), "&&&");
    assert_eq!(RichBinOp::Eq.as_str(), "==");
    assert_eq!(RichBinOp::Ne.as_str(), "!=");
    assert_eq!(RichBinOp::Lt.as_str(), "<");
    assert_eq!(RichBinOp::Le.as_str(), "<=");
    assert_eq!(RichBinOp::Gt.as_str(), ">");
    assert_eq!(RichBinOp::Ge.as_str(), ">=");
    assert_eq!(RichBinOp::Add.as_str(), "+");
    assert_eq!(RichBinOp::Sub.as_str(), "-");
    assert_eq!(RichBinOp::Concat.as_str(), "++");
    assert_eq!(RichBinOp::Mul.as_str(), "*");
    assert_eq!(RichBinOp::Div.as_str(), "/");
    assert_eq!(RichBinOp::IntDiv.as_str(), "div");
    assert_eq!(RichBinOp::Mod.as_str(), "mod");
    assert_eq!(RichBinOp::Pow.as_str(), "^");

    // Verify CanonFmt idempotence (`fmt(fmt(src)) == fmt(src)`) and AST preservation
    // across parallel booleans, power, comments with UTF-8, DotAssign loops, and multi-arm else.
    let samples = [
        "//! UTF-8 header: α + β = γ — canonical roundtrip.\n\nf(a: bool, b: bool, x: int) -> bool = (a ||| b) &&& (x ^ 2 > 0);\n",
        "sum_n(n: int) -> int = loop i {\n  initial .acc = 0;\n  while i < n;\n  acc' = acc + i;\n}.acc;\n",
        "safe_get(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> 0;\n",
        "type Mat = [f64; rows: 4, cols: _];\n\ntype Bounded = A -> A for A in int;\n",
    ];

    for src in samples {
        let fmt1_res = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign);
        assert!(fmt1_res.is_ok(), "fmt1 failed on `{src}`: {fmt1_res:?}");
        let Ok(fmt1) = fmt1_res else { return };
        let fmt2_res =
            format_source_canonical_with_mode(FileId(0), &fmt1.formatted, SyntaxMode::DotAssign);
        assert!(
            fmt2_res.is_ok(),
            "fmt2 failed on `{}`: {fmt2_res:?}",
            fmt1.formatted
        );
        let Ok(fmt2) = fmt2_res else { return };
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "CanonFmt is not idempotent on `{src}`"
        );
        let (o1, i1) = parse_mod(src, SyntaxMode::DotAssign);
        let (o2, i2) = parse_mod(&fmt1.formatted, SyntaxMode::DotAssign);
        let eq = check_modules_structurally_equal_with_mode(
            &o1.arena,
            &i1,
            &o1.top_decls,
            &o2.arena,
            &i2,
            &o2.top_decls,
            SyntaxMode::DotAssign,
        );
        assert!(
            eq.is_ok(),
            "AST mismatch after CanonFmt on `{src}`: {:?}",
            eq.err()
        );
    }
}
