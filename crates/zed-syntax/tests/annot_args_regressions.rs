//! Regression tests for `AnnotExpr` parenthesized operand disambiguation,
//! expression annotation sort-direction preservation, and trailing `...` call arguments.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{BinOp, Decl, Expr, SortDir};
use zed_syntax::ast_eq::check_modules_structurally_equal;
use zed_syntax::format::{format_expr, format_module, format_source_canonical};
use zed_syntax::parser::{parse_expr, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn annot_expr_parens_disambiguation_and_formatting() -> TestRes {
    let mut interner = Interner::new();

    // 1. `@timeout(d) -x` parses as `@timeout ((d) - x)` (`has_parens == false`, `Binary::Sub`).
    let (a1, e1, errs1) = parse_expr(FileId(0), "@timeout(d) -x", &mut interner);
    assert!(errs1.is_empty(), "unexpected errors: {errs1:?}");
    let Some(Expr::Annotated { annots, expr }) = a1.expr(e1) else {
        return Err("expected Expr::Annotated for `@timeout(d) -x`".into());
    };
    assert_eq!(annots.len(), 1);
    assert!(!annots[0].has_parens && annots[0].args.is_empty());
    assert!(matches!(
        a1.expr(*expr),
        Some(Expr::Binary { op: BinOp::Sub, .. })
    ));

    // 2. `y = @f (a + b) * c;` parses cleanly with `has_parens == false`, operand `Binary::Mul`.
    let m2 = parse_module(FileId(1), "y = @f (a + b) * c;\n", &mut interner);
    assert!(m2.errors.is_empty(), "unexpected errors: {:?}", m2.errors);
    let Some(Decl::Bind { value, .. }) = m2.arena.decl(m2.top_decls[0]) else {
        return Err("expected Decl::Bind".into());
    };
    let Some(Expr::Annotated { annots, expr }) = m2.arena.expr(*value) else {
        return Err("expected Expr::Annotated".into());
    };
    assert!(!annots[0].has_parens);
    assert!(matches!(
        m2.arena.expr(*expr),
        Some(Expr::Binary { op: BinOp::Mul, .. })
    ));
    let f2 = format_source_canonical(FileId(2), "y = @f (a + b) * c;\n")?;
    let f2_again = format_source_canonical(FileId(3), &f2.formatted)?;
    assert_eq!(f2.formatted, f2_again.formatted);

    // 3. Guard: `@timeout(d) x` parses `(d)` as annotation args (`has_parens == true`).
    let (a3, e3, errs3) = parse_expr(FileId(4), "@timeout(d) x", &mut interner);
    assert!(errs3.is_empty(), "unexpected errors: {errs3:?}");
    let Some(Expr::Annotated { annots, .. }) = a3.expr(e3) else {
        return Err("expected Expr::Annotated".into());
    };
    assert!(annots[0].has_parens && annots[0].args.len() == 1);

    // 4. Guard: `if @f(x) { 1 } else { 2 }` leaves `(x)` as operand inside `if`-head.
    let (a4, e4, errs4) = parse_expr(FileId(5), "if @f(x) { 1 } else { 2 }", &mut interner);
    assert!(errs4.is_empty(), "unexpected errors: {errs4:?}");
    let Some(Expr::If { cond, .. }) = a4.expr(e4) else {
        return Err("expected Expr::If".into());
    };
    let Some(Expr::Annotated { annots, .. }) = a4.expr(*cond) else {
        return Err("expected Expr::Annotated in if-head".into());
    };
    assert!(!annots[0].has_parens && annots[0].args.is_empty());
    Ok(())
}

#[test]
fn annot_expr_negated_operand_and_block_tail_roundtrip() -> TestRes {
    // 5. Formatter round-trip preserves parens around negated operand after `@approx(...)`.
    let src5 = "z = @approx(relErr: 1e-4) (-f(x));\n";
    let mut i_orig = Interner::new();
    let p_orig = parse_module(FileId(6), src5, &mut i_orig);
    assert!(p_orig.errors.is_empty(), "{:?}", p_orig.errors);
    let canon = format_source_canonical(FileId(7), src5)?;
    assert!(
        canon.formatted.contains("(-f(x))"),
        "expected preserved parens in canonical output:\n{}",
        canon.formatted
    );
    let plain = format_module(&p_orig.arena, &i_orig, &p_orig.top_decls);
    assert!(
        plain.contains("(-f(x))"),
        "expected preserved parens in plain formatter output:\n{plain}"
    );
    let mut i_re = Interner::new();
    let p_re = parse_module(FileId(8), &canon.formatted, &mut i_re);
    assert!(p_re.errors.is_empty(), "{:?}", p_re.errors);
    check_modules_structurally_equal(
        &p_orig.arena,
        &i_orig,
        &p_orig.top_decls,
        &p_re.arena,
        &i_re,
        &p_re.top_decls,
    )?;

    // 6. Block-tail annotated expression disambiguation and sort-dir preservation.
    let src6 = "g() = {\n  @f(asc x) z\n};\n";
    let c6 = format_source_canonical(FileId(9), src6)?;
    assert!(
        c6.formatted.contains("@f(asc x) z"),
        "expected preserved sort dir in block tail:\n{}",
        c6.formatted
    );
    Ok(())
}

#[test]
fn annot_expr_sort_dirs_and_trailing_rest_call_args() -> TestRes {
    let mut interner = Interner::new();

    // Sort directions on expression annotations survive parse, formatting, and ast_eq.
    let src_asc = "y = @f(asc x) z;\n";
    let src_desc = "y = @f(desc x) z;\n";
    let p_asc = parse_module(FileId(10), src_asc, &mut interner);
    assert!(p_asc.errors.is_empty(), "{:?}", p_asc.errors);
    let Some(Decl::Bind { value: v_asc, .. }) = p_asc.arena.decl(p_asc.top_decls[0]) else {
        return Err("expected bind decl".into());
    };
    assert_eq!(
        p_asc.arena.annot_expr_arg_sort_dir(*v_asc, 0, 0),
        Some(SortDir::Asc)
    );
    let c_asc = format_source_canonical(FileId(11), src_asc)?;
    assert!(
        c_asc.formatted.contains("asc x"),
        "sort dir lost in canon fmt:\n{}",
        c_asc.formatted
    );
    let plain_asc = format_module(&p_asc.arena, &interner, &p_asc.top_decls);
    assert!(
        plain_asc.contains("asc x"),
        "sort dir lost in plain fmt:\n{plain_asc}"
    );
    let p_desc = parse_module(FileId(12), src_desc, &mut interner);
    assert!(
        check_modules_structurally_equal(
            &p_asc.arena,
            &interner,
            &p_asc.top_decls,
            &p_desc.arena,
            &interner,
            &p_desc.top_decls,
        )
        .is_err(),
        "ast_eq must distinguish asc vs desc on expression annotations"
    );

    // Trailing `, ...` in call arguments (`syntax.peg:196`).
    let (a_rest, e_rest, errs_rest) = parse_expr(FileId(13), "f(a, ...)", &mut interner);
    assert!(errs_rest.is_empty(), "{errs_rest:?}");
    let Some(Expr::Call { args, .. }) = a_rest.expr(e_rest) else {
        return Err("expected Expr::Call".into());
    };
    assert_eq!(args.len(), 2);
    assert!(args[1].is_rest());
    assert_eq!(format_expr(&a_rest, &interner, e_rest), "f(a, ...)");
    let c_rest = format_source_canonical(FileId(14), "r = f(a, ...);\n")?;
    assert_eq!(c_rest.formatted, "r = f(a, ...);\n");

    let (_, _, errs_solo) = parse_expr(FileId(15), "f(...)", &mut interner);
    assert_eq!(errs_solo.len(), 1, "expected 1 error on f(...)");
    let (_, _, errs_mid) = parse_expr(FileId(16), "f(a, ..., b)", &mut interner);
    assert_eq!(errs_mid.len(), 1, "expected 1 error on f(a, ..., b)");
    Ok(())
}

#[test]
fn annot_leading_token_parens_and_block_items() -> TestRes {
    let cases = [
        "a = @f ((1, 2));\n",
        "b = @f ((+));\n",
        "c = @f ((a + b) ~op~ c);\n",
        "c2 = @f a ~op~ b;\n",
        "d = @f ((a ||| b) && c);\n",
        "e = @f ((a + b)(c));\n",
        "f = @f ((a is int) == true);\n",
        "g = @f ((1..=10) >< (+));\n",
        "h = @f ((r with { x = 1 }).x);\n",
        "h2 = @f r with { x = 1 };\n",
        "i = @f (a else #e -> b);\n",
        "j = @f(1) (-x - y);\n",
        "k() -> int {\n  @unit_tag(1);\n  @doc(asc k)\n  local x = 1;\n  @f(asc x) x\n}\n",
        "m() -> int {\n  @timeout(d) -x\n}\n",
        "n() -> int {\n  @f(1) x + 1;\n  return 1, 2;\n}\n",
    ];
    for (idx, src) in cases.iter().enumerate() {
        let mut i1 = Interner::new();
        let p1 = parse_module(FileId(idx as u32), src, &mut i1);
        assert!(
            p1.errors.is_empty(),
            "parse error on `{src}`: {:?}",
            p1.errors
        );
        let plain = format_module(&p1.arena, &i1, &p1.top_decls);
        let canon = format_source_canonical(FileId(100 + idx as u32), src)?;
        let mut i2 = Interner::new();
        let p2 = parse_module(FileId(200 + idx as u32), &plain, &mut i2);
        assert!(
            p2.errors.is_empty(),
            "reparse plain `{plain}`: {:?}",
            p2.errors
        );
        check_modules_structurally_equal(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
        )?;
        let canon2 = format_source_canonical(FileId(300 + idx as u32), &canon.formatted)?;
        assert_eq!(canon.formatted, canon2.formatted);
    }
    Ok(())
}

#[test]
fn annot_error_recovery_and_plain_format_entrypoints() -> TestRes {
    use zed_syntax::format::{format_stmt, format_type};
    use zed_syntax::parser::parse_type;

    let mut i_err = Interner::new();
    let e_unclosed_paren = parse_module(FileId(400), "x = @f(1;\n", &mut i_err);
    assert!(!e_unclosed_paren.errors.is_empty());
    let e_unclosed_brace = parse_module(FileId(401), "x = if @f(1) { 2;\n", &mut i_err);
    assert!(!e_unclosed_brace.errors.is_empty());
    let e_bad_tail = parse_module(FileId(402), "f() = { @a(1) x y };\n", &mut i_err);
    assert!(!e_bad_tail.errors.is_empty());

    let (at, ty_id, ty_errs) = parse_type(FileId(403), "Map(k: int, v: Utf8String)", &mut i_err);
    assert!(ty_errs.is_empty(), "{ty_errs:?}");
    assert_eq!(
        format_type(&at, &i_err, ty_id),
        "Map(k: int, v: Utf8String)"
    );

    let (as_a, blk_id, blk_errs) = parse_expr(FileId(404), "{ xs.sort(asc, k:); 0 }", &mut i_err);
    assert!(blk_errs.is_empty(), "{blk_errs:?}");
    let Some(Expr::Block { stmts, .. }) = as_a.expr(blk_id) else {
        return Err("expected Expr::Block".into());
    };
    assert_eq!(stmts.len(), 1);
    assert_eq!(format_stmt(&as_a, &i_err, stmts[0]), "xs.sort(asc, k:);");

    let p_fn = parse_module(
        FileId(405),
        "f(positional a: int = 1, (b, c): (int, int)) -> int = a + b + c;\n",
        &mut i_err,
    );
    assert!(p_fn.errors.is_empty(), "{:?}", p_fn.errors);
    let f_plain = format_module(&p_fn.arena, &i_err, &p_fn.top_decls);
    assert!(f_plain.contains("positional a: int = 1"));
    assert!(f_plain.contains("(b, c): (int, int)"));
    Ok(())
}

fn assert_plain_and_canon_roundtrip(base_id: u32, src: &str) -> TestRes {
    let mut i1 = Interner::new();
    let p1 = parse_module(FileId(base_id), src, &mut i1);
    assert!(
        p1.errors.is_empty(),
        "parse error on `{src}`: {:?}",
        p1.errors
    );
    let plain = format_module(&p1.arena, &i1, &p1.top_decls);
    let mut i2 = Interner::new();
    let p2 = parse_module(FileId(base_id + 1), &plain, &mut i2);
    assert!(
        p2.errors.is_empty(),
        "reparse plain `{plain}` failed: {:?}",
        p2.errors
    );
    check_modules_structurally_equal(&p1.arena, &i1, &p1.top_decls, &p2.arena, &i2, &p2.top_decls)?;
    let canon = format_source_canonical(FileId(base_id + 2), src)?;
    let mut i3 = Interner::new();
    let p3 = parse_module(FileId(base_id + 3), &canon.formatted, &mut i3);
    assert!(
        p3.errors.is_empty(),
        "reparse canon `{}` failed: {:?}",
        canon.formatted,
        p3.errors
    );
    check_modules_structurally_equal(&p1.arena, &i1, &p1.top_decls, &p3.arena, &i3, &p3.top_decls)?;
    let canon2 = format_source_canonical(FileId(base_id + 4), &canon.formatted)?;
    assert_eq!(canon.formatted, canon2.formatted);
    Ok(())
}

#[test]
fn annot_head_positive_brace_and_where_disambiguation() -> TestRes {
    let head_cases = [
        "y = match @f(x) { 0 -> 1 } + 2;\n",
        "y = match @f(x) { 0 -> 1 }.abs;\n",
        "y = for x in @f(xs) { x } ++ ys;\n",
        "y = if @f(x) { 1 } == 1;\n",
        "y = if @f(x) { 1 } else { 2 };\n",
        "y = if @after(x) { true } { 1 } else { 2 };\n",
        "y = for x in @after(xs) { 1, 2 } where x > 0 { x };\n",
    ];
    for (idx, src) in head_cases.iter().enumerate() {
        assert_plain_and_canon_roundtrip(500 + (idx as u32) * 10, src)?;
    }
    let mut interner = Interner::new();
    let (a_where, e_where, errs_where) = parse_expr(
        FileId(590),
        "for x in @after(xs) { 1, 2 } where x > 0 { x }",
        &mut interner,
    );
    assert!(errs_where.is_empty(), "{errs_where:?}");
    let Some(Expr::For { gens, .. }) = a_where.expr(e_where) else {
        return Err("expected Expr::For".into());
    };
    let Some(Expr::Annotated { annots, .. }) = a_where.expr(gens[0].iter) else {
        return Err("expected Expr::Annotated in for-head".into());
    };
    assert!(annots[0].has_parens && annots[0].args.len() == 1);
    Ok(())
}

#[test]
fn block_annotated_wildcards_negated_expr_stmts_and_bare_asc_trailing_comma() -> TestRes {
    let block_cases = [
        "f() -> int {\n  @doc(\"hi\") _ = compute();\n  0\n}\n",
        "f() -> int {\n  @pure(1) _, y = pair();\n  y\n}\n",
        "f() -> int {\n  @approx(relErr: 1e-4) (-f(x));\n  0\n}\n",
        "f() -> int {\n  @f(1) (-x);\n  0\n}\n",
        "f() -> int {\n  @f(1) (-x else #e -> 0);\n  0\n}\n",
        "f() -> int {\n  @f (a + b) * c;\n  0\n}\n",
    ];
    for (idx, src) in block_cases.iter().enumerate() {
        assert_plain_and_canon_roundtrip(600 + (idx as u32) * 10, src)?;
    }

    // Verify bare `asc` at the end of a wrapped multiline call still receives a trailing comma.
    let long_call = "r = very_long_sort_function_name(first_argument_value, second_argument_value, third_argument_value, fourth_argument_value, asc);\n";
    let canon = format_source_canonical(FileId(690), long_call)?;
    assert!(
        canon.formatted.contains("asc,\n"),
        "expected trailing comma after bare `asc` in multiline call:\n{}",
        canon.formatted
    );
    assert_plain_and_canon_roundtrip(691, long_call)?;
    Ok(())
}
