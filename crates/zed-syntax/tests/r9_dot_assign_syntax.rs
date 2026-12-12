//! Comprehensive syntax, verified repair, canonical formatter (110-column +
//! argument punning + `IfStyle` preservation), structural AST equality, and
//! extended loop analyzer tests for default-local / dot-exposed block syntax
//! and brace-less `if..then..else`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{BindDestructShape, Decl, DotBindMeta, Expr, IfStyle, Stmt, StmtId};
use zed_syntax::{
    CANON_LINE_WIDTH, FormatOptions, SyntaxMode, analyze_loop_syntax_ext,
    check_modules_structurally_equal, check_modules_structurally_equal_with_mode,
    format_expr_with_mode, format_module_canonical_with_mode, format_module_with_mode,
    format_source_canonical_with_mode, format_source_canonical_with_options, format_stmt_with_mode,
    parse_expr_with_mode, parse_module, parse_module_with_mode, syntax_error_to_diag,
    syntax_errors_to_diags,
};

type TestRes = Result<(), Box<dyn Error>>;

fn parse_dot_ok(src: &str) -> Result<(zed_syntax::ParseOutput, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    if !out.errors.is_empty() {
        return Err(format!(
            "expected clean DotAssign parse for `{src}`, got {:?}",
            out.errors
        )
        .into());
    }
    Ok((out, interner))
}

fn assert_dot_err_and_repairs(
    src: &str,
    expected_code: &str,
    verify_repair_indices: &[usize],
) -> TestRes {
    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        !out.errors.is_empty(),
        "expected error `{expected_code}` on `{src}`, parsed cleanly"
    );
    let diags = syntax_errors_to_diags(&out.errors);
    let hit = diags
        .iter()
        .find(|d| d.code == expected_code)
        .ok_or_else(|| format!("expected `{expected_code}` on `{src}`, got {diags:?}"))?;
    assert!(!hit.repairs.is_empty(), "expected repairs on `{src}`");
    for &idx in verify_repair_indices {
        let rep = hit
            .repairs
            .get(idx)
            .ok_or_else(|| format!("missing repair[{idx}] for `{src}`"))?;
        let patched = rep.apply(src)?;
        let mut r_int = Interner::new();
        let reparsed =
            parse_module_with_mode(FileId(0), &patched, &mut r_int, SyntaxMode::DotAssign);
        assert!(
            reparsed.errors.is_empty(),
            "repair `{}` produced `{patched}` with errors {:?} (from `{src}`)",
            rep.title,
            reparsed.errors
        );
    }
    Ok(())
}

fn positive_bindings_src() -> &'static str {
    r#"
local helper(x: int) -> int = x + 1;
struct Boxed { local hidden: int, visible: int }
(TOP_A, TOP_B) = (1, 2);
{ top_x, top_y: renamed_top } = { top_x: 3, top_y: 4 };
top_ack = port <- 0;

compute(p: (int, int), r: { a: int, b: int }) {
  bare = 1;
  typed: int = 2;
  a, b = p;
  (ta, tb) = p;
  (tc, td): (int, int) = p;
  { a: ra, b: _ } = r;
  .exp = bare + typed;
  .exp_typed: int = exp + 1;
  .pa, pb = p;
  (.da, .db) = p;
  .(wa, wb) = p;
  .(wc, _) = p;
  { .a, b: rb } = r;
  .{ a: rx, b: ry } = r;
  { a: .renamed_exp, b: _ } = r;
  .dp[i in 0..<4] = i with dp[0] = 1;
  ack_local = out::ch[0] <- 1;
  .ack_exp = out::ch <- 2;
  @checked .annot_field = 10;
  @checked(1) .adp[i in 0..<2] = i;
  single_a = { .x = 1 };
  single_b = { .x: int = 2 };
  single_c = { .{ a, b } = r };
  single_d = { (.a, b) = p };
  lp = loop i {
    initial hidden_acc = 0;
    initial .out_acc = 0;
    initial .typed_acc: int = 1;
    initial .pair_a, pair_b = (0, 1);
    initial .arr[k in 0..<2] = k;
    initial walk::frames[-1].p = 0;
    while i < 4;
    hidden_acc' = hidden_acc + 1;
    out_acc' = out_acc + 1;
  };
  sentinel = loop {
    until res' > 10;
    .res' = 11;
  };
}
"#
}

#[test]
fn positive_dot_assign_bindings_and_destructuring_metadata() -> TestRes {
    let (out, interner) = parse_dot_ok(positive_bindings_src())?;
    assert_eq!(out.arena.syntax_mode(), SyntaxMode::DotAssign);
    let compute_decl = out.top_decls.last().copied().ok_or("missing compute")?;
    let Some(Decl::Function { body, .. }) = out.arena.decl(compute_decl) else {
        return Err("expected compute function".into());
    };
    let Some(Expr::Block { stmts, tail }) = out.arena.expr(*body) else {
        return Err("expected compute block".into());
    };
    assert!(tail.is_none());
    assert!(!out.arena.is_stmt_exposed(stmts[0]));
    assert!(out.arena.stmt_exposed_names(stmts[0]).is_empty());
    assert!(out.arena.is_stmt_exposed(stmts[6]));
    assert_eq!(
        out.arena
            .stmt_exposed_names(stmts[6])
            .into_iter()
            .filter_map(|s| interner.resolve(s))
            .collect::<Vec<_>>(),
        vec!["exp"]
    );
    assert!(out.arena.stmt_target_exposed(stmts[8], 0));
    assert!(!out.arena.stmt_target_exposed(stmts[8], 1));
    assert_eq!(
        out.arena.stmt_dot_meta(stmts[10]).map(|m| &m.destruct),
        Some(&BindDestructShape::Tuple {
            whole_exposed: true
        })
    );
    assert!(matches!(
        out.arena.stmt_dot_meta(stmts[13]).map(|m| &m.destruct),
        Some(BindDestructShape::Record {
            whole_exposed: true,
            fields
        }) if fields.len() == 2 && fields[0].renamed
    ));
    Ok(())
}

#[test]
fn positive_dot_assign_indexed_ack_push_and_legacy_default() -> TestRes {
    let (out, interner) = parse_dot_ok(positive_bindings_src())?;
    let compute_decl = out.top_decls.last().copied().ok_or("missing compute")?;
    let Some(Decl::Function { body, .. }) = out.arena.decl(compute_decl) else {
        return Err("expected compute function".into());
    };
    let Some(Expr::Block { stmts, .. }) = out.arena.expr(*body) else {
        return Err("expected compute block".into());
    };
    assert!(out.arena.is_stmt_exposed(stmts[15]));
    assert_eq!(
        out.arena
            .stmt_exposed_names(stmts[15])
            .into_iter()
            .filter_map(|s| interner.resolve(s))
            .collect::<Vec<_>>(),
        vec!["dp"]
    );
    assert_eq!(
        out.arena
            .stmt_ack_target(stmts[16])
            .map(|(s, e)| (interner.resolve(s), e)),
        Some((Some("ack_local"), false))
    );
    assert_eq!(
        out.arena
            .stmt_ack_target(stmts[17])
            .map(|(s, e)| (interner.resolve(s), e)),
        Some((Some("ack_exp"), true))
    );
    assert_eq!(
        out.arena
            .stmt_exposed_names(stmts[17])
            .into_iter()
            .filter_map(|s| interner.resolve(s))
            .collect::<Vec<_>>(),
        vec!["ack_exp"]
    );
    let top_ack = out.top_decls[4];
    assert_eq!(
        out.arena
            .decl_ack_target(top_ack)
            .map(|(s, e)| (interner.resolve(s), e)),
        Some((Some("top_ack"), false))
    );
    let mut leg_int = Interner::new();
    let leg = parse_module_with_mode(
        FileId(1),
        "f() { local x = 1; x }",
        &mut leg_int,
        SyntaxMode::Legacy,
    );
    assert!(leg.errors.is_empty());
    assert_eq!(leg.arena.syntax_mode(), SyntaxMode::Legacy);
    let mut def_int = Interner::new();
    let def_mod = parse_module(FileId(2), "f() { x = 1; x }", &mut def_int);
    assert!(def_mod.errors.is_empty());
    assert_eq!(def_mod.arena.syntax_mode(), SyntaxMode::DotAssign);
    Ok(())
}

#[test]
fn positive_braceless_if_then_else_precedence_contextual_then_and_interp() -> TestRes {
    let src = r#"
sign(x: int) -> int = if x < 0 then -1 else if x > 0 then 1 else 0;
braced(x: int) -> int = if x < 0 { -1 } else if x > 0 { 1 } else { 0 };
nested(a: bool, b: bool) -> int = if a then if b then 1 else 2 else 3;
records(c: bool) = if c then { a: 1 } else { a: 2 };
empties(c: bool) = if c then {} else {};
fallback_outer(c: bool) -> int = if c then f() else g() else #err -> 0;
fallback_inner(c: bool) -> int = if c then (f() else #err -> 0) else 1;
arith_lhs(c: bool) -> int = (if c then 1 else 2) + 3;
or_lhs(c: bool, d: bool) -> bool = (if c then true else false) || d;
annot_head_1(x: bool) -> int = if @fast(x) then 1 else 2;
annot_head_2(x: bool) -> int = if @fast(1) x then 1 else 2;
contextual(outer: Obj, inner: int) -> int {
  then = 41;
  _ = outer.then(inner);
  s = "val=${if true then 1 else 2}";
  _ = s;
  then + 1
}
"#;
    let (out, _) = parse_dot_ok(src)?;
    let Some(Decl::Function { body: sign_b, .. }) = out.arena.decl(out.top_decls[0]) else {
        return Err("expected sign".into());
    };
    assert_eq!(out.arena.if_style(*sign_b), IfStyle::ThenElse);
    let Some(Decl::Function { body: braced_b, .. }) = out.arena.decl(out.top_decls[1]) else {
        return Err("expected braced".into());
    };
    assert_eq!(out.arena.if_style(*braced_b), IfStyle::Block);

    let Some(Decl::Function { body: fb_b, .. }) = out.arena.decl(out.top_decls[5]) else {
        return Err("expected fallback_outer".into());
    };
    assert!(matches!(
        out.arena.expr(*fb_b),
        Some(Expr::Else { expr, arms })
            if arms.len() == 1
                && matches!(out.arena.expr(*expr), Some(Expr::If { .. }))
                && out.arena.if_style(*expr) == IfStyle::ThenElse
    ));

    let Some(Decl::Function { body: ah1, .. }) = out.arena.decl(out.top_decls[9]) else {
        return Err("expected annot_head_1".into());
    };
    let Some(Expr::If { cond: ah1_c, .. }) = out.arena.expr(*ah1) else {
        return Err("expected if in annot_head_1".into());
    };
    assert!(matches!(
        out.arena.expr(*ah1_c),
        Some(Expr::Annotated { annots, .. }) if !annots[0].has_parens
    ));
    let Some(Decl::Function { body: ah2, .. }) = out.arena.decl(out.top_decls[10]) else {
        return Err("expected annot_head_2".into());
    };
    let Some(Expr::If { cond: ah2_c, .. }) = out.arena.expr(*ah2) else {
        return Err("expected if in annot_head_2".into());
    };
    assert!(matches!(
        out.arena.expr(*ah2_c),
        Some(Expr::Annotated { annots, .. }) if annots[0].has_parens
    ));
    Ok(())
}

#[test]
fn negative_retired_local_top_dot_wildcard_and_destruct_repairs() -> TestRes {
    assert_dot_err_and_repairs("f() { local x = 1; x }", "E_RETIRED_LOCAL_BINDING", &[0])?;
    assert_dot_err_and_repairs(
        "f() { local g() = 1; g() }",
        "E_RETIRED_LOCAL_BINDING",
        &[0],
    )?;
    assert_dot_err_and_repairs(
        "f() { r = { local x = 1 }; r }",
        "E_RETIRED_LOCAL_BINDING",
        &[0],
    )?;
    assert_dot_err_and_repairs(
        "f() { @checked local x = 1; x }",
        "E_RETIRED_LOCAL_BINDING",
        &[0],
    )?;
    assert_dot_err_and_repairs(
        "f() { loop i { local initial x = 0; while i < 1; x' = x; } }",
        "E_RETIRED_LOCAL_BINDING",
        &[0],
    )?;
    assert_dot_err_and_repairs(".CONST = 1;", "E_TOP_LEVEL_DOT_BINDING", &[0])?;
    assert_dot_err_and_repairs(".f(x: int) = x;", "E_TOP_LEVEL_DOT_BINDING", &[0])?;
    assert_dot_err_and_repairs(".dp[i in 0..<4] = i;", "E_TOP_LEVEL_DOT_BINDING", &[0])?;
    assert_dot_err_and_repairs("f() { ._ = 1; }", "E_DOT_WILDCARD", &[0])?;
    assert_dot_err_and_repairs("f(p) { (.a, ._) = p; }", "E_DOT_WILDCARD", &[0])?;
    assert_dot_err_and_repairs("f(r) { { a: ._ } = r; }", "E_DOT_WILDCARD", &[0])?;
    assert_dot_err_and_repairs(
        "f() { loop i { initial ._ = 0; while i < 1; } }",
        "E_DOT_WILDCARD",
        &[],
    )?;
    assert_dot_err_and_repairs(
        "f() { loop i { initial a, ._ = (0, 1); while i < 1; } }",
        "E_DOT_WILDCARD",
        &[],
    )?;
    assert_dot_err_and_repairs(
        "f(p) { .(.a, b) = p; }",
        "E_REDUNDANT_DOT_EXPOSURE",
        &[0, 1],
    )?;
    assert_dot_err_and_repairs(
        "f(r) { .{ .a, b } = r; }",
        "E_REDUNDANT_DOT_EXPOSURE",
        &[0, 1],
    )?;
    assert_dot_err_and_repairs(
        "f(r) { .{ a: .x, b } = r; }",
        "E_REDUNDANT_DOT_EXPOSURE",
        &[0, 1],
    )?;
    assert_dot_err_and_repairs("f(p) { .(_, _) = p; }", "E_EMPTY_DOT_EXPOSURE", &[0])?;
    assert_dot_err_and_repairs(
        "f(r) { .{ a: _, b: _ } = r; }",
        "E_EMPTY_DOT_EXPOSURE",
        &[0],
    )?;
    Ok(())
}

#[test]
fn negative_leading_dot_state_update_missing_semi_and_if_repairs() -> TestRes {
    assert_dot_err_and_repairs("f() { .x = 1; y = .x + 1; y }", "E_LEADING_DOT_EXPR", &[0])?;
    assert_dot_err_and_repairs(
        "f(c: bool) = if .c then 1 else 2;",
        "E_LEADING_DOT_EXPR",
        &[0],
    )?;
    let mut e_int = Interner::new();
    let (_, _, e_errs) = parse_expr_with_mode(FileId(0), ".", &mut e_int, SyntaxMode::DotAssign);
    assert_eq!(syntax_error_to_diag(&e_errs[0]).code, "E_LEADING_DOT_EXPR");

    // Top-level `.x' = ...;` inside a `loop` body is valid (Form 2 exposing `.x'`),
    // regardless of declaration order relative to `initial x = ...;`.
    let _ = parse_dot_ok("f() { loop i { initial x = 0; while i < 4; .x' = x + 1; }.x' }")?;
    let _ = parse_dot_ok("f() { loop i { .x' = x + 1; initial x = 0; while i < 4; }.x' }")?;
    // Recovery paths in `parse_init_target` and `consume_initial_name_list`.
    for bad_init in [
        "f() { loop { initial _ = 0; 0 } }",
        "f() { loop { initial 123 = 0; 0 } }",
        "f() { loop { initial a, 123 = (1, 2); 0 } }",
        "f() { loop { initial w::123[-1].456 = 0; 0 } }",
    ] {
        let mut bi = Interner::new();
        let po =
            zed_syntax::parse_module_with_mode(FileId(0), bad_init, &mut bi, SyntaxMode::Legacy);
        assert!(
            !po.errors.is_empty(),
            "expected parse error for `{bad_init}`"
        );
    }
    assert_dot_err_and_repairs(
        "f(c: bool) { loop i { initial x = 0; while i < 4; if c { .x' = x + 1; }; } }",
        "E_DOT_ON_STATE_UPDATE",
        &[0, 1],
    )?;
    assert_dot_err_and_repairs("f() { .x' = 1; }", "E_DOT_ON_STATE_UPDATE", &[0])?;
    assert_dot_err_and_repairs(
        "f() { loop i { initial .w::frames[-1].x = 0; while i < 4; } }",
        "E_DOT_ON_STATE_UPDATE",
        &[0],
    )?;
    assert_dot_err_and_repairs(
        "f() {\n  g()\n  .x = 1;\n}",
        "E_SYN_UNEXPECTED_TOKEN",
        &[0, 1],
    )?;
    assert_dot_err_and_repairs(
        "f(c: bool) { if c then log(); }",
        "E_IF_THEN_MISSING_ELSE",
        &[0, 1],
    )?;
    assert_dot_err_and_repairs(
        "f(c: bool) = if c { 1 } else 2;",
        "E_MIXED_IF_BRANCH_FORM",
        &[0],
    )?;
    assert_dot_err_and_repairs(
        "f(c: bool) = if c then { x = 1; x } else 2;",
        "E_MIXED_IF_BRANCH_FORM",
        &[],
    )?;
    assert_dot_err_and_repairs(
        "f(c: bool) = if c then 1 else { x = 1; x };",
        "E_MIXED_IF_BRANCH_FORM",
        &[],
    )?;
    assert_dot_err_and_repairs(
        "f(c1: bool, c2: bool) = if c1 then 1 else if c2 { 2 } else { 3 };",
        "E_MIXED_IF_BRANCH_FORM",
        &[],
    )?;
    assert_dot_err_and_repairs(
        "f(c1: bool, c2: bool) = if c1 { 1 } else if c2 then 2 else 3;",
        "E_MIXED_IF_BRANCH_FORM",
        &[],
    )?;
    Ok(())
}

#[test]
fn canonical_formatter_punning_and_110_column_width() -> TestRes {
    assert_eq!(CANON_LINE_WIDTH, 110);
    assert_eq!(FormatOptions::default(), FormatOptions::dot_assign());
    assert_eq!(FormatOptions::dot_assign().line_width, 110);
    assert_eq!(FormatOptions::dot_assign().mode, SyntaxMode::DotAssign);

    let pun_src = "\
build(uf: int, pl: int, pr: int, pk: int) = EgRebuildStep(uf: uf, sl: slots, pl: pl, pr: pr, pk: pk, ch: false);\n\
keep_cmt(pl: int) = Foo(pl: /* keep */ pl);\n";
    let res = format_source_canonical_with_mode(FileId(0), pun_src, SyntaxMode::DotAssign)?;
    assert!(res.changed);
    assert!(
        res.formatted
            .contains("EgRebuildStep(uf:, sl: slots, pl:, pr:, pk:, ch: false)"),
        "expected punned args:\n{}",
        res.formatted
    );
    assert!(
        res.formatted.contains("Foo(pl: /* keep */ pl)"),
        "comment between label and value must inhibit punning:\n{}",
        res.formatted
    );
    let res2 = format_source_canonical_with_options(
        FileId(0),
        &res.formatted,
        FormatOptions::dot_assign(),
    )?;
    assert!(!res2.changed);
    assert_eq!(res2.formatted, res.formatted);

    let fit_108 = "struct FitAt108 { alpha_field_aa: int, beta_field_bb: int, gamma_field_cc: int, delta_field_dd: int }\n";
    assert!(fit_108.trim_end().len() <= 110 && fit_108.trim_end().len() > 100);
    let fit_out = format_source_canonical_with_mode(FileId(1), fit_108, SyntaxMode::DotAssign)?;
    assert_eq!(fit_out.formatted.lines().count(), 1);

    let wrap_over = "struct WrapOver110 { alpha_field_aaaa: int, beta_field_bbbb: int, gamma_field_cccc: int, delta_field_dddd: int }\n";
    assert!(wrap_over.trim_end().len() > 110);
    let wrap_out = format_source_canonical_with_mode(FileId(2), wrap_over, SyntaxMode::DotAssign)?;
    assert!(wrap_out.formatted.lines().count() > 1);
    Ok(())
}

fn full_dot_assign_format_src() -> &'static str {
    r#"
local priv_fn(x: int) -> int = x + 1;

struct Pair { local tag: int, val: int }

(TOP_A, TOP_B) = (1, 2);

{ rx, ry: rz } = { rx: 1, ry: 2 };

top_ack = port <- 1;

demo(c: bool, p: (int, int), r: { a: int, b: int }) {
  // comment before binding
  x = 1;
  .y: int = x + 2;
  .a, b = p;
  (.c1, c2) = p;
  .(w1, _) = p;
  { .a, b: renamed_b } = r;
  .{ a: ra, b: _ } = r;
  .dp[i in 0..<4] = i with dp[0] = 0;
  @checked .af = 3;
  @checked .adp[i in 0..<2] = i;
  ack0 = port::out[0] <- x;
  .ack1 = port::out <- y;
  s1 = if c then a + b else if !c then c1 else 0;
  s2 = if c then (f() else #err -> 0) else 1;
  s3 = (if c then 1 else 2) + 3;
  s4 = (if c then true else false) || c;
  s5 = if c then f() else g() else #err -> 0;
  s6 = if c { 1 } else { 2 };
  s7 = EgStep(a: a, b: b, c: 0);
  lp = loop i {
    initial acc = 0;
    initial .out_v = 0;
    initial .typed_v: int = 1;
    initial .pa, pb = (0, 1);
    initial .arr[k in 0..<2] = k;
    initial lp::frames[-1].acc = 0;
    while i < 4;
    acc' = acc + 1;
    out_v' = out_v + 1;
  };
}
"#
}

#[test]
fn canonical_and_direct_formatters_strict_idempotence() -> TestRes {
    let c1 = format_source_canonical_with_mode(
        FileId(3),
        full_dot_assign_format_src(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!c1.formatted.contains("  local "));
    assert!(c1.formatted.contains("local priv_fn"));
    assert!(c1.formatted.contains("local tag: int"));
    assert!(c1.formatted.contains("EgStep(a:, b:, c: 0)"));
    assert!(
        c1.formatted
            .contains("if c then a + b else if !c then c1 else 0")
    );
    assert!(c1.formatted.contains("if c { 1 } else { 2 }"));
    let c2 = format_source_canonical_with_mode(FileId(3), &c1.formatted, SyntaxMode::DotAssign)?;
    assert!(!c2.changed);
    assert_eq!(c2.formatted, c1.formatted);

    let (parsed, interner) = parse_dot_ok(&c1.formatted)?;
    let d1 = format_module_with_mode(
        &parsed.arena,
        &interner,
        &parsed.top_decls,
        SyntaxMode::DotAssign,
    );
    let (reparsed, r_int) = parse_dot_ok(&d1)?;
    let d2 = format_module_with_mode(
        &reparsed.arena,
        &r_int,
        &reparsed.top_decls,
        SyntaxMode::DotAssign,
    );
    assert_eq!(d1, d2);

    let cm = format_module_canonical_with_mode(
        &parsed.arena,
        &interner,
        &parsed.top_decls,
        SyntaxMode::DotAssign,
    );
    let (cm_p, cm_i) = parse_dot_ok(&cm)?;
    assert_eq!(
        format_module_canonical_with_mode(
            &cm_p.arena,
            &cm_i,
            &cm_p.top_decls,
            SyntaxMode::DotAssign,
        ),
        cm
    );

    let mut tmp_i = Interner::new();
    let (e_a2, e_i2, e_errs) = parse_expr_with_mode(
        FileId(4),
        "if c then a else b",
        &mut tmp_i,
        SyntaxMode::DotAssign,
    );
    assert!(e_errs.is_empty());
    assert_eq!(
        format_expr_with_mode(&e_a2, &tmp_i, e_i2, SyntaxMode::DotAssign),
        "if c then a else b"
    );
    if let Some(Decl::Function { body, .. }) = parsed
        .arena
        .decl(*parsed.top_decls.last().ok_or("missing")?)
        && let Some(Expr::Block { stmts, .. }) = parsed.arena.expr(*body)
    {
        assert_eq!(
            format_stmt_with_mode(&parsed.arena, &interner, stmts[0], SyntaxMode::DotAssign),
            "x = 1;"
        );
    }
    Ok(())
}

fn mods_eq(a: &str, b: &str, mode: Option<SyntaxMode>) -> Result<bool, Box<dyn Error>> {
    let (p1, i1) = parse_dot_ok(a)?;
    let (p2, i2) = parse_dot_ok(b)?;
    let r = match mode {
        Some(m) => check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            m,
        ),
        None => check_modules_structurally_equal(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
        ),
    };
    Ok(r.is_ok())
}

#[test]
fn ast_eq_distinguishes_if_style_and_dot_meta() -> TestRes {
    assert!(!mods_eq(
        "f(c: bool) = if c then 1 else 2;",
        "f(c: bool) = if c { 1 } else { 2 };",
        Some(SyntaxMode::DotAssign)
    )?);
    assert!(!mods_eq("f() { .x = 1; }", "f() { x = 1; }", None)?);
    assert!(!mods_eq(
        "f(p) { .(a, b) = p; }",
        "f(p) { (.a, .b) = p; }",
        None
    )?);
    Ok(())
}

#[test]
fn ast_eq_mode_aware_punning_equivalence() -> TestRes {
    let a = "f(x: int) = g(x: x);";
    let b = "f(x: int) = g(x:);";
    assert!(mods_eq(a, b, Some(SyntaxMode::DotAssign))?);
    assert!(mods_eq(b, a, Some(SyntaxMode::DotAssign))?);
    assert!(mods_eq(a, b, None)?);
    assert!(!mods_eq(a, b, Some(SyntaxMode::Legacy))?);
    Ok(())
}

#[test]
fn analyze_loop_syntax_ext_tracks_exposed_vars_and_nested_outer_updates() -> TestRes {
    let src = r#"
f(n: int, c: bool) {
  r = loop i {
    initial hidden = 0;
    initial .sum = 0;
    initial .cnt: int = 0;
    initial .pa, pb = (0, 1);
    initial .vec[k in 0..<2] = k;
    while i < n;
    .sentinel' = i;
    inner = loop j {
      initial hidden = 10;
      while j < 2;
      hidden' = hidden + 1;
      sum' = sum + 1;
      if c {
        cnt' <- 1;
        vec'[0] <- 2;
      } else {
        pa*.push(1);
      };
      _ = match j { 0 where sum > 0 -> 1, _ -> 2 };
      _ = for k in 0..<2 where k >= 0 { k + 1 };
      _ = (j -> { sum' = 99; 0 });
      _ = (sum + 1, [cnt]);
      _ = f(x: sum) else #e -> 0;
    };
    _ = inner;
    hidden' = hidden + 1;
    sum' = sum + 1;
  };
  r
}
"#;
    let (out, interner) = parse_dot_ok(src)?;
    let Some(Decl::Function { body, .. }) = out.arena.decl(out.top_decls[0]) else {
        return Err("expected fn".into());
    };
    let Some(Expr::Block { stmts, .. }) = out.arena.expr(*body) else {
        return Err("expected block".into());
    };
    let Some(Stmt::Bind { value: loop_id, .. }) = out.arena.stmt(stmts[0]) else {
        return Err("expected loop bind".into());
    };
    let ext = analyze_loop_syntax_ext(&out.arena, &interner, *loop_id);
    let exposed: Vec<&str> = ext
        .exposed_gen_vars
        .iter()
        .filter_map(|&s| interner.resolve(s))
        .collect();
    assert_eq!(exposed, vec!["sum", "cnt", "pa", "vec", "sentinel"]);

    let outer_written: Vec<&str> = ext
        .outer_loop_updates
        .iter()
        .filter_map(|u| u.base_sym.and_then(|s| interner.resolve(s)))
        .collect();
    assert_eq!(outer_written, vec!["sum", "cnt", "vec", "pa"]);
    Ok(())
}

#[test]
fn if_expr_failure_arms_and_mixed_recovery() -> TestRes {
    for ok_src in [
        "f(c: bool) = if c { g() } else #err -> 0;",
        "f(c: bool) = if c { g() } else #err(x) -> x;",
        "f(c: bool) = if c { g() } else (#a | #b) -> 0;",
    ] {
        let (parsed, interner) = parse_dot_ok(ok_src)?;
        let out = format_module_canonical_with_mode(
            &parsed.arena,
            &interner,
            &parsed.top_decls,
            SyntaxMode::DotAssign,
        );
        assert!(out.contains("else"), "expected failure arm in `{out}`");
    }
    for bad_src in [
        "f(c: bool) = if c { 1 } else #err;",
        "f(c: bool) = if c { 1 } else #err(1);",
        "f(c: bool) = if c { 1 } else (1);",
        "f(a: bool, b: bool) = if a then 1 else if b 2 else 3;",
        "f(a: bool, b: bool) = if a then 1 else if b { 2 };",
    ] {
        let mut interner = Interner::new();
        let out = parse_module_with_mode(FileId(9), bad_src, &mut interner, SyntaxMode::DotAssign);
        assert!(!out.errors.is_empty(), "expected error for `{bad_src}`");
    }
    Ok(())
}

#[test]
fn dot_bind_and_destruct_edge_recovery_and_legacy_isolation() -> TestRes {
    let ok_cases = [
        "f(p: (int, int), r: { a: int, b: int }) {\n  x: (int, int) = p;\n  .a, .b = p;\n  (t1, t2): (int, int) = p;\n  { a, b }: { a: int, b: int } = r;\n  _ = x;\n  _ = (t1, t2, a, b);\n}",
        "f(x: int) { x: int; }",
    ];
    for src in ok_cases {
        let _ = parse_dot_ok(src)?;
    }
    let err_cases = [
        ".",
        "(a, b) = (1, 2)\nx = 3;",
        "f(p) { (a, b) = p\nx = 1; }",
        "f() { g()\n.x = 1 y; }",
        "f() { x: (int = 1; }",
        "f() { a, 1; }",
        "f() { (a = 1; }",
        "f() { { a = 1; }",
        "f(p) { (1, a) = p; }",
        "f(p) { (1; }",
        "f(r) { { 1, a } = r; }",
        "f(r) { { 1; }",
        "f() { x = .; }",
        "f() { loop i { initial 1 = 0; initial a, 1 = 0; initial w::1[0].2 = 0; while i < 1; } }",
    ];
    for src in err_cases {
        let mut interner = Interner::new();
        let out = parse_module_with_mode(FileId(10), src, &mut interner, SyntaxMode::DotAssign);
        assert!(!out.errors.is_empty(), "expected error for `{src}`");
    }
    for leg_src in [
        "f() { .ack = p <- 1; }",
        "f(p) { .(a, b) = p; }",
        "f(r) { .{ a } = r; }",
    ] {
        let mut interner = Interner::new();
        let out = parse_module_with_mode(FileId(11), leg_src, &mut interner, SyntaxMode::Legacy);
        assert!(
            !out.errors.is_empty(),
            "expected legacy err for `{leg_src}`"
        );
    }
    Ok(())
}

#[test]
fn ast_dot_assign_tables_and_canon_edge_cases() -> TestRes {
    assert!(
        format_source_canonical_with_mode(FileId(12), "\"unterminated", SyntaxMode::DotAssign)
            .is_err()
    );
    assert!(
        format_source_canonical_with_mode(
            FileId(13),
            "f() { local x = 1; }",
            SyntaxMode::DotAssign
        )
        .is_err()
    );

    let mut leg_i = Interner::new();
    let leg = parse_module_with_mode(
        FileId(14),
        "f() { local h = 1; e = 2; }",
        &mut leg_i,
        SyntaxMode::Legacy,
    );
    assert!(leg.errors.is_empty());
    let dot_from_leg = format_module_canonical_with_mode(
        &leg.arena,
        &leg_i,
        &leg.top_decls,
        SyntaxMode::DotAssign,
    );
    assert!(dot_from_leg.contains("h = 1;") && dot_from_leg.contains(".e = 2;"));

    let edge_src = "local (LA, LB) = (1, 2);\nf(r: { a: int }) {\n  _ = 1;\n  { a: .ax } = r;\n  loop i {\n    initial .acc = 0 with carryForward;\n    initial .arr[k in 0..<2] = k;\n    initial lp::frames[-1].arr = 0;\n    while i < 1;\n    break;\n  };\n}\n";
    let c = format_source_canonical_with_mode(FileId(15), edge_src, SyntaxMode::DotAssign)?;
    assert!(c.formatted.contains("local (LA, LB) = (1, 2);"));
    assert!(c.formatted.contains("{ a: .ax } = r;"));
    assert!(c.formatted.contains("with carryForward;"));

    let (mut p, i) = parse_dot_ok(
        "f(p) {\n  .x = 1;\n  .dp[k in 0..<2] = k;\n  .ack = p <- 1;\n  ack2 = p <- 2;\n  c = if true then 1 else 2;\n  loop j {\n    initial .t: int = 0;\n    initial .ix[k in 0..<2] = k;\n    initial .na, nb = (0, 1);\n    initial lp::frames[-1].t = 0;\n    while j < 1;\n    break;\n  };\n}",
    )?;
    let d0 = p.top_decls[0];
    p.arena.set_decl_dot_meta(d0, DotBindMeta::single(false));
    p.arena.set_decl_dot_meta(d0, DotBindMeta::single(true));
    assert!(
        p.arena
            .decl_dot_meta(d0)
            .is_some_and(DotBindMeta::any_exposed)
    );
    assert!(p.arena.stmt_exposed_names(StmtId(9999)).is_empty());

    let Some(Decl::Function { body, .. }) = p.arena.decl(d0) else {
        return Err("expected fn".into());
    };
    let Some(Expr::Block { stmts, .. }) = p.arena.expr(*body) else {
        return Err("expected block".into());
    };
    let stmts_copy = stmts.clone();
    p.arena
        .set_stmt_dot_meta(stmts_copy[0], DotBindMeta::single(true));
    assert_eq!(p.arena.stmt_exposed_names(stmts_copy[0]).len(), 1);
    assert_eq!(p.arena.stmt_exposed_names(stmts_copy[1]).len(), 1);
    assert_eq!(p.arena.stmt_exposed_names(stmts_copy[2]).len(), 1);
    assert!(p.arena.stmt_exposed_names(stmts_copy[3]).is_empty());
    if let Some(Stmt::Bind { value: if_e, .. }) = p.arena.stmt(stmts_copy[4]) {
        let if_id = *if_e;
        p.arena.set_if_style(if_id, IfStyle::ThenElse);
        assert_eq!(p.arena.if_style(if_id), IfStyle::ThenElse);
    }
    if let Some(Stmt::Expr(lp_e)) = p.arena.stmt(stmts_copy[5])
        && let Some(Expr::Loop { body: lb, .. }) = p.arena.expr(*lp_e)
        && let Some(Expr::Block { stmts: ls, .. }) = p.arena.expr(*lb)
    {
        let ls_copy = ls.clone();
        assert_eq!(p.arena.stmt_exposed_names(ls_copy[0]).len(), 1);
        assert_eq!(p.arena.stmt_exposed_names(ls_copy[1]).len(), 1);
        assert_eq!(p.arena.stmt_exposed_names(ls_copy[2]).len(), 1);
        assert!(p.arena.stmt_exposed_names(ls_copy[3]).is_empty());
        p.arena
            .set_stmt_dot_meta(ls_copy[5], DotBindMeta::single(true));
        assert!(p.arena.stmt_exposed_names(ls_copy[5]).is_empty());
    }
    let _ = i;
    Ok(())
}

#[test]
fn gen_dot_extended_stmts_and_expr_forms() -> TestRes {
    let (plain, pi) = parse_dot_ok("f() = 42;")?;
    if let Some(Decl::Function { body, .. }) = plain.arena.decl(plain.top_decls[0]) {
        let empty = analyze_loop_syntax_ext(&plain.arena, &pi, *body);
        assert!(empty.exposed_gen_vars.is_empty() && empty.outer_loop_updates.is_empty());
    }
    let src = r#"
f(x, a) {
  lp = loop i {
    initial .sum, rc, wt, st, mk, mv, r1, r2, si, ab, pv, id1, ex1 = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    initial lp::frames[-1].sum = 0;
    while i < 3;
    @checked .z = sum + 1;
    dp[k in 0..<2] = sum + k with dp[0] = 0;
    inner = loop j {
      initial pa, pb = (0, 1);
      initial sub[k in 0..<2] = k;
      initial inner::frames[-1].pa = 0;
      while j < 2;
      _ = (-sum, x.field, x?.field, x::facet, a[0], x.m(sum), sum is int);
      _ = { k: { rc' = rc + 1; 0 } };
      _ = x with { v = { wt' = wt + 1; 0 } };
      _ = { { st' = st + 1; 0 }, 1 };
      _ = { ({ mk' = mk + 1; 0 }) -> ({ mv' = mv + 1; 1 }) };
      _ = ({ r1' = r1 + 1; 0 })..<({ r2' = r2 + 1; 2 });
      _ = "v=${ { si' = si + 1; 0 } }";
      @a @b ab' = ab + 1;
      @a pv'[0] <- 1;
      @a idp[k in 0..<2] = { id1' = id1 + 1; k } with idp[0] = 0;
      @a(1) { ex1' = ex1 + 1; 0 };
      sum' = sum + pa + pb;
      if j == 1 { break; };
      return sum;
    };
    _ = inner;
    break;
  };
  lp
}
"#;
    let (out, interner) = parse_dot_ok(src)?;
    let Some(Decl::Function { body, .. }) = out.arena.decl(out.top_decls[0]) else {
        return Err("expected fn".into());
    };
    let Some(Expr::Block { stmts, .. }) = out.arena.expr(*body) else {
        return Err("expected block".into());
    };
    let Some(Stmt::Bind { value: loop_id, .. }) = out.arena.stmt(stmts[0]) else {
        return Err("expected loop".into());
    };
    let ext = analyze_loop_syntax_ext(&out.arena, &interner, *loop_id);
    assert_eq!(ext.exposed_gen_vars.len(), 1);
    let written: Vec<&str> = ext
        .outer_loop_updates
        .iter()
        .filter_map(|u| u.base_sym.and_then(|s| interner.resolve(s)))
        .collect();
    for expected in [
        "rc", "wt", "st", "mk", "mv", "r1", "r2", "si", "ab", "pv", "id1", "ex1", "sum",
    ] {
        assert!(
            written.contains(&expected),
            "missing outer update `{expected}` in {written:?}"
        );
    }
    Ok(())
}

#[test]
fn top_level_inner_dot_and_destruct_lookahead_regressions() -> TestRes {
    for src in [
        "(.a, b) = pair();",
        "(a, ._) = pair();",
        "{ .a, b } = rec();",
        "{ a: .x } = rec();",
        "a, .b = pair();",
    ] {
        assert_dot_err_and_repairs(src, "E_TOP_LEVEL_DOT_BINDING", &[0])?;
    }
    let _ = parse_dot_ok("f(p, r) { @checked (.a, b) = p; @checked { .c, d } = r; }")?;
    for non_destruct in [
        "f(a: int, b: int) { (a, b): (int, int); }",
        "f(a: int) { { a: a }: { a: int }; }",
    ] {
        let mut interner = Interner::new();
        let out = parse_module_with_mode(
            FileId(17),
            non_destruct,
            &mut interner,
            SyntaxMode::DotAssign,
        );
        assert!(
            out.errors
                .iter()
                .any(|e| format!("{e:?}").contains("found: \":\""))
        );
    }
    for bad in [
        "f() { (x) = 1; }",
        "f() { (.x) = 1; }",
        "f() { .(x) = 1; }",
        "f() { () = 1; }",
    ] {
        let mut interner = Interner::new();
        let out = parse_module_with_mode(FileId(16), bad, &mut interner, SyntaxMode::DotAssign);
        assert!(!out.errors.is_empty(), "expected error for `{bad}`");
    }
    Ok(())
}
