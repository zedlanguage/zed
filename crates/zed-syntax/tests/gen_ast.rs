//! Comprehensive syntax, AST, formatter round-trip, diagnostic repair,
//! deep-nesting stack-safety, and `analyze_loop_syntax` tests for Zed
//! generation `loop`, `initial`/`with carryForward`, `while`/`until`/`break`,
//! `for`-with-stops, `IndexedDef`, `*.` mutating calls, keyed pushes, and
//! `with facet(...)` expressions (`R4-01a/gen-ast`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::Path;

use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_syntax::SyntaxMode;
use zed_syntax::ast::{
    Decl, Expr, GenVarUpdateKind, IndexKey, InitTarget, LoopKind, Stmt, StopKind,
    analyze_loop_syntax, extract_mut_root_var, is_primed_name, primed_base_name,
};
use zed_syntax::diag::syntax_errors_to_diags;
use zed_syntax::error::SyntaxError;
use zed_syntax::format::{format_expr, format_module, format_module_with_mode, format_stmt};
use zed_syntax::parser::{parse_expr, parse_module, parse_module_with_mode};

fn assert_module_roundtrip_with_mode(src: &str, mode: SyntaxMode) -> String {
    let mut interner = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        p1.errors.is_empty(),
        "initial parse ({mode:?}) errors for:\n{src}\nerrors: {:?}",
        p1.errors
    );
    let fmt1 = format_module_with_mode(&p1.arena, &interner, &p1.top_decls, mode);
    let p2 = parse_module_with_mode(FileId(1), &fmt1, &mut interner, mode);
    assert!(
        p2.errors.is_empty(),
        "re-parse ({mode:?}) errors for formatted:\n{fmt1}\nerrors: {:?}",
        p2.errors
    );
    let fmt2 = format_module_with_mode(&p2.arena, &interner, &p2.top_decls, mode);
    assert_eq!(fmt1, fmt2, "formatter not idempotent on:\n{src}");
    assert_eq!(
        p1.top_decls.len(),
        p2.top_decls.len(),
        "top_decls count mismatch after round-trip"
    );
    fmt1
}

fn assert_expr_roundtrip(src: &str) -> String {
    let mut interner = Interner::new();
    let (a1, e1, errs1) = parse_expr(FileId(0), src, &mut interner);
    assert!(errs1.is_empty(), "expr parse errors for `{src}`: {errs1:?}");
    let fmt1 = format_expr(&a1, &interner, e1);
    let (a2, e2, errs2) = parse_expr(FileId(1), &fmt1, &mut interner);
    assert!(
        errs2.is_empty(),
        "expr re-parse errors for `{fmt1}`: {errs2:?}"
    );
    let fmt2 = format_expr(&a2, &interner, e2);
    assert_eq!(fmt1, fmt2, "expr formatter not idempotent on `{src}`");
    fmt1
}

fn verify_repair_clears_error_with_mode(
    src: &str,
    expected_code: &str,
    mode: SyntaxMode,
) -> String {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        !parsed.errors.is_empty(),
        "expected syntax error `{expected_code}` for:\n{src}"
    );
    let diags = syntax_errors_to_diags(&parsed.errors);
    let found = diags.iter().find(|d| d.code == expected_code);
    assert!(
        found.is_some(),
        "expected diagnostic `{expected_code}`, got: {diags:#?}"
    );
    let Some(diag) = found else {
        return String::new();
    };
    assert!(
        !diag.repairs.is_empty(),
        "expected verified repair on `{expected_code}`"
    );
    let applied = diag.repairs[0].apply(src);
    assert!(applied.is_ok(), "apply repair failed: {applied:?}");
    let Ok(repaired) = applied else {
        return String::new();
    };
    let mut interner2 = Interner::new();
    let reparsed = parse_module_with_mode(FileId(1), &repaired, &mut interner2, mode);
    assert!(
        reparsed.errors.is_empty(),
        "repaired source still has errors:\n{repaired}\nerrors: {:?}",
        reparsed.errors
    );
    repaired
}

fn verify_repair_clears_error(src: &str, expected_code: &str) -> String {
    verify_repair_clears_error_with_mode(src, expected_code, SyntaxMode::DotAssign)
}

#[test]
fn parses_all_loop_initial_guard_indexed_mutcall_and_with_facet_forms() {
    let src = r#"
cdf[i in 0..<n] = cdf[i - 1] + p[i] with cdf[-1] = 0;
local lut[k in 0..<8] = k * k with lut[-1] = 0, lut[-2] = 1;
top_push::log[0] <- 42;

sim_all(p0: int, v0: int, n: int) {
  walk = loop t {
    initial pos = p0;
    initial vel: int = v0 with carryForward;
    initial a, b = (1, 2) with carryForward;
    initial walk::frames[-2].pos = -1;
    initial walk::frames[i in -4..<-1].vel = i;
    initial grid[0] = 0;
    initial mat[0][j in 0..<n] = j;
    while t < n;
    local tmp = pos + vel;
    local secret' = tmp * 2;
    delta = tmp - 1;
    pos' = pos + vel;
    vel' = vel + 1;
    acc' <- delta;
    hist'[t + 1] <- pos;
    moves[t][0] <- delta;
    p.field*.step(dt: 1);
    grid[t]*.relax();
    grid[t]*.relax().err;
    if delta < 0 { break; };
    local inner[i in 0..<n] = i with inner[-1] = 0;
    prefix[i in 0..<n] = prefix[i - 1] + i with prefix[-1] = 0;
    point[0] = 7;
    until pos' > 100;
  };
  bare = loop {
    initial x = 0;
    x' = x + 1;
    until x' >= 10;
  }.x;
  empty_l = loop {};
  empty_t = loop step {};
  recent = walk::frames with bound(4);
  item = (walk::frames with bound(4))[0].pos;
  chained = walk::frames with bound(4) with reducer((+));
  stopped = for k in 0..<n where k > 0 {
    while k < 50;
    if k == 25 { break; };
    until k == 49;
    k * 2
  };
  (bare, empty_l, empty_t, recent, item, chained, stopped)
}
"#;
    let formatted = assert_module_roundtrip_with_mode(src, SyntaxMode::Legacy);
    assert!(formatted.contains("loop t {"));
    assert!(formatted.contains("initial vel: int = v0 with carryForward;"));
    assert!(formatted.contains("initial walk::frames[-2].pos = -1;"));
    assert!(formatted.contains("initial walk::frames[i in -4..<-1].vel = i;"));
    assert!(formatted.contains("initial mat[0][j in 0..<n] = j;"));
    assert!(formatted.contains("local secret' = tmp * 2;"));
    assert!(formatted.contains("hist'[t + 1] <- pos;"));
    assert!(formatted.contains("p.field*.step(dt: 1);"));
    assert!(formatted.contains("grid[t]*.relax();"));
    assert!(formatted.contains("walk::frames with bound(4)"));
    assert!(formatted.contains("with cdf[-1] = 0;"));
    assert!(formatted.contains("with lut[-1] = 0, lut[-2] = 1;"));
    assert!(formatted.contains("top_push::log[0] <- 42;"));

    // Verify AST variants and `InitTarget` / `IndexKey` helpers explicitly.
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    assert!(parsed.errors.is_empty());
    assert!(matches!(
        parsed.arena.decl(parsed.top_decls[0]),
        Some(Decl::IndexedDef { local: false, .. })
    ));
    assert!(matches!(
        parsed.arena.decl(parsed.top_decls[1]),
        Some(Decl::IndexedDef { local: true, .. })
    ));
    let push_decl = parsed.arena.decl(parsed.top_decls[2]);
    assert!(matches!(push_decl, Some(Decl::Push { .. })));
    if let Some(Decl::Push { target, .. }) = push_decl {
        assert_eq!(target.keys.len(), 1);
        assert!(target.port.is_some());
    }

    // Format individual statements via `format_stmt`.
    let fn_body = match parsed.arena.decl(parsed.top_decls[3]) {
        Some(Decl::Function { body, .. }) => Some(*body),
        _ => None,
    };
    let loop_stmts = fn_body
        .and_then(|b| match parsed.arena.expr(b) {
            Some(Expr::Block { stmts, .. }) => parsed.arena.stmt(stmts[0]),
            _ => None,
        })
        .and_then(|s| match s {
            Stmt::Bind { value, .. } => parsed.arena.expr(*value),
            _ => None,
        })
        .and_then(|e| match e {
            Expr::Loop { body, .. } => parsed.arena.expr(*body),
            _ => None,
        })
        .and_then(|b| match b {
            Expr::Block { stmts, .. } => Some(stmts.as_slice()),
            _ => None,
        })
        .expect("expected sim_all loop body statements");
    for &sid in loop_stmts {
        let s = format_stmt(&parsed.arena, &interner, sid);
        assert!(!s.is_empty());
    }
    assert!(matches!(
        parsed.arena.stmt(loop_stmts[0]),
        Some(Stmt::Initial {
            target: target @ InitTarget::Names(_),
            carry_forward: false,
            ..
        }) if target.is_unkeyed() && !target.is_keyed()
    ));
    let stmt3 = parsed.arena.stmt(loop_stmts[3]);
    assert!(matches!(
        stmt3,
        Some(Stmt::Initial {
            target: InitTarget::FrameBoundary { keys, .. },
            ..
        }) if matches!(keys.as_slice(), [IndexKey::Expr { .. }])
            && keys[0].span().end.as_usize() > keys[0].span().start.as_usize()
    ));
    let stmt4 = parsed.arena.stmt(loop_stmts[4]);
    assert!(matches!(
        stmt4,
        Some(Stmt::Initial {
            target: InitTarget::FrameBoundary { keys, .. },
            ..
        }) if matches!(keys.as_slice(), [IndexKey::Bound { .. }])
            && keys[0].span().end.as_usize() > keys[0].span().start.as_usize()
    ));
    assert!(matches!(
        parsed.arena.stmt(loop_stmts[5]),
        Some(Stmt::Initial {
            target: target @ InitTarget::Indexed { .. },
            ..
        }) if target.is_keyed() && !target.is_unkeyed()
    ));
}

#[test]
fn expression_precedence_and_with_interactions_roundtrip() {
    for expr in [
        "sim::frames with bound(4)",
        "xs with reducer((+))",
        "(sim::frames with bound(4))[0]",
        "(sim::frames with bound(4)).map(f -> f.x)",
        "sim::frames with bound(4) with reducer((+))",
        "base with { x = 1 } with bound(2)",
        "({ x: 1 })*.bump(1)",
        "({ a = 1; a }) with bound(2)",
        "if (a with bound(2)) { 1 } else { 2 }",
        "if (loop { initial x = 1; x' = x; until true; }.x == 1) { 1 } else { 0 }",
        "for x in (xs with bound(4)) { while x > 0; x }",
        "loop { initial x = sim::frames with bound(4) with carryForward; x' = x; until true; }",
        "loop { a[i in 0..<n] = sim::frames with bound(4) with a[-1] = 0; break; }",
        "for i in loop { initial xs = [1]; xs' = xs; until true; }.xs { i }",
    ] {
        let _ = assert_expr_roundtrip(expr);
    }

    // Verify `Suffix*` directly after `with bound(4)` parses as `Index(WithFacet(..), 0)`.
    let mut interner = Interner::new();
    let (arena, root, errs) = parse_expr(FileId(0), "sim::frames with bound(4)[0]", &mut interner);
    assert!(errs.is_empty(), "errors: {errs:?}");
    assert!(matches!(arena.expr(root), Some(Expr::Index { .. })));
    let formatted = format_expr(&arena, &interner, root);
    assert_eq!(formatted, "(sim::frames with bound(4))[0]");
}

#[test]
fn real_corpus_loop_and_indexed_programs_parse_and_roundtrip_cleanly() {
    let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus");
    let programs = [
        "08-utf8-percent.zed",
        "14-clustering.zed",
        "15-spreadsheet.zed",
        "19-bank-ledger.zed",
        "26-heat-stencil.zed",
        "27-parent-chain.zed",
        "28-precedence-climbing.zed",
        "31-typechecker/main.zed",
    ];
    for rel in programs {
        let path = corpus_dir.join(rel);
        let src = fs::read_to_string(&path).expect("read corpus file");
        let _ = assert_module_roundtrip_with_mode(&src, SyntaxMode::DotAssign);
    }
}

#[test]
fn malformed_generation_forms_emit_structured_diags_and_verified_repairs() {
    // 1. `initial _ = 0;` and `initial a, _ = (1, 2);` -> E_SYN_WILDCARD_INITIAL
    for src in [
        "f() { loop { initial _ = 0; break; } }",
        "f() { loop { initial a, _ = (1, 2); a' = a; break; } }",
    ] {
        let mut interner = Interner::new();
        let out = parse_module(FileId(0), src, &mut interner);
        let diags = syntax_errors_to_diags(&out.errors);
        assert_eq!(diags.len(), 1, "expected 1 non-cascading diag: {diags:#?}");
        assert_eq!(diags[0].code, "E_SYN_WILDCARD_INITIAL");
    }

    // 2. `local initial ...` inside loop (Legacy) and at top level -> E_SYN_LOCAL_INITIAL + verified repair
    let fixed_local = verify_repair_clears_error_with_mode(
        "f() { loop { local initial x = 0; x' = x + 1; until x' > 3; } }",
        "E_SYN_LOCAL_INITIAL",
        SyntaxMode::Legacy,
    );
    assert_eq!(
        fixed_local,
        "f() { loop { initial x = 0; x' = x + 1; until x' > 3; } }"
    );
    let mut top_interner = Interner::new();
    let top_out = parse_module(
        FileId(0),
        "local initial x = 0;\nok = 1;\n",
        &mut top_interner,
    );
    let top_diags = syntax_errors_to_diags(&top_out.errors);
    assert!(
        top_diags.iter().any(|d| d.code == "E_SYN_LOCAL_INITIAL"),
        "expected E_SYN_LOCAL_INITIAL at top level: {top_diags:#?}"
    );
    assert_eq!(
        top_out.top_decls.len(),
        2,
        "recovery should preserve `ok = 1;`"
    );

    // 3. `with carryForward` on keyed/frame `initial` -> E_SYN_CARRY_FORWARD_KEYED + verified repair
    let fixed_idx = verify_repair_clears_error(
        "f() { loop { initial a[0] = 1 with carryForward; a' = a; break; } }",
        "E_SYN_CARRY_FORWARD_KEYED",
    );
    assert_eq!(
        fixed_idx,
        "f() { loop { initial a[0] = 1; a' = a; break; } }"
    );
    let fixed_frame = verify_repair_clears_error(
        "f() { walk = loop { initial walk::frames[-2].p = -1 with carryForward; p' = p; break; }; walk }",
        "E_SYN_CARRY_FORWARD_KEYED",
    );
    assert_eq!(
        fixed_frame,
        "f() { walk = loop { initial walk::frames[-2].p = -1; p' = p; break; }; walk }"
    );

    // 4. `break 5;` and `break x + 1;` -> E_SYN_BREAK_VALUE + verified repair
    let fixed_brk = verify_repair_clears_error("f() { loop { break 5; } }", "E_SYN_BREAK_VALUE");
    assert_eq!(fixed_brk, "f() { loop { break; } }");
    let fixed_brk_expr =
        verify_repair_clears_error("f() { loop { break x + 1; } }", "E_SYN_BREAK_VALUE");
    assert_eq!(fixed_brk_expr, "f() { loop { break; } }");

    // 5. Missing `;` on `break` before `}` -> standard semicolon insertion repair
    let fixed_brk_semi =
        verify_repair_clears_error("f() { loop { break } }", "E_SYN_UNEXPECTED_TOKEN");
    assert!(fixed_brk_semi.contains("break") && fixed_brk_semi.contains(';'));
}

#[test]
fn non_cascading_error_recovery_covers_malformed_gen_forms() {
    let cases = [
        // Malformed loop headers
        "f() { loop 123 { break; } }",
        "f() { loop t 123 { break; } }",
        "f() { loop t; }",
        // Malformed `*.` mutating call
        "f() { x*.m; }",
        "f() { x*.123; }",
        // Malformed `initial` forms & missing-semicolon sync stopping at `while`/`until`/`break`
        "f() { loop { initial = 1; break; } }",
        "f() { loop { initial x 1; break; } }",
        "f() { loop { initial x, 123 = 1; break; } }",
        "f() { loop { initial walk::frames = 1; break; } }",
        "f() { loop { initial walk::123[-2].123 = 1; break; } }",
        "f() { loop { initial x = 1 with bogus; break; } }",
        "f() { loop { initial x = 1\nwhile x < 5\nuntil x' > 5\nbreak 9\n} }",
        // Malformed `IndexedDef` and `with` boundary items
        "a[0] = 1\nb = 2;\n",
        "f() { a[i in 0..<n] = i with 123; }",
        "f() { a[i in 0..<n] = i with b = 0; }",
        "f() { a[i in 0..<n] = i with b[-1] 0; }",
        "f() { a[i in 0..<n] = i }",
        "a[i in 0..<n] = i",
        "f() { a[0 = 1; }",
    ];
    for src in cases {
        let mut interner = Interner::new();
        let out = parse_module(FileId(0), src, &mut interner);
        assert!(
            !out.errors.is_empty(),
            "expected error for malformed input:\n{src}"
        );
        // Ensure diagnostic conversion succeeds cleanly without panicking.
        let diags = syntax_errors_to_diags(&out.errors);
        assert!(!diags.is_empty());
    }
}

#[test]
fn primed_helpers_and_mut_root_extractor_cover_all_edge_cases() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let x_prime = interner.intern("x'");
    let ghost_prime = interner.intern("ghost'");
    let bare_prime = interner.intern("'");

    assert_eq!(primed_base_name(&interner, x_prime), Some("x"));
    assert_eq!(is_primed_name(&interner, x_prime), Some(x));
    assert_eq!(primed_base_name(&interner, ghost_prime), Some("ghost"));
    assert_eq!(is_primed_name(&interner, ghost_prime), None);
    assert_eq!(primed_base_name(&interner, x), None);
    assert_eq!(is_primed_name(&interner, x), None);
    assert_eq!(primed_base_name(&interner, bare_prime), None);
    assert_eq!(primed_base_name(&interner, SymId(9999)), None);

    let (arena, e1, errs1) = parse_expr(FileId(0), "a.b[i]?.c", &mut interner);
    assert!(errs1.is_empty());
    let sym_a = interner.get("a").expect("sym a");
    assert_eq!(extract_mut_root_var(&arena, e1), Some(sym_a));

    let (arena2, e2, errs2) = parse_expr(FileId(1), "(1 + 2)", &mut interner);
    assert!(errs2.is_empty());
    assert_eq!(extract_mut_root_var(&arena2, e2), None);
}

#[test]
fn analyze_loop_syntax_classifies_gen_vars_locals_stops_lookbacks_and_isolation() {
    let src = r#"
walk = loop t {
  initial pos = 0;
  initial vel = 1 with carryForward;
  initial acc = 0;
  initial walk::frames[-2].pos = -1;
  initial grid[0] = 0;
  while t < 10;
  step_tmp = pos + vel;
  local hidden_tmp = step_tmp * 2;
  _ = step_tmp;
  pos' = pos + vel;
  local vel' = vel + 1;
  acc' <- step_tmp;
  hist'[t] <- pos;
  ghost' = 1;
  arr'[i in 0..<2] = i with arr'[-1] = 0;
  local local_idx[i in 0..<2] = i with local_idx[-1] = 0;
  p.field*.bump(walk::frames[t - 2].pos);
  for i in 0..<4 where i >= 0 {
    while i < 3;
    if i == 2 { break; };
    grid[i]*.relax();
    until i == 3;
  };
  prev_bounded = (walk::frames with bound(4))[t - 1].pos;
  hist_win = walk::frames with bound(4);
  bare_frames = walk::frames;
  nested_res = if pos > 0 {
    nested_local = 1;
    pos' = pos + 2;
    break;
    nested_local
  } else {
    match vel {
      v where v > 0 -> {
        fn_inner(z) = {
          break;
          z
        };
        lam = z -> {
          while z > 0;
          z
        };
        inner_loop = loop k {
          initial z = 0;
          z' = z + 1;
          while k < 3;
          break;
          until z' > 5;
        };
        (inner_loop, lam(v), [v, -v], { a: v }, { v }, { v -> v }, (v ~f~ (v else #e -> 0)), (v is int), (0..<v), v.foo(1), base with { x = v })
      },
      _ -> 0,
    }
  };
  @annot local tagged_local = 1;
  @annot tagged_push' <- 1;
  @annot step_tmp;
  return step_tmp;
  until pos' > 100;
  prev_bounded
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    assert!(parsed.errors.is_empty(), "errors: {:?}", parsed.errors);

    let loop_expr = match parsed.arena.decl(parsed.top_decls[0]) {
        Some(Decl::Bind { value, .. }) => Some(*value),
        _ => None,
    }
    .expect("expected Decl::Bind");
    let summary = analyze_loop_syntax(&parsed.arena, &interner, loop_expr);

    // Non-block malformed loop body and `Stmt::Error` inside loop are handled cleanly.
    let (bad_arena, bad_loop, bad_errs) = parse_expr(FileId(2), "loop t;", &mut interner);
    assert!(!bad_errs.is_empty());
    assert!(
        analyze_loop_syntax(&bad_arena, &interner, bad_loop)
            .gen_vars
            .is_empty()
    );
    let (err_arena, err_loop, err_errs) =
        parse_expr(FileId(3), "loop { +; break; }", &mut interner);
    assert!(!err_errs.is_empty());
    assert_eq!(
        analyze_loop_syntax(&err_arena, &interner, err_loop)
            .break_stops()
            .count(),
        1
    );

    // Non-loop expression returns empty summary with `kind: None`.
    let (lit_arena, lit_id, _) = parse_expr(FileId(1), "42", &mut interner);
    assert_eq!(
        analyze_loop_syntax(&lit_arena, &interner, lit_id).kind,
        None
    );

    let sym = |s: &str| interner.get(s).expect("interned symbol");
    assert_eq!(
        summary.kind,
        Some(LoopKind::Loop {
            step_var: Some(sym("t"))
        })
    );

    // Initials: only outer loop's 5 initials (NOT inner_loop's `initial z = 0`).
    assert_eq!(summary.initials.len(), 5);
    assert!(!summary.initials[0].carry_forward);
    assert!(summary.initials[1].carry_forward);

    // Stops: outer `while`, outer `break;` inside `if`, outer `until` (NOT inner `for`/`loop`/`fn`/`lambda`).
    assert!(summary.has_stops());
    assert_eq!(summary.while_stops().count(), 1);
    assert_eq!(summary.break_stops().count(), 1);
    assert_eq!(summary.until_stops().count(), 1);
    assert_eq!(summary.stops.len(), 3);
    assert_eq!(summary.stops[0].kind, StopKind::While);
    assert_eq!(summary.stops[1].kind, StopKind::Break);
    assert_eq!(summary.stops[2].kind, StopKind::Until);

    // Generation variables: pos, vel, p, grid (plus primed updates without interned base in gen_updates).
    assert!(summary.has_gen_var(sym("pos")));
    assert!(summary.has_gen_var(sym("vel")));
    assert!(summary.has_gen_var(sym("p")));
    assert!(summary.has_gen_var(sym("grid")));
    assert!(!summary.has_gen_var(sym("z"))); // inner loop isolated!

    // Check update kinds & uninterned-base primed update `ghost'`, plus top_level
    // vs nested distinction on `MutMethodCall` (`p.field*.bump` vs `grid[i]*.relax`).
    assert!(summary.gen_updates.iter().any(|u| {
        u.kind == GenVarUpdateKind::PrimedBind
            && primed_base_name(&interner, u.sym) == Some("ghost")
            && u.base_sym.is_none()
    }));
    assert!(
        summary
            .gen_updates
            .iter()
            .any(|u| u.kind == GenVarUpdateKind::PrimedPush)
    );
    assert!(
        summary
            .gen_updates
            .iter()
            .any(|u| u.kind == GenVarUpdateKind::PrimedKeyedPush)
    );
    assert!(summary.gen_updates.iter().any(|u| {
        u.kind == GenVarUpdateKind::MutMethodCall
            && u.sym == sym("p")
            && u.top_level
            && u.stmt.is_some()
            && u.expr.is_some()
    }));
    assert!(summary.gen_updates.iter().any(|u| {
        u.kind == GenVarUpdateKind::MutMethodCall
            && u.sym == sym("grid")
            && !u.top_level
            && u.stmt.is_none()
            && u.expr.is_some()
    }));

    // Local-hidden: `hidden_tmp`, `vel` (from `local vel'`), `local_idx`, `tagged_local`.
    assert!(summary.is_local_hidden(sym("hidden_tmp")));
    assert!(summary.is_local_hidden(sym("vel")));
    assert!(summary.is_local_hidden(sym("local_idx")));
    assert!(summary.is_local_hidden(sym("tagged_local")));
    assert!(!summary.is_local_hidden(sym("step_tmp")));

    // Nested block binding `nested_local` must NOT appear in top-level `step_locals`.
    assert!(
        summary
            .step_locals
            .iter()
            .any(|s| s.name == sym("step_tmp"))
    );
    assert!(
        !summary
            .step_locals
            .iter()
            .any(|s| s.name == sym("nested_local"))
    );

    // Frame lookbacks: 4 distinct sites (`frames[t - 2]`, `(frames with bound(4))[t - 1]`,
    // `frames with bound(4)`, and bare `frames`) with zero double-counting.
    assert_eq!(summary.frame_lookbacks.len(), 4);
    assert!(summary.frame_lookbacks[0].index.is_some());
    assert!(summary.frame_lookbacks[0].bound_facet.is_none());
    assert!(summary.frame_lookbacks[1].index.is_some());
    assert!(summary.frame_lookbacks[1].bound_facet.is_some());
    assert!(summary.frame_lookbacks[2].index.is_none());
    assert!(summary.frame_lookbacks[2].bound_facet.is_some());
    assert!(summary.frame_lookbacks[3].index.is_none());
    assert!(summary.frame_lookbacks[3].bound_facet.is_none());
    assert!(
        summary
            .frame_lookbacks
            .iter()
            .all(|lb| lb.loop_name == Some(sym("walk")))
    );
}

#[test]
fn analyze_loop_syntax_supports_for_with_stops() {
    let mut interner = Interner::new();
    let (arena, root, errs) = parse_expr(
        FileId(0),
        "for k in xs where k > 0 { while k < 10; if k == 5 { break; }; until k == 9; sim::frames[k] }",
        &mut interner,
    );
    assert!(errs.is_empty(), "errors: {errs:?}");
    let summary = analyze_loop_syntax(&arena, &interner, root);
    assert_eq!(summary.kind, Some(LoopKind::For));
    assert_eq!(summary.while_stops().count(), 1);
    assert_eq!(summary.break_stops().count(), 1);
    assert_eq!(summary.until_stops().count(), 1);
    assert_eq!(summary.frame_lookbacks.len(), 1);
}

#[test]
fn deep_generation_loops_and_chains_are_stack_safe() {
    // 1. Wide loop with 2,000 statements: parse, format, round-trip, and analyze iteratively.
    let mut wide = String::from("big() {\n  loop t {\n    initial s = 0;\n");
    for i in 0..2_000 {
        wide.push_str(&format!("    v{i} = s + {i};\n"));
    }
    wide.push_str("    s' = s + 1;\n    until s' >= 10;\n  }\n}\n");
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &wide, &mut interner);
    assert!(parsed.errors.is_empty(), "errors: {:?}", parsed.errors);
    let formatted = format_module(&parsed.arena, &interner, &parsed.top_decls);
    let reparsed = parse_module(FileId(1), &formatted, &mut interner);
    assert!(reparsed.errors.is_empty());
    let loop_id = match parsed.arena.decl(parsed.top_decls[0]) {
        Some(Decl::Function { body, .. }) => match parsed.arena.expr(*body) {
            Some(Expr::Block { tail: Some(id), .. }) => Some(*id),
            _ => None,
        },
        _ => None,
    }
    .expect("expected loop tail in big()");
    let summary = analyze_loop_syntax(&parsed.arena, &interner, loop_id);
    assert_eq!(summary.step_locals.len(), 2_000);
    assert_eq!(summary.gen_vars.len(), 1);

    // 2. Deeply nested `loop { ... }` hits `NestingTooDeep` without stack overflow.
    let deep = format!("{}break;{}", "loop { ".repeat(420), " }".repeat(420));
    let mut interner2 = Interner::new();
    let (_, _, errs) = parse_expr(FileId(2), &deep, &mut interner2);
    assert!(
        errs.iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
        "expected NestingTooDeep, got: {errs:?}"
    );

    // 3. Odd-depth module-body `loop`, `for`, and `match` nesting hit each construct's
    // own `enter_depth` guard cleanly, and 420-deep braced `if` / statement blocks fail
    // closed without stack overflow while 256-deep braced `if` (`s4_18`) parses cleanly.
    let mut narrow_256 = String::from("f(x: int) -> int = ");
    for i in 0..256 {
        narrow_256.push_str(&format!("if x > {i} {{ "));
    }
    narrow_256.push('x');
    for _ in 0..256 {
        narrow_256.push_str(" } else { 0 }");
    }
    narrow_256.push_str(";\n");
    let mut it_ok = Interner::new();
    let ok_out = parse_module(FileId(3), &narrow_256, &mut it_ok);
    assert!(
        ok_out.errors.is_empty(),
        "256-deep braced if narrowing must parse cleanly: {:?}",
        ok_out.errors
    );

    let mut deep_if = String::from("f(x: int) -> int = ");
    for i in 0..420 {
        deep_if.push_str(&format!("if x > {i} {{ "));
    }
    deep_if.push('x');
    for _ in 0..420 {
        deep_if.push_str(" } else { 0 }");
    }
    deep_if.push_str(";\n");

    let cases = [
        format!(
            "f() -> int = {}break;{};\n",
            "loop { ".repeat(420),
            " }".repeat(420)
        ),
        format!(
            "f(xs: [int]) -> int = {}1{};\n",
            "for x in xs { ".repeat(420),
            " }".repeat(420)
        ),
        format!(
            "f(x: int) -> int = {}1{};\n",
            "match x { _ -> ".repeat(420),
            " }".repeat(420)
        ),
        format!(
            "f() -> int = {}1{};\n",
            "{ a = 1; ".repeat(420),
            " }".repeat(420)
        ),
        deep_if,
    ];
    for (idx, src) in cases.iter().enumerate() {
        let mut it = Interner::new();
        let out = parse_module(FileId(10 + idx as u32), src, &mut it);
        assert!(
            out.errors
                .iter()
                .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
            "case {idx}: expected NestingTooDeep, got: {:?}",
            out.errors
        );
    }
}
