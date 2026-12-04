//! Regression tests for `StopSite::unconditional` classification in
//! `analyze_loop_syntax` across top-level vs branch-nested stops.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, StopKind, analyze_loop_syntax};
use zed_syntax::parser::parse_module;

#[test]
fn stop_site_unconditional_distinguishes_top_level_from_nested_branches() {
    let src = r#"
probe(c: bool, x: int) = loop t {
  initial s = 0;
  while t < 100;
  if c {
    while t < 5;
    until s' > 10;
    break;
  } else {
    while t < 8;
  };
  _m = match x {
    0 -> {
      while t < 2;
      0
    },
    _ -> 1,
  };
  _e = (x else #err -> {
    until s' > 99;
    0
  });
  _blk = {
    while t < 3;
    1
  };
  _inner_for = for i in 0..<4 {
    while i < 2;
    if i == 1 { break; };
    until i == 3;
    i
  };
  s' = s + 1;
  until s' >= 50;
  break;
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);

    let Some(Decl::Function { body, .. }) = parsed.arena.decl(parsed.top_decls[0]) else {
        assert!(matches!(
            parsed.arena.decl(parsed.top_decls[0]),
            Some(Decl::Function { .. })
        ));
        return;
    };
    let summary = analyze_loop_syntax(&parsed.arena, &interner, *body);
    assert!(matches!(parsed.arena.expr(*body), Some(Expr::Loop { .. })));

    // Exactly 3 top-level stops (`while t < 100`, `until s' >= 50`, final `break;`)
    // are unconditional; all 7 branch/block-nested stops have `unconditional == false`,
    // and the 3 inner `for` stops belong strictly to `_inner_for`.
    assert_eq!(summary.stops.len(), 10);

    let uncond: Vec<StopKind> = summary
        .stops
        .iter()
        .filter(|s| s.unconditional)
        .map(|s| s.kind)
        .collect();
    assert_eq!(
        uncond,
        vec![StopKind::While, StopKind::Until, StopKind::Break]
    );

    let cond_count = summary.stops.iter().filter(|s| !s.unconditional).count();
    assert_eq!(cond_count, 7);
}
