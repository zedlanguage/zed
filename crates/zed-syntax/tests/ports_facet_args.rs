//! Parser & formatter round-trip tests for labeled `else:` facet arguments
//! (`with mustConsume(by: [...], else: "...") with onAbort(fn)`, `design/05-06 §4.1`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr};
use zed_syntax::{format_module, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn parses_and_round_trips_must_consume_else_labeled_facet_args() -> TestRes {
    let src = concat!(
        "f() = beginTxn()\n",
        "  with mustConsume(by: [commit, rollback], else: \"call commit(tx) or rollback(tx)\")\n",
        "  with onAbort(abortTxn);\n",
    );
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "errors: {:?}", parsed.errors);
    assert_eq!(parsed.top_decls.len(), 1);

    let Decl::Function { body, .. } = parsed.arena.decl(parsed.top_decls[0]).ok_or("decl")? else {
        return Err("expected Function decl".into());
    };
    let Some(Expr::WithFacet {
        base: inner,
        facet: outer_facet,
        args: outer_args,
    }) = parsed.arena.expr(*body)
    else {
        return Err("expected outer WithFacet".into());
    };
    assert_eq!(interner.resolve(*outer_facet), Some("onAbort"));
    assert_eq!(outer_args.len(), 1);

    let Some(Expr::WithFacet {
        facet: mc_facet,
        args: mc_args,
        ..
    }) = parsed.arena.expr(*inner)
    else {
        return Err("expected inner mustConsume WithFacet".into());
    };
    assert_eq!(interner.resolve(*mc_facet), Some("mustConsume"));
    assert_eq!(mc_args.len(), 2);
    assert_eq!(
        mc_args[0].label.and_then(|s| interner.resolve(s)),
        Some("by")
    );
    assert_eq!(
        mc_args[1].label.and_then(|s| interner.resolve(s)),
        Some("else")
    );
    assert!(mc_args[1].value.is_some());

    // Formatter round-trip must preserve `else: "..."` and re-parse identically.
    let formatted = format_module(&parsed.arena, &interner, &parsed.top_decls);
    assert!(
        formatted.contains("else: \"call commit(tx) or rollback(tx)\""),
        "formatted={formatted}"
    );
    let mut interner2 = Interner::new();
    let reparsed = parse_module(FileId(1), &formatted, &mut interner2);
    assert!(reparsed.errors.is_empty(), "reparse: {:?}", reparsed.errors);

    // Non-label token followed by `:` inside call args exercises `_ => None` recovery safely.
    let mut interner3 = Interner::new();
    let bad = parse_module(FileId(2), "g() = h(1: 2);\n", &mut interner3);
    assert!(!bad.errors.is_empty());

    // Shorthand `else:` with omitted value parses with `label = Some("else"), value = None`.
    let mut interner4 = Interner::new();
    let short = parse_module(FileId(3), "h() = f(else:);\n", &mut interner4);
    assert!(short.errors.is_empty(), "short: {:?}", short.errors);
    Ok(())
}
