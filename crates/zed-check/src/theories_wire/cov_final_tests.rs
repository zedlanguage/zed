//! Targeted branch-coverage unit tests for `theories_wire` submodules
//! (`chain_parse`, `chain_steps`, `models`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use crate::check_unit;

use super::chain_parse::{
    expr_has_chain_or_reflect, extract_array_items, extract_string_text, extract_sym_or_string_sym,
    unwrap_proof_tail,
};

fn check_src(src: &str) -> (Interner, crate::env::TypedUnit) {
    let mut syms = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut syms, SyntaxMode::Legacy);
    let prel = PreludeConfig::standard(&mut syms);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &syms, &prel);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut syms,
        Some(src),
    );
    (syms, typed)
}

#[test]
fn chain_parse_and_steps_valid_cited_law_reflect_goal_and_error_edges() {
    let src = r#"
@theory
interface Semi(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
    law comm(a: T, b: T) = op(a, b) == op(b, a),
}

@decides(theory: "Semi", strategy: #monoid_flatten)
fn_mon(x: int) -> bool = x == x;

law add_comm(a: int, b: int) = a + b == b + a;

law valid_cited_chain(x: int, y: int) = x + y == y + x proof {
    @pure #chain(
        claims: [x + y, y + x],
        steps: [#use(add_comm, rel: #eq, x, y)]
    )
}

law valid_reflect_goal(x: int) = x == x proof {
    #reflect("fn_mon", theory: "Semi")
}

law empty_block_proof(x: int) = x == x proof {
    {}
}

law chain_edge_cases(x: int, y: int) = x == y proof {
    #chain(
        hyps: ["unlowerable"],
        claims: [x, y],
        steps: [
            #use("add_comm", rule: "add_comm", rel: #bogus, x:)
        ]
    )
}

law rewrite_edge_cases(x: int, y: int) = x == y proof {
    #chain(
        claims: [x, y],
        steps: [
            #rewrite("add_comm", at: [123], bindings: { a: "bad" })
        ]
    )
}

law rewrite_non_array_at(x: int, y: int) = x == y proof {
    #chain(
        claims: [x, y],
        steps: [
            #rewrite("add_comm", at: 123)
        ]
    )
}

main() -> int = 0;
"#;
    let (_syms, typed) = check_src(src);
    let summary = typed
        .theories
        .as_ref()
        .expect("theories summary should be populated");
    assert!(!summary.chains.is_empty());
    assert!(!summary.reflect_goals.is_empty());

    // Direct AST-edge checks on chain_parse helpers (invalid ExprId, empty block, missing SymId).
    let mut syms = Interner::new();
    let _ = syms.intern("chain");
    let mut ast = AstArena::new();
    let sp = Span::synthetic();
    let missing_eid = ExprId(999);
    assert!(!expr_has_chain_or_reflect(&ast, missing_eid, &syms));
    assert!(unwrap_proof_tail(&ast, missing_eid).is_none());
    assert!(extract_array_items(&ast, missing_eid).is_none());
    assert!(extract_string_text(&ast, missing_eid, &syms).is_none());
    assert!(extract_sym_or_string_sym(&ast, missing_eid, &syms).is_none());

    let empty_blk = ast.alloc_expr(
        Expr::Block {
            stmts: Vec::new(),
            tail: None,
        },
        sp,
    );
    assert!(!expr_has_chain_or_reflect(&ast, empty_blk, &syms));
    assert!(unwrap_proof_tail(&ast, empty_blk).is_none());

    let bogus_sym = SymId(999_999);
    let bad_str = ast.alloc_expr(Expr::String(bogus_sym), sp);
    assert!(extract_string_text(&ast, bad_str, &syms).is_none());
    assert!(extract_sym_or_string_sym(&ast, bad_str, &syms).is_none());
}

#[test]
fn models_unregistered_ident_rat_carrier_tuple_bind_and_bad_op_body() {
    let src = r#"
@theory
interface Semi(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
}

@model(UnregIdentTheory)
struct UnregByIdent {
    op: (int, int) -> int = (x, y) -> x + y,
}

struct BaseStub {}

@model(Semi, carrier: rat)
struct RatCarrierModel {
    import BaseStub,
    op: (int, int) -> int = (x, y) -> x + y,
}

@model(Semi, carrier: int)
struct UnlowerableBodyModel {
    op: (int, int) -> int = (x, y) -> "not_theory",
}

@model(Semi, carrier: int)
_ = { op: (x, y) -> x + y };

main() -> int = 0;
"#;
    let (_syms, typed) = check_src(src);
    assert!(typed.theories.is_some());
    assert!(typed.has_errors());
}

#[test]
fn models_tuple_and_refined_carrier_walk() {
    let src = r#"
@theory
interface Semi(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
}

@model(Semi)
struct TupleCarrierModel {
    op: ((int, int), (int, int)) -> (int, int) = (x, y) -> x,
}

@model(Semi)
struct ArrayCarrierModel {
    op: ([int], [int]) -> [int] = (x, y) -> x,
}

@model(Semi)
struct UnknownCarrierModel {
    op: (string, string) -> string = (x, y) -> x,
}

main() -> int = 0;
"#;
    let (_syms, typed) = check_src(src);
    assert!(typed.theories.is_some());
}
