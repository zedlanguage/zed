//! Unit tests for `theories_wire` and submodules (`chain_steps`, `chain_parse`,
//! `lower`, `poly`, `models`) covering all proof-block forms, AST lowering,
//! polynomial/bool model discharge, and fail-closed error edges.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use crate::check_unit;
use crate::theories::{TheoryBinOp, TheoryExpr, TheoryLaw, TheoryLawKind, TheoryUnOp, TheoryVal};

use super::chain_parse::{
    expr_has_chain_or_reflect, extract_array_items, extract_string_text, extract_sym_or_string_sym,
};
use super::lower::{
    ModelOpBody, ast_expr_to_theory_expr, classify_theory_law_kind, inline_model_ops,
    peel_implication_premises,
};
use super::poly::{ModelLawDischarge, verify_model_law_concrete};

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
fn theories_wire_chains_steps_rewrites_relations_and_errors() {
    // Valid + invalid #chain / #reflect / proof blocks exercising every branch in chain_steps & chain_parse
    let src = r#"
@theory
interface Semi(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
    law idemp(a: T) = op(a, a) == a,
}

@theory
struct NotAnInterface { x: int }

@decides(theory: "Semi", strategy: #monoid_flatten)
fn_mon(x: int) -> bool = x == x;

@decides(theory: "Semi", strategy: #comm_monoid_sort)
fn_cmon(x: int) -> bool = x == x;

@decides(strategy: #poly_eq)
struct NotAFn { x: int }

law l_comm(a: int, b: int) = a + b == b + a;

law c_all_steps(a: int, b: int) = a + b == b + a proof {
    #chain(
        theory: "Semi",
        hyps: [a == a],
        claims: [a + b, a + b, b + a],
        steps: [
            #refl,
            #rewrite("l_comm", dir: #rtl, rhs: true, at: [#lhs, #rhs, #arg0, #arg1, #arg2, #unary, #other], bindings: { a: a, b: b }, rel: #eq)
        ]
    )
}

law c_use_array_and_rels(a: int, b: int) = a == b proof {
    #chain(
        claims: [a, a, a, a, a, a, a, b],
        steps: [
            #hyp,
            #sym,
            #refl(rel: #le),
            #hyp(rel: #lt),
            #sym(rel: #ge),
            #use("l_comm", args: [a, b], rel: #gt),
            #assume(why: "test", rel: #implies)
        ]
    )
}

law c_reflect_step(a: int) = a == a proof {
    #chain(
        claims: [a, a],
        steps: [#reflect("fn_mon")]
    )
}

law c_bad_unreg_theory(a: int) = a == a proof {
    #chain(theory: "Ghost", claims: [a, a], steps: [#refl])
}

law c_bad_missing_claims(a: int) = a == a proof {
    #chain(steps: [#refl])
}

law c_bad_missing_steps(a: int) = a == a proof {
    #chain(claims: [a])
}

law c_bad_non_array_claims(a: int) = a == a proof {
    #chain(claims: a, steps: [#refl])
}

law c_bad_non_array_steps(a: int) = a == a proof {
    #chain(claims: [a], steps: a)
}

law c_bad_claim_expr(a: int) = a == a proof {
    #chain(claims: ["str"], steps: [])
}

law c_bad_bare_step(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#bogus])
}

law c_bad_non_call_step(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [1])
}

law c_bad_non_atom_callee(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [fn_mon(a)])
}

law c_bad_call_step(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#bogus(a)])
}

law c_bad_use_no_arg(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#use()])
}

law c_bad_use_bad_name(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#use(123)])
}

law c_bad_use_bad_arg(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#use("l_comm", "not_theory", rel: #eq)])
}

law c_bad_use_bad_args_item(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#use("l_comm", args: ["not_theory"], rule: "x")])
}

law c_bad_reflect_unreg_norm(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#reflect("ghost_norm")])
}

law c_bad_rel_non_atom(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#refl(rel: 123)])
}

law c_empty_at(a: int, b: int) = a + b == b + a proof {
    #chain(claims: [a + b, b + a], steps: [#rewrite("l_comm", at: [])])
}

law c_bad_rewrite_no_arg(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#rewrite()])
}

law c_bad_rewrite_bad_name(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#rewrite(123)])
}

law c_bad_reflect_step_no_arg(a: int) = a == a proof {
    #chain(claims: [a, a], steps: [#reflect()])
}

law c_bad_reflect_step_missing_end(a: int) = a == a proof {
    #chain(claims: [a], steps: [#reflect("fn_mon")])
}

law c_bad_endpoints(a: int, b: int) = a == b proof {
    #chain(claims: [a, a], steps: [#refl])
}

law r_bad_no_arg(a: int) = a == a proof {
    #reflect()
}

law r_bad_arg(a: int) = a == a proof {
    #reflect(123)
}

law r_bad_goal(a: int) = "not_theory" == "not_theory" proof {
    #reflect("fn_mon", theory: "Semi")
}

law non_chain_proof(a: int) = a == a proof {
    #other(1)
}

law non_call_proof(a: int) = a == a proof {
    1
}

law non_atom_call_proof(a: int) = a == a proof {
    fn_mon(a)
}

proof standalone_p {
    #chain(claims: [1, 1], steps: [#refl])
}

main() -> int = 0;
"#;
    let (_syms, typed) = check_src(src);
    assert!(typed.theories.is_some());
    assert!(typed.has_errors());
}

#[test]
fn theories_wire_models_carriers_and_errors() {
    let src = r#"
@theory
interface Semi(T) {
    op: (T, T) -> T,
    law assoc(a: T, b: T, c: T) = op(op(a, b), c) == op(a, op(b, c)),
}

@theory
interface BoolT(T) {
    op: (T, T) -> T,
    law comm(a: T, b: T) = op(a, b) == op(b, a),
}

@model("BoolT", carrier: "bool")
struct BoolAndModel {
    op: (bool, bool) -> bool = (x, y) -> x && y,
}

@model("BoolT", carrier: "bool")
struct BoolBadModel {
    op: (bool, bool) -> bool = (x, y) -> x && !y,
}

@model("Semi", carrier: "f64")
struct FloatRefutedModel {
    op: (f64, f64) -> f64 = (x, y) -> x + y,
}

@model("Semi", carrier: "rat")
struct RatModel {
    op: (int, int) -> int = (x, y) -> x + y,
}

@model("Semi", carrier: "custom_ty")
struct CustomModel {
    op: (int, int) -> int,
}

@model("Semi", carrier: "int")
rec_model = { op: (x, y) -> x + y };

@model("Semi", carrier: "int")
bad_non_rec = 123;

@model()
struct MissingTheoryArg { x: int }

@model(123)
struct BadTheoryArg { x: int }

@model("NoSuchTheory")
struct UnregTheoryArg { x: int }

@model("Semi", carrier: "int")
struct BadFieldModel {
    op: int = 7,
}

@model("Semi")
not_a_struct(x: int) -> int = x;

main() -> int = 0;
"#;
    let (_syms, typed) = check_src(src);
    assert!(typed.theories.is_some());
    assert!(typed.has_errors());
}

#[test]
fn theories_wire_lower_poly_and_bool_discharge_direct() {
    let mut syms = Interner::new();
    let src = r#"
f(x: int, y: int) -> int =
    if !false && (x < y || x <= y || x > y || x >= y || x != y) then
        -(x + y - 1_000 * (x div 2) + (y mod 2))
    else
        (x, #ok).0;
g(p: bool, q: bool) -> bool = p.implies(q);
"#;
    let parsed = parse_module_with_mode(FileId(0), src, &mut syms, SyntaxMode::Legacy);
    let zero_ops = FastHashSet::default();
    let mut lowered_cnt = 0usize;
    for raw in 0..parsed.arena.expr_count() {
        let eid = zed_syntax::ast::ExprId(raw as u32);
        if ast_expr_to_theory_expr(&parsed.arena, eid, &zero_ops, &syms).is_some() {
            lowered_cnt += 1;
        }
        let _ = expr_has_chain_or_reflect(&parsed.arena, eid, &syms);
        let _ = extract_array_items(&parsed.arena, eid);
        let _ = extract_string_text(&parsed.arena, eid, &syms);
        let _ = extract_sym_or_string_sym(&parsed.arena, eid, &syms);
    }
    assert!(lowered_cnt >= 10);

    let a = syms.intern("a");
    let b = syms.intern("b");
    let op = syms.intern("op");
    let c0 = syms.intern("c0");
    let sp = Span::synthetic();

    // peel_implication_premises + classify_theory_law_kind (premises, non-eq, idemp, custom)
    let imp = TheoryExpr::binary(
        TheoryBinOp::Implies,
        TheoryExpr::var(a),
        TheoryExpr::binary(TheoryBinOp::Eq, TheoryExpr::var(a), TheoryExpr::var(a)),
    );
    let (prems, conc) = peel_implication_premises(imp);
    assert_eq!(prems.len(), 1);
    assert_eq!(
        classify_theory_law_kind(&[a], &prems, &conc),
        TheoryLawKind::Custom
    );
    assert_eq!(
        classify_theory_law_kind(&[a], &[], &TheoryExpr::var(a)),
        TheoryLawKind::Custom
    );
    let idemp_conc = TheoryExpr::binary(
        TheoryBinOp::Eq,
        TheoryExpr::call(op, vec![TheoryExpr::var(a), TheoryExpr::var(a)]),
        TheoryExpr::var(a),
    );
    assert_eq!(
        classify_theory_law_kind(&[a], &[], &idemp_conc),
        TheoryLawKind::Idempotent(op)
    );

    // inline_model_ops covering Val, Var(0-arity), Unary, Binary, Call(inlined+other), Tuple, If, Let
    let mut bodies = FastHashMap::default();
    bodies.insert(
        c0,
        ModelOpBody {
            params: Vec::new(),
            body: TheoryExpr::int_lit(0),
        },
    );
    bodies.insert(
        op,
        ModelOpBody {
            params: vec![a, b],
            body: TheoryExpr::binary(
                TheoryBinOp::Sub,
                TheoryExpr::unary(TheoryUnOp::Neg, TheoryExpr::var(a)),
                TheoryExpr::var(b),
            ),
        },
    );
    let rich = TheoryExpr::Let {
        name: a,
        value: Box::new(TheoryExpr::var(c0)),
        body: Box::new(TheoryExpr::If {
            cond: Box::new(TheoryExpr::bool_lit(true)),
            then_branch: Box::new(TheoryExpr::Tuple(vec![
                TheoryExpr::call(op, vec![TheoryExpr::var(a), TheoryExpr::var(b)]),
                TheoryExpr::call(c0, vec![TheoryExpr::int_lit(1)]),
            ])),
            else_branch: Box::new(TheoryExpr::unary(TheoryUnOp::Neg, TheoryExpr::var(b))),
        }),
    };
    assert!(inline_model_ops(&rich, &bodies).is_some());

    // verify_model_law_concrete: int poly (neg, add, sub, mul -> Proved & Refuted & Open & Refl)
    // and bool exhaustive (CheckedExhaustive, Refuted, Open on unsupported op)
    let mk_law = |binders: Vec<_>, conclusion: TheoryExpr| TheoryLaw {
        name: op,
        binders,
        premises: Vec::new(),
        conclusion,
        kind: TheoryLawKind::Custom,
        span: sp,
    };
    let empty_bodies = FastHashMap::default();
    let poly_ok = mk_law(
        vec![a, b],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(
                TheoryBinOp::Mul,
                TheoryExpr::unary(
                    TheoryUnOp::Neg,
                    TheoryExpr::binary(TheoryBinOp::Sub, TheoryExpr::var(a), TheoryExpr::var(b)),
                ),
                TheoryExpr::int_lit(2),
            ),
            TheoryExpr::binary(
                TheoryBinOp::Sub,
                TheoryExpr::binary(TheoryBinOp::Mul, TheoryExpr::int_lit(2), TheoryExpr::var(b)),
                TheoryExpr::binary(TheoryBinOp::Mul, TheoryExpr::int_lit(2), TheoryExpr::var(a)),
            ),
        ),
    );
    assert!(matches!(
        verify_model_law_concrete(&poly_ok, &empty_bodies, "int", &syms),
        ModelLawDischarge::Proved(_)
    ));
    let poly_ref = mk_law(
        vec![a, b],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(TheoryBinOp::Sub, TheoryExpr::var(a), TheoryExpr::var(b)),
            TheoryExpr::binary(TheoryBinOp::Sub, TheoryExpr::var(b), TheoryExpr::var(a)),
        ),
    );
    assert!(matches!(
        verify_model_law_concrete(&poly_ref, &empty_bodies, "int", &syms),
        ModelLawDischarge::Refuted(_)
    ));
    let poly_refl = mk_law(
        vec![a],
        TheoryExpr::binary(TheoryBinOp::Eq, TheoryExpr::var(a), TheoryExpr::var(a)),
    );
    assert!(matches!(
        verify_model_law_concrete(&poly_refl, &empty_bodies, "custom", &syms),
        ModelLawDischarge::Proved(_)
    ));
    let non_eq = mk_law(vec![a], TheoryExpr::var(a));
    assert_eq!(
        verify_model_law_concrete(&non_eq, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );
    let non_poly = mk_law(
        vec![a],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(
                TheoryBinOp::DivEuclid,
                TheoryExpr::var(a),
                TheoryExpr::int_lit(2),
            ),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&non_poly, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );
    let big_int = mk_law(
        vec![a],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::Val(TheoryVal::Int(Int::from(0))),
            TheoryExpr::call(op, vec![TheoryExpr::var(a)]),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&big_int, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );

    // Bool exhaustive: CheckedExhaustive (with !, ==, !=, &&, ||, implies), Refuted, Open
    let bool_taut = mk_law(
        vec![a, b],
        TheoryExpr::binary(
            TheoryBinOp::Implies,
            TheoryExpr::binary(TheoryBinOp::And, TheoryExpr::var(a), TheoryExpr::var(b)),
            TheoryExpr::binary(
                TheoryBinOp::Or,
                TheoryExpr::unary(TheoryUnOp::Not, TheoryExpr::bool_lit(false)),
                TheoryExpr::binary(TheoryBinOp::Ne, TheoryExpr::var(a), TheoryExpr::var(b)),
            ),
        ),
    );
    assert!(matches!(
        verify_model_law_concrete(&bool_taut, &empty_bodies, "bool", &syms),
        ModelLawDischarge::CheckedExhaustive(_)
    ));
    let bool_ref = mk_law(
        vec![a, b],
        TheoryExpr::binary(TheoryBinOp::Eq, TheoryExpr::var(a), TheoryExpr::var(b)),
    );
    assert!(matches!(
        verify_model_law_concrete(&bool_ref, &empty_bodies, "bool", &syms),
        ModelLawDischarge::Refuted(_)
    ));
    let bool_open = mk_law(
        vec![a],
        TheoryExpr::binary(
            TheoryBinOp::Add,
            TheoryExpr::var(a),
            TheoryExpr::bool_lit(true),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&bool_open, &empty_bodies, "bool", &syms),
        ModelLawDischarge::Open
    );

    // poly.rs overflow & non-i128 edges: huge int literal, i128::MIN neg, i128::MAX + i128::MAX, i128::MAX * 2
    let huge = Int::from(i128::MAX).mul(&Int::from(i128::MAX));
    let huge_law = mk_law(
        vec![a],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::Val(TheoryVal::Int(huge)),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&huge_law, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );
    let neg_min_law = mk_law(
        vec![a],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::unary(
                TheoryUnOp::Neg,
                TheoryExpr::Val(TheoryVal::Int(Int::from(i128::MIN))),
            ),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&neg_min_law, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );
    let add_ovf_law = mk_law(
        vec![a],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(
                TheoryBinOp::Add,
                TheoryExpr::Val(TheoryVal::Int(Int::from(i128::MAX))),
                TheoryExpr::Val(TheoryVal::Int(Int::from(i128::MAX))),
            ),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&add_ovf_law, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );
    let mul_ovf_law = mk_law(
        vec![a],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(
                TheoryBinOp::Mul,
                TheoryExpr::Val(TheoryVal::Int(Int::from(i128::MAX))),
                TheoryExpr::int_lit(2),
            ),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&mul_ovf_law, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );
    let sub_ovf_law = mk_law(
        vec![a],
        TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::binary(
                TheoryBinOp::Sub,
                TheoryExpr::Val(TheoryVal::Int(Int::from(i128::MIN))),
                TheoryExpr::int_lit(1),
            ),
            TheoryExpr::int_lit(0),
        ),
    );
    assert_eq!(
        verify_model_law_concrete(&sub_ovf_law, &empty_bodies, "int", &syms),
        ModelLawDischarge::Open
    );
    // Annotated + empty-block AST lowering in lower.rs & chain_parse.rs
    let parsed_ann = parse_module_with_mode(
        FileId(2),
        "h(x: int) -> int = { @pure { x } };\n",
        &mut syms,
        SyntaxMode::Legacy,
    );
    for raw in 0..parsed_ann.arena.expr_count() {
        let eid = zed_syntax::ast::ExprId(raw as u32);
        let _ = ast_expr_to_theory_expr(&parsed_ann.arena, eid, &zero_ops, &syms);
        let _ = expr_has_chain_or_reflect(&parsed_ann.arena, eid, &syms);
    }
}
