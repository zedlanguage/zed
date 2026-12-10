//! Check source propositions and reject incomplete or unprovable certificate inputs.
#![forbid(unsafe_code)]

use super::*;
use zed_driver::{CompileConfig, compile_source};
use zed_span::Span;

#[test]
fn declared_laws_round_trip_and_untrusted_goals_refuse() -> Result<()> {
    let source = r#"
        interface I { law add_comm(a: int, b: int) = a + b == b + a, }
        struct S { x: int = 0, law id_ok(a: int) = a + 0 == a, }
        main() -> int = 0;
    "#;
    let unit = compile_source("owners", source, CompileConfig::default())?;
    ensure!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let goals = collect(&unit)?;
    assert_eq!(goals.len(), 4);
    let laws = LawContext::new();
    for g in goals.values() {
        assert!(!g.witness(&laws)?.is_empty());
    }
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let prop = ProofExpr::binary(BinOp::Gt, ProofExpr::var(x), ProofExpr::var(x));
    let mut invalid = Goal {
        proposition: prop.clone(),
        conclusion: prop,
        premises: Vec::new(),
        vars: vec![x],
        bools: Vec::new(),
        cached_term: None,
    };
    assert!(invalid.witness(&laws).is_err());
    invalid.vars.clear();
    invalid.conclusion = ProofExpr::bool_lit(false);
    assert!(invalid.witness(&laws).is_err());
    Ok(())
}

#[test]
fn unsupported_source_nodes_and_incomplete_preconditions_refuse() {
    let span = Span::synthetic();
    let mut interner = Interner::new();
    let mut ast = AstArena::new();
    let bad_integer = interner.intern("invalid");
    let value = ast.alloc_expr(Expr::Int(bad_integer), span);
    assert!(translate(&ast, &interner, value, &[]).is_err());
    let predicate = ast.alloc_expr(Expr::Bool(true), span);
    let expr = ast.alloc_expr(Expr::Name(bad_integer), span);
    assert!(translate(&ast, &interner, expr, &[]).is_err());
    let expr = ast.alloc_expr(
        Expr::Binary {
            op: AstOp::Div,
            lhs: predicate,
            rhs: predicate,
        },
        span,
    );
    assert!(translate(&ast, &interner, expr, &[]).is_err());
    let a = Annot {
        name: interner.intern("require"),
        has_parens: true,
        span,
        args: vec![],
    };
    assert!(lower_goals(&ast, &interner, &[], &[a], predicate, None).is_err());
}

#[test]
fn member_domains_are_enforced_at_construction_and_ascription() -> Result<()> {
    let declarations =
        "interface I { x: int, law positive() = x > 0 } struct S { x: int, law small() = x < 8 }";
    for (body, valid) in [
        (
            "read(i: I) -> int = i.x; main() -> int = read({x: 1});",
            true,
        ),
        (
            "read(i: I) -> int = i.x; main() -> int = read({x: 0});",
            false,
        ),
        ("main() -> int = S(x: 8).x;", false),
    ] {
        let unit = compile_source(
            "ascription",
            &format!("{declarations} {body}"),
            CompileConfig::default(),
        )?;
        assert_eq!(!unit.has_errors(), valid, "{:?}", unit.diagnostics);
    }
    Ok(())
}

#[test]
fn a_field_bound_cannot_constrain_a_shadowing_law_parameter() -> Result<()> {
    let unit = compile_source(
        "shadow",
        "struct S { x: int, y: int, law nonnegative(x: int) = x >= 0 } main() -> int = 0;",
        CompileConfig::default(),
    )?;
    let ast = &unit.staged.parsed.arena;
    let owner = *unit.staged.parsed.top_decls.iter().find(|id| {
        matches!(ast.decl(**id), Some(Decl::Struct { name, .. }) if unit.interner.resolve(*name) == Some("S"))
    }).context("missing test struct")?;
    let law = &ast.struct_laws(owner)[0];
    assert!(field_bound(ast, &unit.interner, owner, &law.params, law.body).is_none());
    assert_eq!(law_params(ast, owner, &law.params, law.body), law.params);
    // Without the parameter, the same expression binds the typed field inside a block.
    let mut block_ast = ast.clone();
    let block = block_ast.alloc_expr(
        Expr::Block {
            stmts: vec![],
            tail: Some(law.body),
        },
        law.span,
    );
    let fields = law_params(&block_ast, owner, &[], block);
    assert_eq!(fields.len(), 1);
    assert_eq!(fields[0].name, law.params[0].name);
    assert!(fields[0].ty.is_some());
    // A non-member owner cannot supply the field binding or its interval.
    let main = *unit
        .staged
        .parsed
        .top_decls
        .last()
        .context("missing entry")?;
    assert!(field_bound(ast, &unit.interner, main, &[], law.body).is_none());
    assert!(law_params(ast, main, &[], law.body).is_empty());
    assert!(unit.has_errors());
    Ok(())
}

#[test]
fn annotated_struct_and_linear_products_replay_with_field_bounds() -> Result<()> {
    let unit = compile_source(
        "linear",
        "@checked struct S { y: int, x: int, law nonnegative() = x >= 0 } @ensure(2*x + x*2 >= 0) f(x: int[0..]) -> int = x; main() -> int = f(1);",
        CompileConfig::default(),
    )?;
    ensure!(!unit.has_errors(), "{:?}", unit.diagnostics);
    for goal in collect(&unit)?.values() {
        goal.witness(&LawContext::new())?;
    }
    Ok(())
}

#[test]
fn target_requirement_requires_one_annotation_and_an_atom() {
    use zed_syntax::ast::CallArg;
    let mut ast = AstArena::new();
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let target = Annot {
        name: interner.intern("target"),
        args: vec![],
        has_parens: false,
        span,
    };
    let require = interner.intern("require");
    let atom = ast.alloc_expr(Expr::Atom(interner.intern("gpu")), span);
    let flag = ast.alloc_expr(Expr::Bool(true), span);
    for (annots, expr) in [
        (vec![target.clone(), target.clone()], atom),
        (vec![target.clone()], flag),
        (vec![target], ExprId(u32::MAX)),
    ] {
        let expr = ast.alloc_expr(Expr::Annotated { annots, expr }, span);
        let requirement = Annot {
            name: require,
            has_parens: true,
            span,
            args: vec![CallArg {
                label: None,
                value: Some(expr),
                span,
            }],
        };
        assert_eq!(target_requirement(&ast, &interner, &requirement), None);
    }
}

#[test]
fn implies_conjunction_cached_term_and_nonlinear_edges() -> Result<()> {
    let unit = compile_source(
        "implies_and",
        "@ensure((x >= 1).implies(x >= 0 && x + 1 >= 2)) f(x: int) -> int = x; main() -> int = f(2);",
        CompileConfig::default(),
    )?;
    ensure!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let laws = LawContext::new();
    let goals = collect(&unit)?;
    assert!(goals.len() >= 2);
    for g in goals.values() {
        assert!(!g.witness(&laws)?.is_empty());
    }

    // Valid cached_term short-circuit path in Goal::witness using a real Omega ProofTerm.
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let prem = ProofExpr::binary(BinOp::Ge, ProofExpr::var(x), ProofExpr::int_lit(1));
    let conc = ProofExpr::binary(BinOp::Ge, ProofExpr::var(x), ProofExpr::int_lit(0));
    let prop = ProofExpr::implies(prem.clone(), conc.clone());
    let KernelOmegaOutcome::Proved { proof_term, .. } = prove_presburger_with_kernel(
        &laws,
        &[x],
        std::slice::from_ref(&prem),
        &conc,
        OmegaWorkBudget::DEFAULT,
    )?
    else {
        bail!("expected kernel omega proof");
    };
    let cached_ok = Goal {
        proposition: prop,
        conclusion: conc,
        premises: vec![prem],
        vars: vec![x],
        bools: Vec::new(),
        cached_term: Some(proof_term),
    };
    assert!(!cached_ok.witness(&laws)?.is_empty());

    // Non-linear integer goal (`x * x`) must fail closed during translation.
    let mut ast = AstArena::new();
    let span = Span::synthetic();
    let x1 = ast.alloc_expr(Expr::Name(x), span);
    let x2 = ast.alloc_expr(Expr::Name(x), span);
    let mul = ast.alloc_expr(
        Expr::Binary {
            op: AstOp::Mul,
            lhs: x1,
            rhs: x2,
        },
        span,
    );
    let err = translate(&ast, &interner, mul, &[x]).unwrap_err();
    assert!(err.to_string().contains("non-linear goal"));
    Ok(())
}
