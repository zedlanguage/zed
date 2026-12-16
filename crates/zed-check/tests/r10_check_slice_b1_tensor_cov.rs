//! Coverage suite for `crates/zed-check/src/tensor/{lower,ast_bridge}.rs`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::too_many_lines,
    clippy::cast_possible_truncation,
    clippy::similar_names,
    reason = "integration test assertions"
)]

use zed_check::env::TypeEnv;
use zed_check::tensor::{
    ShapeUnifier, SizeExpr, SizeVarScope, check_ast_tensor_shapes, lower_shape_dim_expr,
    lower_shape_dims, lower_sized_array_type, shape_to_morphism_type_id,
};
use zed_check::unit_check::{UnitCheckEnv, check_ast_unit_annotations};
use zed_domains::shapes::NonLinearSize;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{
    AstArena, BinOp, Expr, ExprId, ShapeDim, Type as AstType, TypeId as AstTypeId, UnaryOp,
};
use zed_syntax::parse_module;
use zed_types::TypeArena;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn tensor_lower_covers_all_expr_ops_and_errors() {
    let mut ast = AstArena::new();
    let mut interner = Interner::new();
    let mut unifier = ShapeUnifier::new();
    let mut scope = SizeVarScope::new();
    let s = sp();

    let sym_n = interner.intern("n");
    assert_eq!(scope.lookup(sym_n), None);
    let e_n = ast.alloc_expr(Expr::Name(sym_n), s);
    let sz_n = lower_shape_dim_expr(0, e_n, &ast, &interner, &mut unifier, &mut scope).unwrap();
    let v_n = scope.lookup(sym_n).expect("bound size var");
    assert_eq!(sz_n, SizeExpr::var(v_n));
    assert_eq!(
        lower_shape_dim_expr(0, e_n, &ast, &interner, &mut unifier, &mut scope).unwrap(),
        sz_n
    );

    let (s2, s3, s0, sbad) = (
        interner.intern("2"),
        interner.intern("3"),
        interner.intern("0"),
        interner.intern("not_a_num"),
    );
    let e2 = ast.alloc_expr(Expr::Int(s2), s);
    let e3 = ast.alloc_expr(Expr::Int(s3), s);
    let e0 = ast.alloc_expr(Expr::Int(s0), s);
    let ebad = ast.alloc_expr(Expr::Int(sbad), s);

    let bin = |ast: &mut AstArena, op, lhs, rhs| ast.alloc_expr(Expr::Binary { op, lhs, rhs }, s);
    let e_add = bin(&mut ast, BinOp::Add, e2, e3);
    let e_sub = bin(&mut ast, BinOp::Sub, e3, e2);
    let e_mul = bin(&mut ast, BinOp::Mul, e2, e3);
    let e_div = bin(&mut ast, BinOp::IntDiv, e3, e2);
    let e_div_sym = bin(&mut ast, BinOp::IntDiv, e_n, e2);
    let e_div_zero = bin(&mut ast, BinOp::IntDiv, e3, e0);
    let e_pow = bin(&mut ast, BinOp::Pow, e2, e3);
    let e_pow_sym = bin(&mut ast, BinOp::Pow, e_n, e2);
    let e_bad_bin = bin(&mut ast, BinOp::Eq, e2, e3);
    let e_neg_affine = ast.alloc_expr(
        Expr::Unary {
            op: UnaryOp::Neg,
            operand: e2,
        },
        s,
    );
    let e_neg_nl = ast.alloc_expr(
        Expr::Unary {
            op: UnaryOp::Neg,
            operand: e_pow_sym,
        },
        s,
    );
    let e_not = ast.alloc_expr(
        Expr::Unary {
            op: UnaryOp::Not,
            operand: e2,
        },
        s,
    );
    let e_bool = ast.alloc_expr(Expr::Bool(true), s);

    assert_eq!(
        lower_shape_dim_expr(0, e_add, &ast, &interner, &mut unifier, &mut scope)
            .unwrap()
            .as_const(),
        Some(&Int::from(5_i64))
    );
    assert_eq!(
        lower_shape_dim_expr(0, e_sub, &ast, &interner, &mut unifier, &mut scope)
            .unwrap()
            .as_const(),
        Some(&Int::from(1_i64))
    );
    assert_eq!(
        lower_shape_dim_expr(0, e_mul, &ast, &interner, &mut unifier, &mut scope)
            .unwrap()
            .as_const(),
        Some(&Int::from(6_i64))
    );
    assert_eq!(
        lower_shape_dim_expr(0, e_div, &ast, &interner, &mut unifier, &mut scope)
            .unwrap()
            .as_const(),
        Some(&Int::from(1_i64))
    );
    assert!(matches!(
        lower_shape_dim_expr(0, e_div_sym, &ast, &interner, &mut unifier, &mut scope).unwrap(),
        SizeExpr::NonLinear(NonLinearSize::IntDiv { .. })
    ));
    assert!(
        lower_shape_dim_expr(0, e_div_zero, &ast, &interner, &mut unifier, &mut scope).is_err()
    );
    assert_eq!(
        lower_shape_dim_expr(0, e_pow, &ast, &interner, &mut unifier, &mut scope)
            .unwrap()
            .as_const(),
        Some(&Int::from(8_i64))
    );
    assert!(matches!(
        lower_shape_dim_expr(0, e_pow_sym, &ast, &interner, &mut unifier, &mut scope).unwrap(),
        SizeExpr::NonLinear(NonLinearSize::Pow { .. })
    ));
    assert!(lower_shape_dim_expr(0, e_bad_bin, &ast, &interner, &mut unifier, &mut scope).is_err());
    assert!(lower_shape_dim_expr(0, e_neg_nl, &ast, &interner, &mut unifier, &mut scope).is_ok());
    assert!(lower_shape_dim_expr(0, e_not, &ast, &interner, &mut unifier, &mut scope).is_err());
    assert!(lower_shape_dim_expr(0, e_bool, &ast, &interner, &mut unifier, &mut scope).is_err());
    assert!(lower_shape_dim_expr(0, ebad, &ast, &interner, &mut unifier, &mut scope).is_err());
    assert!(
        lower_shape_dim_expr(0, ExprId(99_999), &ast, &interner, &mut unifier, &mut scope).is_err()
    );

    let ok_dims = vec![
        ShapeDim {
            name: None,
            extent: None,
            span: s,
        },
        ShapeDim {
            name: None,
            extent: Some(e0),
            span: s,
        },
        ShapeDim {
            name: Some(sym_n),
            extent: Some(e3),
            span: s,
        },
    ];
    let shape = lower_shape_dims(&ok_dims, &ast, &interner, &mut unifier, &mut scope).unwrap();
    let mut arena = TypeArena::new();
    let f64_ty = arena.f64_ty;
    let _morph = shape_to_morphism_type_id(&mut arena, &shape, f64_ty);

    let bad_dims = vec![
        ShapeDim {
            name: None,
            extent: Some(e_neg_affine),
            span: s,
        },
        ShapeDim {
            name: None,
            extent: Some(e_not),
            span: s,
        },
    ];
    assert_eq!(
        lower_shape_dims(&bad_dims, &ast, &interner, &mut unifier, &mut scope)
            .unwrap_err()
            .len(),
        2
    );

    let mut intr2 = Interner::new();
    let parsed_empty = parse_module(FileId(0), "", &mut intr2);
    let resolved = resolve_unit(
        &parsed_empty.arena,
        &parsed_empty.top_decls,
        &intr2,
        &PreludeConfig::default(),
    );
    let mut tenv = TypeEnv::new(&resolved, &mut intr2);
    let elem = tenv.arena.f64_ty;
    let unsized_tid = ast.alloc_type(AstType::Array(AstTypeId(0)), s);
    let _ = lower_sized_array_type(&mut tenv, &ast, &interner, unsized_tid, elem);

    let sized_ok = ast.alloc_type(AstType::Array(AstTypeId(0)), s);
    ast.set_array_type_dims(sized_ok, ok_dims);
    let _ = lower_sized_array_type(&mut tenv, &ast, &interner, sized_ok, elem);

    let sized_bad = ast.alloc_type(AstType::Array(AstTypeId(0)), s);
    ast.set_array_type_dims(sized_bad, bad_dims);
    assert_eq!(
        lower_sized_array_type(&mut tenv, &ast, &interner, sized_bad, elem),
        tenv.arena.never
    );
    assert!(!tenv.diags.is_empty());
}

#[test]
fn tensor_ast_bridge_walks_all_decls_types_and_exprs() {
    let src = r#"
type Vec3 = [f64; 3]
type Pair = (int, [f64; 2])
type Rec = { a: [f64; 2], b: int }
type UnionT = int | [f64; 2]
type InterT = int & [f64; 2]
type DiffT = int \ [f64; 2]
type NotT = !int
type ArrFn = (x: int[0..<2] with units(["m", "s"])) -> f64
type BadUnits = (x: int with units(["m"])) -> f64
type BadUnitsArg = (x: int[0..<2] with units([123])) -> f64
type BadUnitsLen = (x: int[0..<3] with units(["m", "s"])) -> f64
type BadDim = [f64; -1]
type OtherFacet = int with nonzero

struct Boxed {
  vals: [f64; 2] = [1.0, 2.0]
}

exercise(x: [f64; 2] = [0.0, 0.0]) -> [f64; 2] = {
  v: [f64; 2] = x
  initial acc: [f64; 2] = x
  if true {
    s = "hi \(v)"
    t = (1, 2)
    r = { k: v }
    u = r with { k: x }
    m = match v { _ => v }
    f = for i in 0..<2 if true { i }
    lam = (p: [f64; 2] = x) -> p
    c = lam(v)
    ix = c[0]
    ok = ix is [f64; 2]
    e = v else _ => x
    return v
  } else {
    return acc
  }
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let report = check_ast_tensor_shapes(&mut env, &parsed.arena, &parsed.top_decls, &mut interner);
    assert!(report.shapes.len() >= 5);
    assert!(!report.level_unit_maps.is_empty());
    assert!(report.diagnostics.len() >= 3);
}

#[test]
fn unit_ast_bridge_walks_all_decls_types_and_exprs() {
    let src = r#"
@units("m")
@units("s")
@units(123)
@assumedUnits("m")
@assumedUnits("s")
@other("x")
annotated_fn(x: f64 with units("m") with assumedUnits("m") with units(99) with nonzero = 1.0) -> f64 with assumedUnits("m") = {
  a: f64 with units("m") = 1.0 with units("m")
  b = 1.0 with units(42)
  c = 1.0 with assumedUnits("m")
  d = 1.0 with nonzero
  e = (1.0 with units("m")) without units("s")
  f = (1.0 with units("m")) without units(42)
  g = (1.0 with units("m")) without units("not_a_unit_xyz")
  h = (1.0 with units("m")) without taint
  initial acc: int with units("B") = 0
  if true {
    s = "v=\(a)"
    t = (a, b)
    r = { k: a }
    u = r with { k: b }
    m = match a { _ => a }
    fo = for i in 0..<2 if true { i }
    lam = (p: f64 with units("m") = 1.0) -> p
    res = lam(a)
    ix = [res][0]
    ok = ix is f64
    el = a else _ => b
    return a
  } else {
    return a
  }
}

@assumedUnits("m")
struct Boxed {
  len: int with assumedUnits("B") = 0
}

type AliasT = (int with units("m"), f64 | int, f64 & int, int \ int, !int, [int], { f: int })
type ArrowT = (x: int with assumedUnits("B")) -> int with units("m")
type RangeT = int[0..<10]
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let report =
        check_ast_unit_annotations(&mut env, &parsed.arena, &parsed.top_decls, &mut interner);
    assert!(report.checked_facets >= 10);
    assert!(report.forwarded_result_units >= 1);
    assert!(!report.resolved_units.is_empty());
    assert!(report.diagnostics.len() >= 5);
}
