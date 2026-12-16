//! Surface AST bridge coverage for `tensor::ast_bridge` and `unit_check::ast_bridge*`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::too_many_lines,
    clippy::cast_possible_truncation,
    clippy::similar_names,
    reason = "integration test assertions"
)]

use zed_check::tensor::check_ast_tensor_shapes;
use zed_check::unit_check::{UnitCheckEnv, check_ast_unit_annotations};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, Expr, ExprId, InitTarget, ParBoolOp, Param, Stmt,
    StructField, TestCase, Type, TypeArg,
};

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn ast_bridges_exhaustive_surface_and_direct_arena_variants() {
    let src = "\
import foo.bar;\n\
type Color = #red | #blue;\n\
type MapC = (Color with units([\"m\", \"s\"])) -> f64;\n\
top_x: f64 with units(\"m\") = 1.0;\n\
struct S { a: f64 = 1.0 }\n\
f(x: f64 = 0.0, y: [f64; 2]) -> f64 {\n\
  a = -x; b = x + 1.0; c = y[0]; d = x is f64; r = 0..10;\n\
  t = (a, b); arr = [a, b]; rec = { k: a, m: b }; up = rec with { k: 2.0 };\n\
  s1 = \"hi ${a}\"; f1 = rec.k; f2 = rec?.k; rf = a::units; mc = a.abs();\n\
  lam = (z: f64) => z; iv = if true { a } else { b }; mv = match a { _ => b };\n\
  fv = for z in arr where true { z }; lv = loop { break; };\n\
  while false; until true; return a;\n\
}\n";
    let mut interner = Interner::new();
    let (parsed, _, _) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let _ = check_ast_tensor_shapes(&mut env, &parsed.arena, &parsed.top_decls, &mut interner);
    let _ = check_ast_unit_annotations(&mut env, &parsed.arena, &parsed.top_decls, &mut interner);

    let mut ast = AstArena::new();
    let u_sym = interner.intern("units");
    let m_sym = interner.intern("m");
    let s_sym = interner.intern("s");
    let bad_sym = interner.intern("not_a_unit_xyz");
    let x_sym = interner.intern("x");
    let one_e = ast.alloc_expr(Expr::Float(interner.intern("1.0")), sp());
    let m_str = ast.alloc_expr(Expr::String(m_sym), sp());
    let s_str = ast.alloc_expr(Expr::String(s_sym), sp());
    let bad_str = ast.alloc_expr(Expr::String(bad_sym), sp());
    let carg = |v: ExprId| CallArg {
        label: None,
        value: Some(v),
        span: sp(),
    };
    let with_m = ast.alloc_expr(
        Expr::WithFacet {
            base: one_e,
            facet: u_sym,
            args: vec![carg(m_str)],
        },
        sp(),
    );
    let wo_mismatch = ast.alloc_expr(
        Expr::Without {
            base: with_m,
            facet: u_sym,
            args: Some(vec![carg(s_str)]),
        },
        sp(),
    );
    let wo_bad = ast.alloc_expr(
        Expr::Without {
            base: one_e,
            facet: u_sym,
            args: Some(vec![carg(bad_str)]),
        },
        sp(),
    );
    let par_b = ast.alloc_expr(
        Expr::ParBool {
            op: ParBoolOp::And,
            operands: vec![one_e, one_e],
        },
        sp(),
    );
    let mut_mc = ast.alloc_expr(
        Expr::MutMethodCall {
            receiver: one_e,
            method: x_sym,
            args: vec![carg(one_e)],
        },
        sp(),
    );
    let inner_d = ast.alloc_decl(Decl::Expr(par_b), sp());
    let stmts = vec![
        ast.alloc_stmt(Stmt::Expr(wo_mismatch), sp()),
        ast.alloc_stmt(Stmt::Expr(wo_bad), sp()),
        ast.alloc_stmt(Stmt::Expr(mut_mc), sp()),
        ast.alloc_stmt(Stmt::Decl(inner_d), sp()),
        ast.alloc_stmt(
            Stmt::Emit {
                target: None,
                value: one_e,
            },
            sp(),
        ),
        ast.alloc_stmt(
            Stmt::Initial {
                target: InitTarget::Names(vec![x_sym]),
                value: one_e,
                carry_forward: false,
            },
            sp(),
        ),
        ast.alloc_stmt(Stmt::Break, sp()),
    ];
    let blk = ast.alloc_expr(
        Expr::Block {
            stmts,
            tail: Some(one_e),
        },
        sp(),
    );
    let ty_f64 = ast.alloc_type(Type::Name(vec![interner.intern("f64")]), sp());
    let d_fn = ast.alloc_decl(
        Decl::Function {
            local: false,
            name: x_sym,
            params: vec![Param {
                name: x_sym,
                ty: Some(ty_f64),
                default: Some(one_e),
                span: sp(),
            }],
            ret_ty: Some(ty_f64),
            body: blk,
            tests: vec![TestCase {
                input: one_e,
                expected: one_e,
                span: sp(),
            }],
        },
        sp(),
    );
    let d_struct = ast.alloc_decl(
        Decl::Struct {
            local: false,
            name: x_sym,
            type_params: vec![],
            fields: vec![StructField::Import {
                path: vec![x_sym],
                args: vec![TypeArg {
                    name: None,
                    ty: ty_f64,
                }],
                span: sp(),
            }],
        },
        sp(),
    );
    let d_bind = ast.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Name(x_sym)],
            ty: Some(ty_f64),
            value: one_e,
        },
        sp(),
    );
    let d_err = ast.alloc_decl(Decl::Error, sp());
    let decls = vec![d_fn, d_struct, d_bind, d_err];
    let _ = check_ast_tensor_shapes(&mut env, &ast, &decls, &mut interner);
    let urep = check_ast_unit_annotations(&mut env, &ast, &decls, &mut interner);
    assert!(urep.diagnostics.len() >= 2);
}
