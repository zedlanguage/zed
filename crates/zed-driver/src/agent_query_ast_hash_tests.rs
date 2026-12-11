//! Unit tests for iterative de Bruijn α-invariant AST hashing (`agent_query_ast_hash`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, Param, Stmt,
    StmtId, Type, UnaryOp,
};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use super::alpha_hash_ast_decl_iter;

fn synthetic_param(name: zed_intern::SymId, ty: Option<zed_syntax::ast::TypeId>) -> Param {
    Param {
        name,
        ty,
        default: None,
        span: Span::synthetic(),
    }
}

#[test]
fn alpha_hash_decl_variants_and_alpha_invariance() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_sym = interner.intern("int");
    let recv_sym = interner.intern("Vec2");
    let m_sym = interner.intern("norm");
    let f1_sym = interner.intern("f1");
    let f2_sym = interner.intern("f2");
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let x_sym = interner.intern("x");
    let y_sym = interner.intern("y");
    let free_sym = interner.intern("global_k");
    let alias_sym = interner.intern("MyInt");
    let bind_sym = interner.intern("CONST_VAL");
    let struct_sym = interner.intern("Empty");

    let mut arena = AstArena::new();
    let int_ty = arena.alloc_type(Type::Name(vec![int_sym]), sp);

    // Function f1(a: int, b) -> int = a + b + global_k
    let e_a = arena.alloc_expr(Expr::Name(a_sym), sp);
    let e_b = arena.alloc_expr(Expr::Name(b_sym), sp);
    let e_free = arena.alloc_expr(Expr::Name(free_sym), sp);
    let e_ab = arena.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_a,
            rhs: e_b,
        },
        sp,
    );
    let body1 = arena.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_ab,
            rhs: e_free,
        },
        sp,
    );
    let d_f1 = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: f1_sym,
            params: vec![
                synthetic_param(a_sym, Some(int_ty)),
                synthetic_param(b_sym, None),
            ],
            ret_ty: Some(int_ty),
            body: body1,
            tests: Vec::new(),
        },
        sp,
    );

    // Alpha-equivalent function f2(x: int, y) -> int = x + y + global_k
    let e_x = arena.alloc_expr(Expr::Name(x_sym), sp);
    let e_y = arena.alloc_expr(Expr::Name(y_sym), sp);
    let e_xy = arena.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_x,
            rhs: e_y,
        },
        sp,
    );
    let body2 = arena.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_xy,
            rhs: e_free,
        },
        sp,
    );
    let d_f2 = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: f2_sym,
            params: vec![
                synthetic_param(x_sym, Some(int_ty)),
                synthetic_param(y_sym, None),
            ],
            ret_ty: Some(int_ty),
            body: body2,
            tests: Vec::new(),
        },
        sp,
    );
    assert_eq!(
        alpha_hash_ast_decl_iter(&arena, d_f1, &interner),
        alpha_hash_ast_decl_iter(&arena, d_f2, &interner)
    );

    // Function without return type differs from typed return.
    let d_f_no_ret = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: f1_sym,
            params: vec![synthetic_param(a_sym, None)],
            ret_ty: None,
            body: e_a,
            tests: Vec::new(),
        },
        sp,
    );

    // Method declaration.
    let d_method = arena.alloc_decl(
        Decl::Method {
            local: false,
            receiver: recv_sym,
            name: m_sym,
            params: vec![synthetic_param(a_sym, Some(int_ty))],
            ret_ty: Some(int_ty),
            body: e_a,
            tests: Vec::new(),
        },
        sp,
    );

    // Top-level Bind with type and without type.
    let lit_int = arena.alloc_expr(Expr::Int(interner.intern("42")), sp);
    let d_bind_typed = arena.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Name(bind_sym)],
            ty: Some(int_ty),
            value: lit_int,
        },
        sp,
    );
    let d_bind_untyped = arena.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Name(bind_sym)],
            ty: None,
            value: lit_int,
        },
        sp,
    );

    // TypeAlias declaration.
    let d_alias = arena.alloc_decl(
        Decl::TypeAlias {
            local: false,
            name: alias_sym,
            type_params: Vec::new(),
            ty: int_ty,
        },
        sp,
    );

    // Fallback Decl (Struct) and out-of-bounds DeclId.
    let d_struct = arena.alloc_decl(
        Decl::Struct {
            local: false,
            name: struct_sym,
            type_params: Vec::new(),
            fields: Vec::new(),
        },
        sp,
    );

    let h_no_ret = alpha_hash_ast_decl_iter(&arena, d_f_no_ret, &interner);
    let h_method = alpha_hash_ast_decl_iter(&arena, d_method, &interner);
    let h_bt = alpha_hash_ast_decl_iter(&arena, d_bind_typed, &interner);
    let h_bu = alpha_hash_ast_decl_iter(&arena, d_bind_untyped, &interner);
    let h_alias = alpha_hash_ast_decl_iter(&arena, d_alias, &interner);
    let h_struct = alpha_hash_ast_decl_iter(&arena, d_struct, &interner);
    let h_oob = alpha_hash_ast_decl_iter(&arena, DeclId(9_999), &interner);

    assert_ne!(h_no_ret, h_method);
    assert_ne!(h_bt, h_bu);
    assert_ne!(h_alias, h_struct);
    assert_eq!(h_struct, h_oob);
}

#[test]
fn alpha_hash_all_stmt_and_expr_variants_covered() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_sym = interner.intern("int");
    let x_sym = interner.intern("x");
    let y_sym = interner.intern("y");
    let fld_sym = interner.intern("field_a");
    let mth_sym = interner.intern("compute");
    let fn_sym = interner.intern("all_forms");

    let mut arena = AstArena::new();
    let int_ty = arena.alloc_type(Type::Name(vec![int_sym]), sp);

    // Literals: Int, Float, Rat, String, Atom, Bool, Unit (fallback), and OOB ExprId.
    let e_int = arena.alloc_expr(Expr::Int(interner.intern("7")), sp);
    let e_flt = arena.alloc_expr(Expr::Float(interner.intern("3.5")), sp);
    let e_rat = arena.alloc_expr(Expr::Rat(interner.intern("1/3")), sp);
    let e_str = arena.alloc_expr(Expr::String(interner.intern("hi")), sp);
    let e_atom = arena.alloc_expr(Expr::Atom(interner.intern("ok")), sp);
    let e_bool_t = arena.alloc_expr(Expr::Bool(true), sp);
    let e_bool_f = arena.alloc_expr(Expr::Bool(false), sp);
    let e_unit = arena.alloc_expr(Expr::Display(DisplayExpr::Empty), sp);
    let e_oob = ExprId(9_999);

    // Unary, Binary, Tuple, Array, Field, SafeField, Index, Call, MethodCall, If.
    let e_neg = arena.alloc_expr(
        Expr::Unary {
            op: UnaryOp::Neg,
            operand: e_int,
        },
        sp,
    );
    let e_bin = arena.alloc_expr(
        Expr::Binary {
            op: BinOp::Mul,
            lhs: e_neg,
            rhs: e_flt,
        },
        sp,
    );
    let e_tup = arena.alloc_expr(
        Expr::Tuple(vec![
            e_rat, e_str, e_atom, e_bool_t, e_bool_f, e_unit, e_oob,
        ]),
        sp,
    );
    let e_arr = arena.alloc_expr(Expr::Array(vec![e_int, e_bin]), sp);
    let e_fld = arena.alloc_expr(
        Expr::Field {
            receiver: e_tup,
            field: fld_sym,
        },
        sp,
    );
    let e_sfld = arena.alloc_expr(
        Expr::SafeField {
            receiver: e_arr,
            field: fld_sym,
        },
        sp,
    );
    let e_idx = arena.alloc_expr(
        Expr::Index {
            receiver: e_sfld,
            index: e_int,
        },
        sp,
    );
    let e_call = arena.alloc_expr(
        Expr::Call {
            callee: e_fld,
            args: vec![
                CallArg {
                    label: None,
                    value: Some(e_idx),
                    span: sp,
                },
                CallArg {
                    label: None,
                    value: None,
                    span: sp,
                },
            ],
        },
        sp,
    );
    let e_mcall = arena.alloc_expr(
        Expr::MethodCall {
            receiver: e_call,
            method: mth_sym,
            args: vec![
                CallArg {
                    label: Some(x_sym),
                    value: Some(e_int),
                    span: sp,
                },
                CallArg {
                    label: Some(y_sym),
                    value: None,
                    span: sp,
                },
            ],
        },
        sp,
    );
    let e_if_else = arena.alloc_expr(
        Expr::If {
            cond: e_bool_t,
            then_branch: e_mcall,
            else_branch: Some(e_int),
        },
        sp,
    );
    let e_if_no_else = arena.alloc_expr(
        Expr::If {
            cond: e_bool_f,
            then_branch: e_int,
            else_branch: None,
        },
        sp,
    );

    // Statements: Bind (typed + named + wild), Bind (wild-only), Expr, While, Until, Return, Break, fallback.
    let s_bind_named = arena.alloc_stmt(
        Stmt::Bind {
            local: true,
            targets: vec![BindTarget::Name(x_sym), BindTarget::Wild],
            ty: Some(int_ty),
            value: e_if_else,
        },
        sp,
    );
    let s_bind_wild = arena.alloc_stmt(
        Stmt::Bind {
            local: false,
            targets: vec![BindTarget::Wild],
            ty: None,
            value: e_if_no_else,
        },
        sp,
    );
    let s_expr = arena.alloc_stmt(Stmt::Expr(e_int), sp);
    let s_while = arena.alloc_stmt(Stmt::While(e_bool_t), sp);
    let s_until = arena.alloc_stmt(Stmt::Until(e_bool_f), sp);
    let e_x = arena.alloc_expr(Expr::Name(x_sym), sp);
    let s_ret = arena.alloc_stmt(Stmt::Return(vec![e_x]), sp);
    let s_brk = arena.alloc_stmt(Stmt::Break, sp);
    let s_oob = StmtId(9_999);

    let blk = arena.alloc_expr(
        Expr::Block {
            stmts: vec![
                s_bind_named,
                s_bind_wild,
                s_expr,
                s_while,
                s_until,
                s_ret,
                s_brk,
                s_oob,
            ],
            tail: Some(e_x),
        },
        sp,
    );
    let decl = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: fn_sym,
            params: Vec::new(),
            ret_ty: Some(int_ty),
            body: blk,
            tests: Vec::new(),
        },
        sp,
    );
    let h1 = alpha_hash_ast_decl_iter(&arena, decl, &interner);

    // Parsed surface module check: method + bind + type alias + block with statements.
    let mut p_interner = Interner::new();
    let parsed = parse_module_with_mode(
        FileId(0),
        "type Alias = int;\nC: int = 10;\nmain(n: int) -> int = { local t: int = n + 1; t };\n",
        &mut p_interner,
        SyntaxMode::Legacy,
    );
    assert!(parsed.top_decls.len() >= 3);
    let h_parsed = alpha_hash_ast_decl_iter(&parsed.arena, parsed.top_decls[2], &p_interner);
    assert_ne!(h1, h_parsed);
}

#[test]
fn alpha_hash_distinguishes_if_else_and_block_tail_arity() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_sym = interner.intern("f");
    let mut arena = AstArena::new();
    let c = arena.alloc_expr(Expr::Bool(true), sp);
    let a = arena.alloc_expr(Expr::Int(interner.intern("1")), sp);
    let b = arena.alloc_expr(Expr::Int(interner.intern("2")), sp);

    // Block { stmts: [Expr(If(c, a, None))], tail: Some(b) }
    let if_no_else = arena.alloc_expr(
        Expr::If {
            cond: c,
            then_branch: a,
            else_branch: None,
        },
        sp,
    );
    let stmt_no_else = arena.alloc_stmt(Stmt::Expr(if_no_else), sp);
    let blk_tail = arena.alloc_expr(
        Expr::Block {
            stmts: vec![stmt_no_else],
            tail: Some(b),
        },
        sp,
    );

    // Block { stmts: [Expr(If(c, a, Some(b)))], tail: None }
    let if_with_else = arena.alloc_expr(
        Expr::If {
            cond: c,
            then_branch: a,
            else_branch: Some(b),
        },
        sp,
    );
    let stmt_with_else = arena.alloc_stmt(Stmt::Expr(if_with_else), sp);
    let blk_no_tail = arena.alloc_expr(
        Expr::Block {
            stmts: vec![stmt_with_else],
            tail: None,
        },
        sp,
    );

    let d1 = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: f_sym,
            params: Vec::new(),
            ret_ty: None,
            body: blk_tail,
            tests: Vec::new(),
        },
        sp,
    );
    let d2 = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: f_sym,
            params: Vec::new(),
            ret_ty: None,
            body: blk_no_tail,
            tests: Vec::new(),
        },
        sp,
    );
    assert_ne!(
        alpha_hash_ast_decl_iter(&arena, d1, &interner),
        alpha_hash_ast_decl_iter(&arena, d2, &interner),
        "If without else + Block tail must not collide with If with else + Block without tail"
    );
}
