//! Direct and end-to-end unit tests for `ffi::wire_handles_flow` covering
//! every statement, expression, branch, punned arg, destructure, and error edge.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{
    Annot, AstArena, BinOp, BindTarget, CallArg, Decl, ElseArm, Expr, ExprId, Pat, Stmt, UnaryOp,
};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use super::build_expr_handle_flow;
use crate::ffi::handles::HandleFlowOp;
use crate::ffi::wire_handles::HandleContractTable;
use crate::ffi::{FfiTargetAbi, check_unit_ffi};

#[test]
fn wire_handles_flow_end_to_end_via_check_unit_ffi() {
    let src = r#"
@foreign("libc")
struct RawConn {}

@foreign("libc", "open_conn")
open_conn: () -> Ptr(RawConn)::mustConsume(by: [close_conn, try_close]) | #lost;

@foreign("libc", "use_conn")
use_conn: (Ptr(RawConn)) -> int | #lost;

@foreign("libc", "close_conn")
close_conn: (Ptr(RawConn)::consumes()) -> unit | #lost;

@foreign("libc", "try_close")
try_close: (Ptr(RawConn)::consumes(unless: #busy)) -> unit | #busy | #lost;

flow_branches(flag: bool) -> unit | #lost = {
    local h = @pure open_conn();
    local _n = -(use_conn(h) + 1);
    if flag then {
        close_conn(h)
    } else {
        try_close(h) else #busy -> close_conn(h)
    }
};

flow_no_else(flag: bool) -> unit | #lost = {
    local h = open_conn();
    if flag then close_conn(h);
    ()
};

main() -> int = 0;
"#;
    let mut syms = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut syms, SyntaxMode::Legacy);
    let report = check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &syms,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(!report.violations.is_empty());
}

#[test]
fn wire_handles_flow_direct_ast_corner_cases() {
    let mut syms = Interner::new();
    let acq = syms.intern("acq");
    let rel = syms.intern("rel");
    let rel_u = syms.intern("rel_u");
    let use_fn = syms.intern("use_fn");
    let busy = syms.intern("busy");
    let h_sym = syms.intern("h");
    let x_sym = syms.intern("x");
    let sp = Span::synthetic();

    let mut acquirers = FastHashMap::default();
    acquirers.insert(acq, 0usize);
    let mut finalizers = FastHashMap::default();
    finalizers.insert(rel, (0usize, None));
    finalizers.insert(rel_u, (0usize, Some(busy)));
    let table = HandleContractTable {
        contracts: Vec::new(),
        by_handle_name: FastHashMap::default(),
        acquirers,
        finalizers,
    };

    let mut ast = AstArena::new();
    // Invalid ExprId -> empty ops
    assert!(build_expr_handle_flow(&ast, ExprId(999), &table).is_empty());

    // Build calls: acq(), use_fn(h, h:), (true)(), rel_u(h), rel(h)
    let acq_callee = ast.alloc_expr(Expr::Name(acq), sp);
    let acq_call = ast.alloc_expr(
        Expr::Call {
            callee: acq_callee,
            args: Vec::new(),
        },
        sp,
    );
    let h_ref = ast.alloc_expr(Expr::Name(h_sym), sp);
    let use_callee = ast.alloc_expr(Expr::Name(use_fn), sp);
    let use_call = ast.alloc_expr(
        Expr::Call {
            callee: use_callee,
            args: vec![
                CallArg {
                    label: None,
                    value: Some(h_ref),
                    span: sp,
                },
                CallArg {
                    label: Some(h_sym),
                    value: None,
                    span: sp,
                },
            ],
        },
        sp,
    );
    let non_name_callee = ast.alloc_expr(Expr::Bool(true), sp);
    let dyn_call = ast.alloc_expr(
        Expr::Call {
            callee: non_name_callee,
            args: Vec::new(),
        },
        sp,
    );
    let rel_u_callee = ast.alloc_expr(Expr::Name(rel_u), sp);
    let rel_u_call = ast.alloc_expr(
        Expr::Call {
            callee: rel_u_callee,
            args: vec![CallArg {
                label: None,
                value: Some(h_ref),
                span: sp,
            }],
        },
        sp,
    );
    let rel_callee = ast.alloc_expr(Expr::Name(rel), sp);
    let rel_call = ast.alloc_expr(
        Expr::Call {
            callee: rel_callee,
            args: vec![CallArg {
                label: None,
                value: Some(h_ref),
                span: sp,
            }],
        },
        sp,
    );

    // Stmts exercising:
    // 1. Stmt::Bind with non-Name target (empty targets)
    // 2. Stmt::Decl(Decl::Bind) with Name target (binds h)
    // 3. Stmt::Decl(Decl::Bind) with non-Name target (empty targets)
    // 4. Stmt::Decl(Decl::Struct) (non-Bind decl)
    // 5. Stmt::Expr(use_call), Stmt::Expr(dyn_call), Stmt::Expr(rel_u_call)
    // 6. Stmt::Break (wildcard `_ => {}` arm in push_stmt_work)
    let s_bind_non_name = ast.alloc_stmt(
        Stmt::Bind {
            local: false,
            targets: vec![BindTarget::Wild],
            ty: None,
            value: acq_call,
        },
        sp,
    );
    let d_bind_h = ast.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Name(h_sym)],
            ty: None,
            value: acq_call,
        },
        sp,
    );
    let s_decl_bind_h = ast.alloc_stmt(Stmt::Decl(d_bind_h), sp);
    let d_bind_non_name = ast.alloc_decl(
        Decl::Bind {
            local: false,
            targets: vec![BindTarget::Wild],
            ty: None,
            value: acq_call,
        },
        sp,
    );
    let s_decl_bind_non_name = ast.alloc_stmt(Stmt::Decl(d_bind_non_name), sp);
    let d_struct = ast.alloc_decl(
        Decl::Struct {
            local: false,
            name: x_sym,
            type_params: Vec::new(),
            fields: Vec::new(),
        },
        sp,
    );
    let s_decl_struct = ast.alloc_stmt(Stmt::Decl(d_struct), sp);
    let s_use = ast.alloc_stmt(Stmt::Expr(use_call), sp);
    let s_dyn = ast.alloc_stmt(Stmt::Expr(dyn_call), sp);
    let busy_pat = ast.alloc_pat(
        Pat::Atom {
            name: busy,
            fields: Vec::new(),
            positional: Vec::new(),
        },
        sp,
    );
    let else_rel_u = ast.alloc_expr(
        Expr::Else {
            expr: rel_u_call,
            arms: vec![ElseArm {
                pat: Some(busy_pat),
                body: rel_call,
                span: sp,
            }],
        },
        sp,
    );
    let ann_use = ast.alloc_expr(
        Expr::Annotated {
            annots: vec![Annot {
                name: x_sym,
                args: Vec::new(),
                has_parens: false,
                span: sp,
            }],
            expr: use_call,
        },
        sp,
    );
    let bin_expr = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: ann_use,
            rhs: non_name_callee,
        },
        sp,
    );
    let unary_expr = ast.alloc_expr(
        Expr::Unary {
            op: UnaryOp::Neg,
            operand: bin_expr,
        },
        sp,
    );
    let if_both = ast.alloc_expr(
        Expr::If {
            cond: unary_expr,
            then_branch: rel_call,
            else_branch: Some(else_rel_u),
        },
        sp,
    );
    let if_no_else = ast.alloc_expr(
        Expr::If {
            cond: non_name_callee,
            then_branch: rel_call,
            else_branch: None,
        },
        sp,
    );
    let s_if_no_else = ast.alloc_stmt(Stmt::Expr(if_no_else), sp);
    let s_other = ast.alloc_stmt(Stmt::Break, sp);

    let root = ast.alloc_expr(
        Expr::Block {
            stmts: vec![
                s_bind_non_name,
                s_decl_bind_h,
                s_decl_bind_non_name,
                s_decl_struct,
                s_use,
                s_dyn,
                s_if_no_else,
                s_other,
            ],
            tail: Some(if_both),
        },
        sp,
    );
    let ops = build_expr_handle_flow(&ast, root, &table);
    assert!(
        ops.iter()
            .any(|o| matches!(o, HandleFlowOp::Acquire { .. }))
    );
    assert!(ops.iter().any(|o| matches!(o, HandleFlowOp::Use { .. })));
    assert!(ops.iter().any(|o| matches!(o, HandleFlowOp::Branch { .. })));
}
