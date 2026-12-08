//! Iterative driver and struct-default scanner for [`super::PurityScanner`].

#![forbid(unsafe_code)]

use zed_syntax::ast::{Decl, DeclId, Expr, ExprId, StructField};

use super::scan::{push_fn_scan_tasks, step_scan_expr, step_scan_pat, step_scan_stmt};
use super::{ActiveFrame, OwnerRef, PurityScanner, ScanTask};

pub(super) fn scan_struct_defaults(
    scanner: &mut PurityScanner<'_>,
    struct_decl: DeclId,
    fields: &[StructField],
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    for f in fields {
        if let StructField::Typed {
            name: fname,
            ty,
            default: Some(def_expr),
            ..
        } = f
        {
            stack.clear();
            stack.push(ScanTask::CheckStructLit(*ty, *def_expr));
            stack.push(ScanTask::Expr(*def_expr));
            scanner.frames.clear();
            scanner.frames.push(ActiveFrame {
                owners: vec![OwnerRef::StructDefault(struct_decl, *fname)],
                bind_depth: 0,
                ret_ty: None,
            });
            run_scan(scanner, stack, kids);
            scanner.frames.clear();
        }
    }
}

pub(super) fn run_scan(
    scanner: &mut PurityScanner<'_>,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    while let Some(task) = stack.pop() {
        match task {
            ScanTask::EnterScope => scanner.enter_scope(),
            ScanTask::EnterBlockScope(eid) => {
                scanner.enter_scope();
                if let Some(Expr::Block { stmts, .. }) = scanner.ast.expr(eid) {
                    scanner.struct_scope.bind_block_structs(scanner.ast, stmts);
                }
            }
            ScanTask::PopScope => scanner.pop_scope(),
            ScanTask::PushStructDefaultFrame(decl_id, fname) => {
                let d = scanner.scope_depth;
                scanner.frames.push(ActiveFrame {
                    owners: vec![OwnerRef::StructDefault(decl_id, fname)],
                    bind_depth: d,
                    ret_ty: None,
                });
            }
            ScanTask::PopFrame => {
                scanner.frames.pop();
            }
            ScanTask::BindLocal(sym) => scanner.bind_local(sym),
            ScanTask::Pat(pid) => step_scan_pat(scanner, pid, stack),
            ScanTask::Stmt(sid) => step_scan_stmt(scanner, sid, stack, kids),
            ScanTask::Expr(eid) => step_scan_expr(scanner, eid, stack, kids),
            ScanTask::CheckStructLit(ty, eid) => scanner.record_struct_record_lit(ty, eid),
        }
    }
}

pub(super) fn step_scan_nested_struct_or_fn(
    scanner: &mut PurityScanner<'_>,
    cur: DeclId,
    stack: &mut Vec<ScanTask>,
) {
    match scanner.ast.decl(cur) {
        Some(Decl::Struct { fields, .. }) => {
            for f in fields.iter().rev() {
                if let StructField::Typed {
                    name: fname,
                    ty,
                    default: Some(def_expr),
                    ..
                } = f
                {
                    stack.push(ScanTask::PopFrame);
                    stack.push(ScanTask::CheckStructLit(*ty, *def_expr));
                    stack.push(ScanTask::Expr(*def_expr));
                    stack.push(ScanTask::PushStructDefaultFrame(cur, *fname));
                }
            }
        }
        Some(
            Decl::Function {
                name,
                params,
                ret_ty,
                body,
                ..
            }
            | Decl::Method {
                name,
                params,
                ret_ty,
                body,
                ..
            },
        ) => {
            let next_depth = scanner.scope_depth + 1;
            scanner.bind_local(*name);
            scanner.frames.push(ActiveFrame {
                owners: vec![OwnerRef::NestedDecl(cur)],
                bind_depth: next_depth,
                ret_ty: *ret_ty,
            });
            stack.push(ScanTask::PopFrame);
            push_fn_scan_tasks(stack, params, *ret_ty, *body);
        }
        _ => {}
    }
}
