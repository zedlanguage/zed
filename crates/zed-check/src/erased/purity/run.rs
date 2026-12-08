//! Iterative driver, left-to-right sibling-field struct-default scanner, and
//! lexical struct-literal resolution for [`super::PurityScanner`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_syntax::ast::{Decl, DeclId, DisplayExpr, Expr, ExprId, Type, TypeId};

use super::super::type_scope::TypeTarget;
use super::scan::{push_fn_scan_tasks, step_scan_expr, step_scan_pat, step_scan_stmt};
use super::{ActiveFrame, OwnerRef, PurityScanner, ScanTask};

/// Scans own defaults of a top-level struct, binding flattened earlier sibling
/// fields left-to-right into `local_depth` before scanning subsequent defaults.
pub(super) fn scan_struct_defaults(
    scanner: &mut PurityScanner<'_>,
    struct_decl: DeclId,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    let Some(flat) = scanner.struct_flat_fields.get(&struct_decl) else {
        return;
    };
    scanner.enter_scope();
    for ff in flat {
        if !ff.from_import
            && let Some(def_expr) = ff.default
        {
            stack.clear();
            stack.push(ScanTask::CheckStructLit(ff.ty, def_expr));
            stack.push(ScanTask::Expr(def_expr));
            scanner.frames.clear();
            scanner.frames.push(ActiveFrame {
                owners: vec![OwnerRef::StructDefault(struct_decl, ff.name)],
                bind_depth: scanner.scope_depth,
                ret_ty: None,
            });
            run_scan(scanner, stack, kids);
            scanner.frames.clear();
        }
        scanner.bind_local(ff.name);
    }
    scanner.pop_scope();
}

pub(super) fn run_scan(
    scanner: &mut PurityScanner<'_>,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    while let Some(task) = stack.pop() {
        match task {
            ScanTask::EnterScope => scanner.enter_scope(),
            ScanTask::PopScope => scanner.pop_scope(),
            ScanTask::PushStructDefaultFrame(decl_id, fname) => {
                scanner.frames.push(ActiveFrame {
                    owners: vec![OwnerRef::StructDefault(decl_id, fname)],
                    bind_depth: scanner.scope_depth,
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
            ScanTask::CheckStructLit(ty, eid) => record_struct_record_lit(scanner, ty, eid),
        }
    }
}

pub(super) fn step_scan_nested_struct_or_fn(
    scanner: &mut PurityScanner<'_>,
    cur: DeclId,
    stack: &mut Vec<ScanTask>,
) {
    match scanner.ast.decl(cur) {
        Some(Decl::Struct { name, .. }) => {
            scanner.bind_struct(*name, cur);
            if let Some(flat) = scanner.struct_flat_fields.get(&cur) {
                stack.push(ScanTask::PopScope);
                for ff in flat.iter().rev() {
                    stack.push(ScanTask::BindLocal(ff.name));
                    if !ff.from_import
                        && let Some(def_expr) = ff.default
                    {
                        stack.push(ScanTask::PopFrame);
                        stack.push(ScanTask::CheckStructLit(ff.ty, def_expr));
                        stack.push(ScanTask::Expr(def_expr));
                        stack.push(ScanTask::PushStructDefaultFrame(cur, ff.name));
                    }
                }
                stack.push(ScanTask::EnterScope);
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

fn resolve_struct_type(scanner: &PurityScanner<'_>, mut tid: TypeId) -> Option<DeclId> {
    let mut visited: FastHashSet<DeclId> = FastHashSet::default();
    let mut owner: Option<DeclId> = None;
    loop {
        let sym = match scanner.ast.ty(tid)? {
            Type::Name(path) | Type::Apply { path, .. } => *path.last()?,
            _ => return None,
        };
        let target = match owner {
            Some(owner_did) => scanner.type_table.resolve_ref(owner_did, sym),
            None => scanner.type_scope.get(sym),
        }?;
        match target {
            TypeTarget::Struct(did) => {
                return scanner
                    .struct_default_fields
                    .contains_key(&did)
                    .then_some(did);
            }
            TypeTarget::Alias(alias_did) => {
                if !visited.insert(alias_did) {
                    return None;
                }
                tid = *scanner.type_table.alias_rhs.get(&alias_did)?;
                owner = Some(alias_did);
            }
        }
    }
}

fn record_struct_record_lit(scanner: &mut PurityScanner<'_>, ty: TypeId, value: ExprId) {
    let Some(struct_decl) = resolve_struct_type(scanner, ty) else {
        return;
    };
    let empty = FastHashSet::default();
    let mut pending = vec![value];
    while let Some(cur) = pending.pop() {
        match scanner.ast.expr(cur) {
            Some(Expr::Record(fields)) => {
                let supplied: FastHashSet<SymId> = fields.iter().map(|f| f.name).collect();
                scanner.record_omitted_struct_defaults(struct_decl, &supplied);
            }
            Some(Expr::Display(DisplayExpr::Empty)) => {
                scanner.record_omitted_struct_defaults(struct_decl, &empty);
            }
            Some(Expr::Block { stmts, tail }) => {
                if let Some(t) = tail {
                    pending.push(*t);
                } else if stmts.is_empty() {
                    scanner.record_omitted_struct_defaults(struct_decl, &empty);
                }
            }
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                pending.push(*then_branch);
                if let Some(el) = else_branch {
                    pending.push(*el);
                }
            }
            Some(Expr::Match { arms, .. }) => {
                for arm in arms {
                    pending.push(arm.body);
                }
            }
            Some(Expr::Else { expr, arms }) => {
                pending.push(*expr);
                for arm in arms {
                    pending.push(arm.body);
                }
            }
            Some(
                Expr::Annotated { expr, .. }
                | Expr::WithFacet { base: expr, .. }
                | Expr::Without { base: expr, .. },
            ) => pending.push(*expr),
            _ => {}
        }
    }
}
