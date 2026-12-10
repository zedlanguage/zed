//! Strictly iterative AST expression -> [`HandleFlowOp`] lowering for
//! `@foreign` linear `mustConsume` handle flow auditing (`R7-03a/c-layout`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, CallArg, Decl, Expr, ExprId, Pat, Stmt, StmtId};

use super::handles::HandleFlowOp;
use super::wire_handles::{HandleContractTable, unwrap_annots};

enum FlowWork {
    Enter {
        eid: ExprId,
        bind: Option<SymId>,
        handled: Vec<SymId>,
    },
    StartThen {
        then_expr: ExprId,
        else_expr: Option<ExprId>,
        handled: Vec<SymId>,
        span: Span,
    },
    StartElse {
        saved_bindings: FastHashMap<SymId, u32>,
        else_expr: Option<ExprId>,
        handled: Vec<SymId>,
        span: Span,
    },
    FinishIf {
        span: Span,
    },
}

pub(super) fn build_expr_handle_flow(
    ast: &AstArena,
    root: ExprId,
    table: &HandleContractTable,
) -> Vec<HandleFlowOp> {
    let mut next_id = 1u32;
    let mut bindings: FastHashMap<SymId, u32> = FastHashMap::default();
    let mut op_stacks: Vec<Vec<HandleFlowOp>> = vec![Vec::new()];
    let mut work = vec![FlowWork::Enter {
        eid: root,
        bind: None,
        handled: Vec::new(),
    }];

    while let Some(step) = work.pop() {
        match step {
            FlowWork::Enter { eid, bind, handled } => step_enter_flow(
                ast,
                table,
                eid,
                bind,
                handled,
                &mut next_id,
                &mut bindings,
                op_stacks.last_mut(),
                &mut work,
            ),
            FlowWork::StartThen {
                then_expr,
                else_expr,
                handled,
                span,
            } => {
                op_stacks.push(Vec::new());
                work.push(FlowWork::StartElse {
                    saved_bindings: bindings.clone(),
                    else_expr,
                    handled: handled.clone(),
                    span,
                });
                work.push(FlowWork::Enter {
                    eid: then_expr,
                    bind: None,
                    handled,
                });
            }
            FlowWork::StartElse {
                saved_bindings,
                else_expr,
                handled,
                span,
            } => {
                bindings = saved_bindings;
                op_stacks.push(Vec::new());
                work.push(FlowWork::FinishIf { span });
                if let Some(eb) = else_expr {
                    work.push(FlowWork::Enter {
                        eid: eb,
                        bind: None,
                        handled,
                    });
                }
            }
            FlowWork::FinishIf { span } => finish_if_flow(&mut op_stacks, span),
        }
    }
    op_stacks.pop().unwrap_or_default()
}

fn finish_if_flow(op_stacks: &mut Vec<Vec<HandleFlowOp>>, span: Span) {
    let else_ops = op_stacks.pop().unwrap_or_default();
    let then_ops = op_stacks.pop().unwrap_or_default();
    if let Some(parent) = op_stacks.last_mut() {
        parent.push(HandleFlowOp::Branch {
            then_ops,
            else_ops,
            span,
        });
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative flow step updates handle counter, scope bindings, active op buffer, and worklist"
)]
fn step_enter_flow(
    ast: &AstArena,
    table: &HandleContractTable,
    eid: ExprId,
    bind: Option<SymId>,
    handled: Vec<SymId>,
    next_id: &mut u32,
    bindings: &mut FastHashMap<SymId, u32>,
    ops: Option<&mut Vec<HandleFlowOp>>,
    work: &mut Vec<FlowWork>,
) {
    let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let Some(expr) = ast.expr(eid) else { return };
    match expr {
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                work.push(FlowWork::Enter {
                    eid: *t,
                    bind,
                    handled: handled.clone(),
                });
            }
            for &sid in stmts.iter().rev() {
                push_stmt_work(ast, sid, &handled, work);
            }
        }
        Expr::Else { expr: inner, arms } => {
            let mut h = handled;
            for arm in arms {
                if let Some(Pat::Atom { name, .. }) = arm.pat.and_then(|p| ast.pat(p)) {
                    h.push(*name);
                }
            }
            work.push(FlowWork::Enter {
                eid: *inner,
                bind,
                handled: h,
            });
        }
        Expr::Call { callee, args } => {
            if let Some(out) = ops {
                emit_call_ops(
                    ast, table, *callee, args, bind, &handled, span, next_id, bindings, out,
                );
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.push(FlowWork::StartThen {
                then_expr: *then_branch,
                else_expr: *else_branch,
                handled: handled.clone(),
                span,
            });
            work.push(FlowWork::Enter {
                eid: *cond,
                bind: None,
                handled,
            });
        }
        _ => push_nested_expr_work(expr, bind, handled, work),
    }
}

fn push_nested_expr_work(
    expr: &Expr,
    bind: Option<SymId>,
    handled: Vec<SymId>,
    work: &mut Vec<FlowWork>,
) {
    match expr {
        Expr::Annotated { expr: inner, .. } => work.push(FlowWork::Enter {
            eid: *inner,
            bind,
            handled,
        }),
        Expr::Binary { lhs, rhs, .. } => {
            work.push(FlowWork::Enter {
                eid: *rhs,
                bind: None,
                handled: handled.clone(),
            });
            work.push(FlowWork::Enter {
                eid: *lhs,
                bind: None,
                handled,
            });
        }
        Expr::Unary { operand, .. } => work.push(FlowWork::Enter {
            eid: *operand,
            bind: None,
            handled,
        }),
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "call op emitter tracks callee, args, binder, handled atoms, handle IDs, and output ops"
)]
fn emit_call_ops(
    ast: &AstArena,
    table: &HandleContractTable,
    callee: ExprId,
    args: &[CallArg],
    bind: Option<SymId>,
    handled: &[SymId],
    span: Span,
    next_id: &mut u32,
    bindings: &mut FastHashMap<SymId, u32>,
    ops: &mut Vec<HandleFlowOp>,
) {
    let Some(Expr::Name(fn_sym)) = ast.expr(callee) else {
        return;
    };
    let is_fin = table.finalizers.get(fn_sym).copied();
    for arg in args {
        let Some(val) = arg.value else { continue };
        if let Some(Expr::Name(arg_sym)) = ast.expr(val)
            && let Some(&hid) = bindings.get(arg_sym)
        {
            if let Some((_, unless)) = is_fin {
                if unless.is_some() {
                    ops.push(HandleFlowOp::ConsumeUnless {
                        handle_id: hid,
                        finalizer: *fn_sym,
                        handled_atoms: handled.to_vec(),
                        on_retained: Vec::new(),
                        span,
                    });
                } else {
                    ops.push(HandleFlowOp::Consume {
                        handle_id: hid,
                        finalizer: *fn_sym,
                        handled_atoms: handled.to_vec(),
                        span,
                    });
                }
            } else {
                ops.push(HandleFlowOp::Use {
                    handle_id: hid,
                    span,
                });
            }
        }
    }
    if let Some(&contract_idx) = table.acquirers.get(fn_sym) {
        let handle_id = *next_id;
        *next_id = next_id.saturating_add(1);
        if let Some(s) = bind {
            bindings.insert(s, handle_id);
        }
        ops.push(HandleFlowOp::Acquire {
            handle_id,
            contract_idx,
            span,
        });
    }
}

fn push_stmt_work(ast: &AstArena, sid: StmtId, handled: &[SymId], work: &mut Vec<FlowWork>) {
    match ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => {
            let bind = match targets.first() {
                Some(BindTarget::Name(s)) => Some(*s),
                _ => None,
            };
            work.push(FlowWork::Enter {
                eid: *value,
                bind,
                handled: handled.to_vec(),
            });
        }
        Some(Stmt::Expr(eid)) => work.push(FlowWork::Enter {
            eid: *eid,
            bind: None,
            handled: handled.to_vec(),
        }),
        Some(Stmt::Decl(did)) => {
            let (_, inner) = unwrap_annots(ast, *did);
            if let Some(Decl::Bind { targets, value, .. }) = ast.decl(inner) {
                let bind = match targets.first() {
                    Some(BindTarget::Name(s)) => Some(*s),
                    _ => None,
                };
                work.push(FlowWork::Enter {
                    eid: *value,
                    bind,
                    handled: handled.to_vec(),
                });
            }
        }
        _ => {}
    }
}

#[cfg(test)]
#[path = "wire_handles_flow_tests.rs"]
mod tests;
