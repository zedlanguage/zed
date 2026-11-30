//! Iterative ZIR lowering for grouped functional `with` record updates (`R2-01`).

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, FieldUpdate};
use zed_types::TypeId;
use zed_zir::{EdgeFact, PrimOp, ValueId};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_ty::{lower_type_to_edge_fact, readonly_record_field_type};
use crate::record::WithNode;
use crate::record_ctor::build_with_tree;

struct WithFrame<'a> {
    cur_val: ValueId,
    cur_ty: Option<TypeId>,
    nodes: &'a [(SymId, WithNode)],
    next_idx: usize,
    parent_field: Option<SymId>,
}

pub(crate) fn finish_with(
    ctx: &mut ZirLowerer<'_>,
    base_expr: ExprId,
    updates: &[FieldUpdate],
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let rhs_vals = drain_vals(vals, updates.len());
    let base_val = pop_val(vals);
    let tree = build_with_tree(updates, ctx.interner).unwrap_or_default();
    let mut frames = vec![WithFrame {
        cur_val: base_val,
        cur_ty: ctx.typed.expr_type(base_expr),
        nodes: &tree,
        next_idx: 0,
        parent_field: None,
    }];

    let out_val = loop {
        let is_root = frames.len() == 1;
        let Some(top) = frames.last_mut() else {
            break base_val;
        };
        if top.next_idx < top.nodes.len() {
            let (fname, node) = &top.nodes[top.next_idx];
            top.next_idx += 1;
            let is_final_root = is_root && top.next_idx == top.nodes.len();
            if let Some(child) = step_with_node(
                ctx,
                top,
                (*fname, node),
                &rhs_vals,
                is_final_root,
                &fact,
                span,
            ) {
                frames.push(child);
            }
            continue;
        }
        let Some(done) = frames.pop() else {
            break base_val;
        };
        let Some(pfield) = done.parent_field else {
            break done.cur_val;
        };
        let is_final_root = frames.len() == 1 && frames[0].next_idx == frames[0].nodes.len();
        if let Some(parent) = frames.last_mut() {
            let step_fact = if is_final_root {
                fact.clone()
            } else {
                EdgeFact::unknown()
            };
            parent.cur_val = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::RecordWith(pfield),
                &[parent.cur_val, done.cur_val],
                step_fact,
                span,
            );
        }
    };

    vals.push(out_val);
    Ok(())
}

fn step_with_node<'a>(
    ctx: &mut ZirLowerer<'_>,
    top: &mut WithFrame<'a>,
    entry: (SymId, &'a WithNode),
    rhs_vals: &[ValueId],
    is_final_root: bool,
    fact: &EdgeFact,
    span: Span,
) -> Option<WithFrame<'a>> {
    let (fname, node) = entry;
    match node {
        WithNode::Leaf { val_idx, .. } => {
            let rhs_v = rhs_vals.get(*val_idx).copied().unwrap_or(ValueId(0));
            let step_fact = if is_final_root {
                fact.clone()
            } else {
                EdgeFact::unknown()
            };
            top.cur_val = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::RecordWith(fname),
                &[top.cur_val, rhs_v],
                step_fact,
                span,
            );
            None
        }
        WithNode::Branch { children, .. } => {
            let sub_ty = top
                .cur_ty
                .and_then(|t| readonly_record_field_type(&ctx.typed.arena, t, fname));
            let sub_fact = sub_ty.map_or_else(EdgeFact::unknown, |t| {
                lower_type_to_edge_fact(&ctx.typed.arena, t)
            });
            let sub_val = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::RecordGet(fname),
                &[top.cur_val],
                sub_fact,
                span,
            );
            Some(WithFrame {
                cur_val: sub_val,
                cur_ty: sub_ty,
                nodes: children,
                next_idx: 0,
                parent_field: Some(fname),
            })
        }
    }
}
