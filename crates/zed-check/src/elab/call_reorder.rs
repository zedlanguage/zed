//! Strict written-order argument scattering helpers for indirect calls and
//! reordered built-in collection/scan calls (`R9-04c` Bucket `A7`).

#![forbid(unsafe_code)]

use zed_kernel::{Term, TermId};
use zed_span::Span;
use zed_zir::ValueId;

use crate::atom_bubble::AtomBubblePolicy;
use crate::elab::kernel_bridge::KernelLowerer;

/// Scatters ZIR `args` according to `arg_to_slot` (`written_idx -> formal_slot`).
#[must_use]
pub(crate) fn reorder_zir_vals(perm: Option<&[usize]>, args: Vec<ValueId>) -> Vec<ValueId> {
    let Some(arg_to_slot) = perm else {
        return args;
    };
    if arg_to_slot.len() != args.len() || args.is_empty() {
        return args;
    }
    let mut ordered = vec![args[0]; args.len()];
    for (&slot, val) in arg_to_slot.iter().zip(args) {
        if slot < ordered.len() {
            ordered[slot] = val;
        }
    }
    ordered
}

/// Scatters ZIR built-in method arguments (`args[1..]`) while keeping `args[0]`
/// (the receiver) at slot 0.
#[must_use]
pub(crate) fn reorder_zir_coll_args(
    perm: Option<&[usize]>,
    mut args: Vec<ValueId>,
) -> Vec<ValueId> {
    let Some(arg_to_slot) = perm else {
        return args;
    };
    if args.len() <= 1 || arg_to_slot.len() + 1 != args.len() {
        return args;
    }
    let tail = reorder_zir_vals(Some(arg_to_slot), args.split_off(1));
    args.extend(tail);
    args
}

/// Evaluates `args[1..]` in strict written order via `Term::Let` when `eid`
/// recorded a non-identity argument order, passes scattered `[recv, slot0, ...]`
/// to `emit`, and wraps the result in the written-order `Term::Let` chain.
pub(crate) fn emit_reordered_kcoll(
    ctx: &mut KernelLowerer<'_>,
    eid: zed_syntax::ast::ExprId,
    mut args: Vec<TermId>,
    span: Span,
    emit: impl FnOnce(&mut KernelLowerer<'_>, Vec<TermId>) -> TermId,
) -> TermId {
    let Some(arg_to_slot) = ctx
        .typed
        .indirect_call_arg_order(eid)
        .map(ToOwned::to_owned)
    else {
        return emit(ctx, args);
    };
    if args.len() <= 1 || arg_to_slot.len() + 1 != args.len() {
        return emit(ctx, args);
    }
    let tail = args.split_off(1);
    let mut lets = Vec::with_capacity(tail.len());
    let mut slots: Vec<Option<TermId>> = vec![None; tail.len()];
    for (&slot, term) in arg_to_slot.iter().zip(tail) {
        let fresh = ctx.fresh_sym();
        lets.push((fresh, term));
        if slot < slots.len() {
            slots[slot] = Some(ctx.arena.alloc_spanned(Term::Var(fresh), span));
        }
    }
    args.extend(slots.into_iter().flatten());
    let mut body = emit(ctx, args);
    for (name, value) in lets.into_iter().rev() {
        body = ctx
            .arena
            .alloc_spanned(Term::Let { name, value, body }, span);
    }
    body
}

/// Finalizes a `Prim::SeqRangeSummary` kernel call with optional carrier hint.
pub(crate) fn emit_krange_summary(
    ctx: &mut KernelLowerer<'_>,
    mut args: Vec<TermId>,
    carrier_hint: u8,
    span: Span,
) -> TermId {
    if args.len() == 2 {
        args.push(
            ctx.arena
                .alloc_spanned(Term::Lit(zed_kernel::Value::Unit), span),
        );
    }
    if carrier_hint != 0 {
        args.push(ctx.arena.alloc_spanned(
            Term::Lit(zed_kernel::Value::Int(zed_num::Int::from(carrier_hint))),
            span,
        ));
    }
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim: zed_kernel::Prim::SeqRangeSummary,
            args,
        },
        span,
    )
}

/// Finds the written argument index supplying formal `slot` under `perm`.
#[must_use]
pub(crate) fn written_index_for_slot(perm: Option<&[usize]>, slot: usize) -> usize {
    perm.and_then(|p| p.iter().position(|&s| s == slot))
        .unwrap_or(slot)
}

/// Maps formal-slot `bubbles` into written-argument order under `arg_to_slot`
/// so short-circuit failure-atom guards run in strict written order.
#[must_use]
pub(crate) fn reorder_bubbles_to_written(
    perm: Option<&[usize]>,
    bubbles: Option<&[AtomBubblePolicy]>,
) -> Option<Vec<AtomBubblePolicy>> {
    let (arg_to_slot, policies) = (perm?, bubbles?);
    if arg_to_slot.is_empty() || policies.is_empty() {
        return None;
    }
    Some(
        arg_to_slot
            .iter()
            .map(|&slot| {
                policies
                    .get(slot)
                    .cloned()
                    .unwrap_or(AtomBubblePolicy::None)
            })
            .collect(),
    )
}

/// Scatters written-order kernel `terms` into formal-slot order under `arg_to_slot`.
#[must_use]
pub(crate) fn reorder_kernel_terms(arg_to_slot: &[usize], terms: Vec<TermId>) -> Vec<TermId> {
    if arg_to_slot.len() != terms.len() || terms.is_empty() {
        return terms;
    }
    let mut ordered = vec![terms[0]; terms.len()];
    for (&slot, term) in arg_to_slot.iter().zip(terms) {
        if slot < ordered.len() {
            ordered[slot] = term;
        }
    }
    ordered
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reorder_helpers_guard_empty_and_mismatched_lengths() {
        let v0 = ValueId(1);
        let v1 = ValueId(2);
        assert_eq!(reorder_zir_vals(Some(&[0]), vec![v0, v1]), vec![v0, v1]);
        assert_eq!(reorder_zir_vals(Some(&[5, 0]), vec![v0, v1]), vec![v1, v0]);
        assert_eq!(reorder_zir_coll_args(Some(&[0]), vec![v0]), vec![v0]);
        assert_eq!(
            reorder_bubbles_to_written(Some(&[]), Some(&[AtomBubblePolicy::None])),
            None
        );
        let t0 = TermId(1);
        let t1 = TermId(2);
        assert_eq!(reorder_kernel_terms(&[0], vec![t0, t1]), vec![t0, t1]);
        assert_eq!(reorder_kernel_terms(&[5, 0], vec![t0, t1]), vec![t1, t0]);
        assert_eq!(written_index_for_slot(Some(&[1, 0]), 0), 1);
    }
}
