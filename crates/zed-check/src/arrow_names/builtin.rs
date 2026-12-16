//! Named/mixed argument validation and reordering for built-in collection,
//! order, and scan methods (`R9-04c` `A7`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};

use crate::arrow_names::slots::{SlotAssignError, emit_slot_error_diag};
use crate::calls::ResolvedCallArg;
use crate::env::TypeEnv;

/// Canonical named parameter lists (excluding receiver at slot 0) for built-in
/// collection, scan, and order methods that support labeled arguments.
fn builtin_method_param_names(method: &str, arg_count: usize) -> Option<&'static [&'static str]> {
    match (method, arg_count) {
        ("push" | "insert" | "contains", 1) => Some(&["value"]),
        ("get", 1) => Some(&["index"]),
        ("remove", 1) => Some(&["key"]),
        ("set", 2) => Some(&["index", "value"]),
        ("slice", 2) => Some(&["start", "end"]),
        ("map" | "filter", 1) => Some(&["f"]),
        ("fold" | "foldl" | "foldr" | "scan", 2) => Some(&["init", "f"]),
        ("reduce", 2) => Some(&["op", "init"]),
        ("topK" | "bottomK", 2) => Some(&["k", "by"]),
        ("concat" | "union" | "intersect" | "diff", 1) => Some(&["other"]),
        _ => None,
    }
}

fn label_matches_param(method: &str, param: &str, label: &str) -> bool {
    if label == param {
        return true;
    }
    matches!(
        (method, param, label),
        ("set" | "get", "index", "key") | ("contains", "value", "key") | ("remove", "key", "value")
    )
}

/// Validates and reorders labeled arguments for built-in methods (`args[0]` is
/// the receiver). Returns `Ok(None)` when no labels were supplied (fast path),
/// `Ok(Some(reordered))` when labeled args were validated/reordered, or `Err(())`
/// after emitting `E_UNKNOWN_ARG` / `E_DUPLICATE_ARG`.
pub(crate) fn validate_and_reorder_builtin_method_args(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    call_id: ExprId,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Result<Option<Vec<ResolvedCallArg>>, ()> {
    if args.len() <= 1 || args[1..].iter().all(|a| a.label.is_none()) {
        return Ok(None);
    }
    let mname = interner.resolve(method).unwrap_or("");
    let explicit = &args[1..];
    if explicit.len() == 1
        && let Some(Expr::MethodCall { args: ast_args, .. }) = ast.expr(call_id)
        && ast_args.first().is_some_and(|a| a.value.is_none())
    {
        // Single-argument punned variable on a built-in method (e.g. `xs.map(cb:)`).
        return Ok(None);
    }
    let Some(param_strs) = builtin_method_param_names(mname, explicit.len()) else {
        return Ok(None);
    };
    let mut slots: Vec<Option<usize>> = vec![None; param_strs.len()];
    let mut idx = 0usize;
    while idx < explicit.len() && explicit[idx].label.is_none() {
        slots[idx] = Some(idx);
        idx += 1;
    }
    for (arg_idx, arg) in explicit.iter().enumerate().skip(idx) {
        let Some(lbl) = arg.label else {
            return Err(());
        };
        let lname = interner.resolve(lbl).unwrap_or("");
        let Some(slot) = param_strs
            .iter()
            .position(|&p| label_matches_param(mname, p, lname))
        else {
            let err = SlotAssignError::UnknownArg {
                label: lbl,
                span: arg.span,
                unnamed_callee: false,
            };
            emit_slot_error_diag(env, interner, method, None, false, &err, span);
            return Err(());
        };
        if let Some(prev) = slots[slot] {
            let err = SlotAssignError::DuplicateArg {
                slot,
                label: Some(lbl),
                first_span: explicit[prev].span,
                dup_span: arg.span,
            };
            emit_slot_error_diag(env, interner, method, None, false, &err, span);
            return Err(());
        }
        slots[slot] = Some(arg_idx);
    }
    let mut reordered = Vec::with_capacity(args.len());
    reordered.push(args[0]);
    let mut needs_reorder = false;
    let mut arg_to_slot = vec![0usize; explicit.len()];
    for (slot, opt_idx) in slots.into_iter().enumerate() {
        let arg_idx = opt_idx.unwrap_or(slot);
        if arg_idx != slot {
            needs_reorder = true;
        }
        arg_to_slot[arg_idx] = slot;
        let mut a = explicit[arg_idx];
        a.label = None;
        reordered.push(a);
    }
    if needs_reorder {
        env.arrow_shapes
            .indirect_call_arg_order
            .insert(call_id, arg_to_slot);
    }
    Ok(Some(reordered))
}
