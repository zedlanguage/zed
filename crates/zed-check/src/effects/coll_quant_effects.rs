//! `@cryptosafe` full-scan marking and backward demand-cone effect checking
//! (`E_PAR_BOOL_WRITES_EXTERNAL` / `E_PAR_BOOL_ORDER_DEPENDENT_READ` + `@sequential`
//! opt-in) for collection quantifiers (`any`, `all`, `none`), `Array`/`Bytes`
//! membership (`in` / `not in` / `contains`), and parallel reductions
//! (`>< (&&&)` / `>< (|||)`) (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_resolve::{Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BinOp, Expr, ExprId, ParBoolOp};

use crate::coll_ops::{CollQuantKind, CollectionOp};
use crate::env::TypeEnv;

use super::cryptosafe::CryptoScan;
use super::cryptosafe::expr_secret_mask;
use super::par_bool_diag::{
    EffectSiteKind, OperandEffectTrace, emit_cryptosafe_full_scan_note, emit_par_bool_effect_error,
};

/// Marks `@cryptosafe` collection quantifiers, `in`/`not in`/`contains`, and
/// `>< (&&&)`/`>< (|||)` expressions that touch secret operands as `full_scan`.
pub(super) fn quant_full_scans(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    scan: &CryptoScan,
    memo: &mut DenseMap<u32, u64>,
    full_scan: &mut FastHashSet<ExprId>,
) {
    for (&eid, &cs_mask) in &scan.cryptosafe_exprs {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        let mut children = [None; 3];
        let count = match expr {
            Expr::MethodCall { receiver, args, .. } => {
                children[0] = Some(*receiver);
                if let Some(a0) = args.first().and_then(|a| a.value) {
                    children[1] = Some(a0);
                    2
                } else {
                    1
                }
            }
            Expr::Field { receiver, .. } => {
                children[0] = Some(*receiver);
                1
            }
            Expr::Binary {
                op: BinOp::In | BinOp::NotIn | BinOp::Reduce,
                lhs,
                rhs,
            } => {
                children[0] = Some(*lhs);
                children[1] = Some(*rhs);
                2
            }
            _ => 0,
        };
        if count == 0 {
            continue;
        }
        let touches_secret = children[..count]
            .iter()
            .flatten()
            .any(|&c| (expr_secret_mask(ast, resolved, scan, c, memo) & cs_mask) != 0);
        if touches_secret {
            full_scan.insert(eid);
        }
    }
}

/// Checks parallel collection quantifiers (`any`, `all`, `none`) for external writes
/// or order-dependent external reads unless opted out via `@sequential`, and emits
/// `N_CRYPTOSAFE_PAR_BOOL_FULL_SCAN` notes for secret-dependent quantifiers.
pub(super) fn check_coll_quant_effects(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    source: Option<&str>,
) {
    let seq_annotated = collect_sequential_exprs(ast, interner);
    let ops = collect_quant_ops(env);

    for (eid, op) in ops {
        let par_op = match op {
            CollectionOp::CollQuant {
                kind: CollQuantKind::All,
                ..
            } => ParBoolOp::And,
            _ => ParBoolOp::Or,
        };
        if env.effects.is_cryptosafe_full_scan_par_bool(eid) {
            let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            emit_cryptosafe_full_scan_note(env, span, par_op);
        }
        let CollectionOp::CollQuant { arity, .. } = op else {
            continue;
        };
        if arity == 0 || seq_annotated.contains(&eid) {
            continue;
        }
        let Some(Expr::MethodCall { args, .. }) = ast.expr(eid) else {
            continue;
        };
        let Some(pred_eid) = args.first().and_then(|a| a.value) else {
            continue;
        };
        if seq_annotated.contains(&pred_eid) {
            continue;
        }
        let (writes, order_dep, site_eid) = inspect_pred_effects(env, ast, resolved, pred_eid);
        if !writes && !order_dep {
            continue;
        }
        let par_span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let pred_span = ast.expr_span(pred_eid).unwrap_or(par_span);
        let site_span = ast.expr_span(site_eid).unwrap_or(pred_span);
        let site_kind = if writes {
            EffectSiteKind::Write
        } else {
            EffectSiteKind::OrderDepRead
        };
        let trace = OperandEffectTrace {
            operand_index: 0,
            operand_span: pred_span,
            site_span,
            site_kind,
            site_label: if writes {
                "external write in quantifier predicate".to_owned()
            } else {
                "order-dependent external read in quantifier predicate".to_owned()
            },
            binding_name: None,
            binding_rhs_span: None,
            hops: Vec::new(),
        };
        emit_par_bool_effect_error(env, source, par_span, par_op, &trace);
    }
}

fn collect_sequential_exprs(ast: &AstArena, interner: &Interner) -> FastHashSet<ExprId> {
    let mut seq_annotated = FastHashSet::default();
    for i in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(i).unwrap_or(u32::MAX));
        if let Some(Expr::Annotated {
            annots,
            expr: inner,
        }) = ast.expr(eid)
            && has_sequential_annot(annots, interner)
        {
            seq_annotated.insert(*inner);
            seq_annotated.insert(eid);
        }
    }
    seq_annotated
}

fn collect_quant_ops(env: &TypeEnv) -> Vec<(ExprId, CollectionOp)> {
    let mut ops: Vec<(ExprId, CollectionOp)> = env
        .coll_ops
        .iter()
        .filter(|(_, op)| {
            matches!(
                op,
                CollectionOp::CollQuant { .. }
                    | CollectionOp::ArrayContains
                    | CollectionOp::ArrayNotContains
                    | CollectionOp::BytesContains
                    | CollectionOp::BytesNotContains
            )
        })
        .map(|(&id, &op)| (id, op))
        .collect();
    ops.sort_by_key(|(id, _)| id.0);
    ops
}

fn has_sequential_annot(annots: &[Annot], interner: &Interner) -> bool {
    annots
        .iter()
        .any(|a| interner.resolve(a.name) == Some("sequential"))
}

fn inspect_pred_effects(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    mut pred_eid: ExprId,
) -> (bool, bool, ExprId) {
    if let Some(Expr::Annotated { expr: inner, .. }) = ast.expr(pred_eid) {
        pred_eid = *inner;
    }
    match ast.expr(pred_eid) {
        Some(Expr::Lambda { body, .. }) => {
            let w = env.effects.expr_writes_external(*body);
            let r = env.effects.expr_reads_order_dependent_external(*body);
            (w, r, *body)
        }
        Some(Expr::Name(_)) => {
            if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(pred_eid) {
                let w = env.effects.def_writes_external(*def_id);
                let r = env.effects.def_reads_order_dependent_external(*def_id);
                (w, r, pred_eid)
            } else {
                (false, false, pred_eid)
            }
        }
        _ => (
            env.effects.expr_writes_external(pred_eid),
            env.effects.expr_reads_order_dependent_external(pred_eid),
            pred_eid,
        ),
    }
}
