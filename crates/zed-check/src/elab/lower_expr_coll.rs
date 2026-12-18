//! Iterative ZIR lowering for built-in collection constructors, indexing,
//! membership (`in` / `not in`), concatenation, methods, properties, and ranges.

mod patch;
mod patch_fn;
mod patch_fuel;
mod patch_splice;
mod patch_splice_fuel;

use zed_span::Span;
use zed_syntax::ast::{BinOp, CallArg, Expr, ExprId};
use zed_zir::{EdgeFact, PrimOp, RegionKind, ValueId, ZirType};

use crate::coll_ops::CollectionOp;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::{ArgSource, ElabError};

/// Collection lowering worklist frames owned by this module.
pub(crate) enum CollStep {
    Op {
        eid: ExprId,
        op: CollectionOp,
        count: usize,
        ct: bool,
        fact: EdgeFact,
        span: Span,
    },
    Map {
        entries: Vec<bool>,
        fact: EdgeFact,
        span: Span,
    },
    Range {
        inclusive: bool,
        has_end: bool,
        fact: EdgeFact,
        span: Span,
    },
}

/// Enqueues ZIR lowering for a checked built-in [`CollectionOp`] expression.
pub(crate) fn enter_coll_op(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    op: CollectionOp,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if op == CollectionOp::MapMake {
        return match expr {
            Expr::Call { args, .. } => enter_map_make(ctx, &args, fact, span, work),
            Expr::Display(zed_syntax::ast::DisplayExpr::Empty) => {
                work.push(LowerStep::Coll(CollStep::Map {
                    entries: Vec::new(),
                    fact,
                    span,
                }));
                Ok(())
            }
            Expr::Display(
                zed_syntax::ast::DisplayExpr::Map(pairs)
                | zed_syntax::ast::DisplayExpr::BiMap(pairs),
            ) => {
                let entries = vec![true; pairs.len()];
                work.push(LowerStep::Coll(CollStep::Map {
                    entries,
                    fact,
                    span,
                }));
                work.push(LowerStep::PopNonTail);
                ctx.non_tail_depth += 1;
                for (k, v) in pairs.into_iter().rev() {
                    work.push(LowerStep::EvalArg(ArgSource::Expr(v)));
                    work.push(LowerStep::EvalArg(ArgSource::Expr(k)));
                }
                Ok(())
            }
            _ => Err(ElabError::UnsupportedExpr {
                kind: "invalid Map constructor expression",
                span,
            }),
        };
    }

    let sources = collect_coll_sources(op, expr, span)?;
    let ct = ctx.typed.effects.dead_branches.requires_constant_time(eid);
    work.push(LowerStep::Coll(CollStep::Op {
        eid,
        op,
        count: sources.len(),
        ct,
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    Ok(())
}

/// Executes a [`CollStep`] completion frame inside [`crate::elab::lower_expr`].
pub(crate) fn run_coll_step(
    ctx: &mut ZirLowerer<'_>,
    step: CollStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        CollStep::Op {
            eid,
            op,
            count,
            ct,
            fact,
            span,
        } => {
            let perm = ctx.typed.indirect_call_arg_order(eid);
            let args =
                crate::elab::call_reorder::reorder_zir_coll_args(perm, drain_vals(vals, count));
            let out = emit_coll_prim(ctx, eid, op, &args, fact, ct, span);
            vals.push(out);
            Ok(())
        }
        CollStep::Map {
            entries,
            fact,
            span,
        } => {
            let out = finish_map_make(ctx, &entries, fact, span, vals);
            vals.push(out);
            Ok(())
        }
        CollStep::Range {
            inclusive,
            has_end,
            fact,
            span,
        } => {
            let out = if has_end {
                let end = pop_val(vals);
                let start = pop_val(vals);
                ctx.emit_prim(
                    ctx.cur_region,
                    PrimOp::RangeMake { inclusive },
                    &[start, end],
                    fact,
                    span,
                )
            } else {
                let start = pop_val(vals);
                ctx.emit_prim(ctx.cur_region, PrimOp::RangeMakeOpen, &[start], fact, span)
            };
            vals.push(out);
            Ok(())
        }
    }
}

fn finish_map_make(
    ctx: &mut ZirLowerer<'_>,
    entries: &[bool],
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> ValueId {
    let total: usize = entries.iter().map(|&inl| if inl { 2 } else { 1 }).sum();
    let raw = drain_vals(vals, total);
    if entries.iter().all(|&inl| inl) {
        return ctx.emit_prim(ctx.cur_region, PrimOp::MapMake, &raw, fact, span);
    }
    let bf = EdgeFact::typed(ZirType::Bool);
    if entries == [false] {
        let pair = raw[0];
        let is_atom = ctx.emit_prim(ctx.cur_region, PrimOp::IsAnyAtom, &[pair], bf, span);
        let saved = ctx.cur_region;
        let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.cur_region = ok_br;
        let k = ctx.emit_prim(
            ok_br,
            PrimOp::TupleGet(0),
            &[pair],
            EdgeFact::unknown(),
            span,
        );
        let v = ctx.emit_prim(
            ok_br,
            PrimOp::TupleGet(1),
            &[pair],
            EdgeFact::unknown(),
            span,
        );
        let m = ctx.emit_prim(ok_br, PrimOp::MapMake, &[k, v], fact.clone(), span);
        ctx.set_region_results(ok_br, &[m]);
        ctx.set_region_results(err_br, &[pair]);
        ctx.cur_region = saved;
        return ctx.emit_gamma(saved, is_atom, &[], &[ok_br, err_br], &fact, span);
    }
    let mut acc = ctx.emit_prim(ctx.cur_region, PrimOp::MapMake, &[], fact.clone(), span);
    let mut idx = 0usize;
    for &inl in entries {
        if inl {
            let (k, v) = (raw[idx], raw[idx + 1]);
            idx += 2;
            acc = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::MapSet,
                &[acc, k, v],
                fact.clone(),
                span,
            );
        } else {
            let pair = raw[idx];
            idx += 1;
            acc = emit_map_pair_step(ctx, acc, pair, &fact, &bf, span);
        }
    }
    acc
}

fn emit_map_pair_step(
    ctx: &mut ZirLowerer<'_>,
    acc: ValueId,
    pair: ValueId,
    fact: &EdgeFact,
    bf: &EdgeFact,
    span: Span,
) -> ValueId {
    let saved = ctx.cur_region;
    let is_atom = ctx.emit_prim(saved, PrimOp::IsAnyAtom, &[pair], bf.clone(), span);
    let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = ok_br;
    let k = ctx.emit_prim(
        ok_br,
        PrimOp::TupleGet(0),
        &[pair],
        EdgeFact::unknown(),
        span,
    );
    let v = ctx.emit_prim(
        ok_br,
        PrimOp::TupleGet(1),
        &[pair],
        EdgeFact::unknown(),
        span,
    );
    let ins = ctx.emit_prim(ok_br, PrimOp::MapSet, &[acc, k, v], fact.clone(), span);
    ctx.set_region_results(ok_br, &[ins]);

    ctx.cur_region = err_br;
    let acc_atom = ctx.emit_prim(err_br, PrimOp::IsAnyAtom, &[acc], bf.clone(), span);
    let (keep_pair, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (merge_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(keep_pair, &[pair]);
    ctx.cur_region = merge_br;
    let merged = ctx.emit_prim(merge_br, PrimOp::SetUnion, &[acc, pair], fact.clone(), span);
    ctx.set_region_results(merge_br, &[merged]);
    ctx.cur_region = err_br;
    let err_out = ctx.emit_gamma(err_br, acc_atom, &[], &[keep_pair, merge_br], fact, span);
    ctx.set_region_results(err_br, &[err_out]);

    ctx.cur_region = saved;
    ctx.emit_gamma(saved, is_atom, &[], &[ok_br, err_br], fact, span)
}

fn enter_map_make(
    ctx: &mut ZirLowerer<'_>,
    args: &[CallArg],
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let mut entries = Vec::with_capacity(args.len());
    let mut sources = Vec::with_capacity(args.len() * 2);
    for a in args {
        if let Some(eid) = a.value {
            if let Some(Expr::Tuple(items)) = ctx.ast.expr(eid)
                && items.len() == 2
            {
                entries.push(true);
                sources.push(ArgSource::Expr(items[0]));
                sources.push(ArgSource::Expr(items[1]));
            } else {
                entries.push(false);
                sources.push(ArgSource::Expr(eid));
            }
        } else if let Some(sym) = a.label {
            entries.push(false);
            sources.push(ArgSource::Pun {
                sym,
                span: a.span,
                site: None,
            });
        }
    }
    work.push(LowerStep::Coll(CollStep::Map {
        entries,
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
    Ok(())
}

pub(crate) fn collect_coll_sources(
    op: CollectionOp,
    expr: Expr,
    span: Span,
) -> Result<Vec<ArgSource>, ElabError> {
    match expr {
        Expr::Call { args, .. } => Ok(args_to_sources(&args)),
        Expr::Display(zed_syntax::ast::DisplayExpr::Empty) => Ok(Vec::new()),
        Expr::Display(zed_syntax::ast::DisplayExpr::Set(items)) => {
            Ok(items.into_iter().map(ArgSource::Expr).collect())
        }
        Expr::MethodCall { receiver, args, .. } | Expr::MutMethodCall { receiver, args, .. } => {
            if matches!(
                op,
                CollectionOp::IntervalSetEmpty | CollectionOp::IntervalSetFromRange
            ) {
                return Ok(args_to_sources(&args));
            }
            let mut out = Vec::with_capacity(args.len() + 1);
            out.push(ArgSource::Expr(receiver));
            out.extend(args_to_sources(&args));
            Ok(out)
        }
        Expr::Field { receiver, .. }
        | Expr::SafeField { receiver, .. }
        | Expr::ReadFacet { receiver, .. } => Ok(vec![ArgSource::Expr(receiver)]),
        Expr::Index { receiver, index } => {
            Ok(vec![ArgSource::Expr(receiver), ArgSource::Expr(index)])
        }
        Expr::Binary {
            op: BinOp::In | BinOp::NotIn,
            lhs,
            rhs,
        } => {
            let _ = op;
            // Canonical internal order: `(collection, key)`.
            Ok(vec![ArgSource::Expr(rhs), ArgSource::Expr(lhs)])
        }
        Expr::Binary { lhs, rhs, .. } => Ok(vec![ArgSource::Expr(lhs), ArgSource::Expr(rhs)]),
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported collection op expression",
            span,
        }),
    }
}

pub(crate) fn args_to_sources(args: &[CallArg]) -> Vec<ArgSource> {
    args.iter()
        .filter_map(|a| {
            if let Some(e) = a.value {
                Some(ArgSource::Expr(e))
            } else {
                a.label.map(|sym| ArgSource::Pun {
                    sym,
                    span: a.span,
                    site: None,
                })
            }
        })
        .collect()
}

use crate::elab::lower_coll_corpus::{
    CollPrimPlan, emit_corpus_coll_prim, emit_zir_search_op, plan_coll_prim,
};

fn emit_coll_prim(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    op: CollectionOp,
    args: &[ValueId],
    fact: EdgeFact,
    ct: bool,
    span: Span,
) -> ValueId {
    use CollPrimPlan as P;
    let r = ctx.cur_region;
    match plan_coll_prim(op) {
        P::Simple(prim, false) => ctx.emit_prim(r, prim, args, fact, span),
        P::Simple(prim, true) => {
            let b = ctx.emit_prim(r, prim, args, EdgeFact::typed(ZirType::Bool), span);
            ctx.emit_prim(r, PrimOp::Not, &[b], fact, span)
        }
        P::SeqRangeSummary => {
            let mut op_args = args.to_vec();
            if op_args.len() == 2 {
                let u = ctx.emit_const(
                    r,
                    zed_zir::ConstVal::Unit,
                    EdgeFact::typed(ZirType::Unit),
                    span,
                );
                op_args.push(u);
            }
            ctx.emit_prim(r, PrimOp::SeqRangeSummary, &op_args, fact, span)
        }
        P::MapPatch(rk) => patch::emit_map_patch(ctx, eid, args[0], args[1], rk, fact, span),
        P::ArrayPatch(rk, oob) => {
            patch_fn::emit_array_patch(ctx, eid, args[0], args[1], rk, oob, fact, span)
        }
        P::ArraySplice(rk, ae, oob) => {
            patch_splice::emit_array_splice(ctx, eid, args[0], args[1], rk, ae, oob, fact, span)
        }
        P::FnPatch(rk) => patch_fn::emit_fn_patch(ctx, eid, args[0], args[1], rk, fact, span),
        P::IntervalSet => {
            crate::interval_set::emit_zir_interval_set_op(ctx, op, args, fact, ct, span)
        }
        P::Corpus => emit_corpus_coll_prim(ctx, op, args, fact, span),
        P::Quant => {
            let full_scan = ct || ctx.typed.effects.is_cryptosafe_full_scan_par_bool(eid);
            crate::elab::lower_coll_quant::emit_quant_coll_prim(
                ctx, op, args, full_scan, fact, span,
            )
        }
        P::Search(s) => emit_zir_search_op(ctx, s, args, &fact, ct, span),
    }
}

#[cfg(test)]
mod bimap_const_tests {
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_zir::{NodeKind, PrimOp};

    #[test]
    fn local_and_public_bimap_displays_lower_to_zir_map_make_without_runtime_inverse() {
        let src = r#"
local TAGS = { #a <-> 1, #b <-> 2, #c <-> 3 };
PUB = { #x <-> 10, #y <-> 20 };

main() -> int {
  f = TAGS[#b];
  r = match TAGS.inv[3] { #a -> 10, #b -> 20, #c -> 30 };
  d = TAGS.inv.inv[#a];
  p = PUB[#x];
  q = match PUB.inv[20] { #x -> 100, #y -> 200 };
  f + r + d + p + q
}
"#;
        let mut interner = Interner::new();
        let res = crate::elab::elaborate_module_source(FileId(0), src, &mut interner);
        assert!(res.is_ok(), "local/public BiMap ZIR elab failed: {res:?}");
        if let Ok((_p, _r, typed, elab)) = res {
            assert!(!typed.diags.has_errors(), "diags: {:?}", typed.diags);
            let map_makes = elab
                .module
                .nodes
                .values()
                .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapMake)))
                .count();
            let map_invs = elab
                .module
                .nodes
                .values()
                .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapInverse)))
                .count();
            assert!(map_makes >= 2, "expected ZIR PrimOp::MapMake for BiMaps");
            assert_eq!(map_invs, 0, "static BiMap .inv must not emit MapInverse");
        }
    }
}
