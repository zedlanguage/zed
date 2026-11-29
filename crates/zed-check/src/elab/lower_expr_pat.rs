//! Iterative match-pattern predicate emission for [`ZirLowerer`].

use zed_intern::SymId;
use zed_num::CanonF64;
use zed_span::Span;
use zed_syntax::ast::{Pat, PatId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{ZirLowerer, pop_val};
use crate::elab::lower_ty::unescape_string_lit;
use crate::lit::{parse_float_lexeme, parse_int_lexeme};

enum PatWork {
    Eval(PatId, ValueId),
    Combine(PrimOp),
    GuardAtom {
        owner: RegionId,
        tag_pred: ValueId,
        sub_rid: RegionId,
        span: Span,
    },
}

/// Emits a boolean ZIR predicate testing whether `root_scrut` matches
/// `root_pid`, refusing unsupported non-R1 patterns with [`ElabError::UnsupportedExpr`].
pub(crate) fn emit_pat_predicate(
    ctx: &mut ZirLowerer<'_>,
    root_pid: PatId,
    root_scrut: ValueId,
    span: Span,
) -> Result<ValueId, ElabError> {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut work = vec![PatWork::Eval(root_pid, root_scrut)];
    let mut preds: Vec<ValueId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            PatWork::Combine(op) => {
                let rhs = pop_val(&mut preds);
                let lhs = pop_val(&mut preds);
                let v = ctx.emit_prim(ctx.cur_region, op, &[lhs, rhs], bool_f.clone(), span);
                preds.push(v);
            }
            PatWork::GuardAtom {
                owner,
                tag_pred,
                sub_rid,
                span: aspan,
            } => {
                let sub_p = pop_val(&mut preds);
                ctx.set_region_results(sub_rid, &[sub_p]);
                let (false_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
                let fv = ctx.emit_const(false_rid, ConstVal::Bool(false), bool_f.clone(), aspan);
                ctx.set_region_results(false_rid, &[fv]);
                ctx.cur_region = owner;
                let v = ctx.emit_gamma(owner, tag_pred, &[], &[false_rid, sub_rid], &bool_f, aspan);
                preds.push(v);
            }
            PatWork::Eval(pid, scrut) => {
                eval_pat_node(ctx, pid, scrut, &bool_f, span, &mut work, &mut preds)?;
            }
        }
    }
    Ok(pop_val(&mut preds))
}

fn emit_lit_eq(
    ctx: &mut ZirLowerer<'_>,
    scrut: ValueId,
    lit: ConstVal,
    lit_ty: ZirType,
    bool_f: &EdgeFact,
    span: Span,
) -> ValueId {
    let c = ctx.emit_const(ctx.cur_region, lit, EdgeFact::typed(lit_ty), span);
    ctx.emit_prim(
        ctx.cur_region,
        PrimOp::Eq,
        &[scrut, c],
        bool_f.clone(),
        span,
    )
}

fn eval_pat_node(
    ctx: &mut ZirLowerer<'_>,
    pid: PatId,
    scrut: ValueId,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let pat = ctx
        .ast
        .pat(pid)
        .cloned()
        .ok_or(ElabError::UnsupportedExpr {
            kind: "missing match pattern",
            span,
        })?;
    match pat {
        Pat::Wild | Pat::Name(_) => {
            preds.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
            Ok(())
        }
        Pat::Bool(b) => {
            preds.push(emit_lit_eq(
                ctx,
                scrut,
                ConstVal::Bool(b),
                ZirType::Bool,
                bool_f,
                span,
            ));
            Ok(())
        }
        Pat::Int { neg, text } => {
            let raw = ctx.interner.resolve(text).unwrap_or("0");
            let n = parse_int_lexeme(raw, neg).unwrap_or_else(zed_num::Int::zero);
            preds.push(emit_lit_eq(
                ctx,
                scrut,
                ConstVal::Int(n),
                ZirType::Int,
                bool_f,
                span,
            ));
            Ok(())
        }
        Pat::Float { neg, text } => {
            let raw = ctx.interner.resolve(text).unwrap_or("0.0");
            let v = parse_float_lexeme(raw, neg).map_or(0.0, |(f, _)| f);
            preds.push(emit_lit_eq(
                ctx,
                scrut,
                ConstVal::F64(CanonF64::new(v)),
                ZirType::F64,
                bool_f,
                span,
            ));
            Ok(())
        }
        Pat::String(sym) => {
            let s = ctx
                .interner
                .resolve(sym)
                .and_then(unescape_string_lit)
                .unwrap_or_default();
            preds.push(emit_lit_eq(
                ctx,
                scrut,
                ConstVal::Str(s),
                ZirType::Str,
                bool_f,
                span,
            ));
            Ok(())
        }
        other => eval_compound_pat(ctx, other, scrut, bool_f, span, work, preds),
    }
}

fn eval_compound_pat(
    ctx: &mut ZirLowerer<'_>,
    pat: Pat,
    scrut: ValueId,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match pat {
        Pat::Tuple(items) if items.is_empty() => {
            preds.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
            Ok(())
        }
        Pat::Tuple(items) => {
            let elems: Vec<(PatId, ValueId)> = items
                .iter()
                .enumerate()
                .map(|(i, &sub)| {
                    let idx = u32::try_from(i).unwrap_or(u32::MAX);
                    let ev = ctx.emit_prim(
                        ctx.cur_region,
                        PrimOp::TupleGet(idx),
                        &[scrut],
                        EdgeFact::unknown(),
                        span,
                    );
                    (sub, ev)
                })
                .collect();
            for _ in 1..elems.len() {
                work.push(PatWork::Combine(PrimOp::And));
            }
            for (sub, ev) in elems.into_iter().rev() {
                work.push(PatWork::Eval(sub, ev));
            }
            Ok(())
        }
        Pat::Or(items) if !items.is_empty() => {
            for _ in 1..items.len() {
                work.push(PatWork::Combine(PrimOp::Or));
            }
            for &sub in items.iter().rev() {
                work.push(PatWork::Eval(sub, scrut));
            }
            Ok(())
        }
        Pat::Atom {
            name,
            positional,
            fields,
        } if fields.is_empty() => {
            eval_atom_pat(ctx, name, &positional, scrut, bool_f, span, work, preds);
            Ok(())
        }
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported match pattern",
            span,
        }),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "atom pattern predicate checks tag and guards payload sub-patterns in a GammaBranch"
)]
fn eval_atom_pat(
    ctx: &mut ZirLowerer<'_>,
    name: SymId,
    positional: &[PatId],
    scrut: ValueId,
    bool_f: &EdgeFact,
    span: Span,
    work: &mut Vec<PatWork>,
    preds: &mut Vec<ValueId>,
) {
    let tag_p = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::AtomIs(name),
        &[scrut],
        bool_f.clone(),
        span,
    );
    if positional.is_empty() {
        preds.push(tag_p);
        return;
    }
    let owner = ctx.cur_region;
    let (sub_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = sub_rid;
    let pay = ctx.emit_prim(
        sub_rid,
        PrimOp::AtomPayload,
        &[scrut],
        EdgeFact::unknown(),
        span,
    );
    work.push(PatWork::GuardAtom {
        owner,
        tag_pred: tag_p,
        sub_rid,
        span,
    });
    if positional.len() == 1 {
        work.push(PatWork::Eval(positional[0], pay));
        return;
    }
    for _ in 1..positional.len() {
        work.push(PatWork::Combine(PrimOp::And));
    }
    for (i, &sub) in positional.iter().enumerate().rev() {
        let idx = u32::try_from(i).unwrap_or(u32::MAX);
        let ev = ctx.emit_prim(
            sub_rid,
            PrimOp::TupleGet(idx),
            &[pay],
            EdgeFact::unknown(),
            span,
        );
        work.push(PatWork::Eval(sub, ev));
    }
}
