//! Iterative ZIR pattern value extraction and binding (`Name`, `Is`, `Tuple`,
//! `Atom` positional & named fields, `Record`, `Ctor`, and `Or` with binders).

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{Pat, PatField, PatId, RangeKind, Type as AstType};
use zed_types::{Carrier, TypeId, TypeNode};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_pat::{emit_lit_eq, emit_pat_predicate};
use crate::elab::lower_expr_step::ZirLowerer;
use crate::lit::parse_int_lexeme;

/// Binds every variable introduced by `pid` against `val` inside `ctx.cur_region`,
/// emitting `TupleGet`, `AtomPayload`, `RecordGet`, and (for binder-carrying
/// `Pat::Or`) a short `Gamma` selector chain.
pub(crate) fn bind_pat_value(
    ctx: &mut ZirLowerer<'_>,
    pid: PatId,
    val: ValueId,
    scrut_ty: TypeId,
    span: Span,
) -> Result<(), ElabError> {
    let empty_or_map = FastHashMap::default();
    bind_pat_with_or_map(ctx, pid, val, scrut_ty, span, &empty_or_map)
}

fn bind_pat_with_or_map(
    ctx: &mut ZirLowerer<'_>,
    root_pid: PatId,
    root_val: ValueId,
    root_ty: TypeId,
    span: Span,
    or_sym_defs: &FastHashMap<SymId, DefId>,
) -> Result<(), ElabError> {
    let mut stack = vec![(root_pid, root_val, root_ty)];
    while let Some((cur_pid, cur_val, cur_ty)) = stack.pop() {
        let Some(pat) = ctx.ast.pat(cur_pid).cloned() else {
            continue;
        };
        match pat {
            Pat::Name(sym) => {
                if let Some(def_id) = resolve_pat_binder(ctx, cur_pid, sym, or_sym_defs) {
                    ctx.bind_local(def_id, Some(sym), cur_val);
                }
            }
            Pat::Is {
                binder: Some(sym), ..
            } => {
                if let Some(def_id) = resolve_pat_binder(ctx, cur_pid, sym, or_sym_defs) {
                    ctx.bind_local(def_id, Some(sym), cur_val);
                }
            }
            Pat::Tuple(items) => {
                for (i, &sub) in items.iter().enumerate().rev() {
                    let idx = u32::try_from(i).unwrap_or(u32::MAX);
                    let elem = ctx.emit_prim(
                        ctx.cur_region,
                        PrimOp::TupleGet(idx),
                        &[cur_val],
                        EdgeFact::unknown(),
                        span,
                    );
                    stack.push((sub, elem, ctx.typed.arena.any));
                }
            }
            Pat::Atom {
                positional, fields, ..
            } if !positional.is_empty() || !fields.is_empty() => {
                let pay = ctx.emit_prim(
                    ctx.cur_region,
                    PrimOp::AtomPayload,
                    &[cur_val],
                    EdgeFact::unknown(),
                    span,
                );
                if !fields.is_empty() {
                    bind_field_pats(ctx, &fields, pay, or_sym_defs, &mut stack);
                } else if positional.len() == 1 {
                    stack.push((positional[0], pay, ctx.typed.arena.any));
                } else {
                    for (i, &sub) in positional.iter().enumerate().rev() {
                        let idx = u32::try_from(i).unwrap_or(u32::MAX);
                        let elem = ctx.emit_prim(
                            ctx.cur_region,
                            PrimOp::TupleGet(idx),
                            &[pay],
                            EdgeFact::unknown(),
                            span,
                        );
                        stack.push((sub, elem, ctx.typed.arena.any));
                    }
                }
            }
            Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                bind_field_pats(ctx, &fields, cur_val, or_sym_defs, &mut stack);
            }
            Pat::Or(alts) if !alts.is_empty() => {
                bind_or_pat_value(ctx, &alts, cur_val, cur_ty, span)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn bind_field_pats(
    ctx: &mut ZirLowerer<'_>,
    fields: &[PatField],
    rec_val: ValueId,
    or_sym_defs: &FastHashMap<SymId, DefId>,
    stack: &mut Vec<(PatId, ValueId, TypeId)>,
) {
    let any_ty = ctx.typed.arena.any;
    for f in fields.iter().rev() {
        let fv = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::RecordGet(f.name),
            &[rec_val],
            EdgeFact::unknown(),
            f.span,
        );
        if let Some(sub) = f.pat {
            stack.push((sub, fv, any_ty));
        } else if let Some(def_id) = or_sym_defs
            .get(&f.name)
            .copied()
            .or_else(|| ctx.binder_defs.get(&(f.name, f.span)).copied())
        {
            ctx.bind_local(def_id, Some(f.name), fv);
        }
    }
}

fn bind_or_pat_value(
    ctx: &mut ZirLowerer<'_>,
    alts: &[PatId],
    val: ValueId,
    scrut_ty: TypeId,
    span: Span,
) -> Result<(), ElabError> {
    let ordered = collect_ordered_pat_binders(ctx, alts[0]);
    if ordered.is_empty() {
        return Ok(());
    }
    let sym_map: FastHashMap<SymId, DefId> = ordered.iter().copied().collect();
    let mut pending = Vec::with_capacity(alts.len().saturating_sub(1));
    let owner_root = ctx.cur_region;
    let mut cur_val = ValueId(0);
    for (idx, &alt_pid) in alts.iter().enumerate() {
        let is_last = idx + 1 >= alts.len();
        if is_last {
            cur_val = emit_alt_bound_pack(ctx, alt_pid, val, scrut_ty, &ordered, &sym_map, span)?;
            break;
        }
        let owner = ctx.cur_region;
        let pred = emit_pat_predicate(ctx, alt_pid, val, scrut_ty, span)?;
        let (then_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (else_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.cur_region = then_rid;
        let packed = emit_alt_bound_pack(ctx, alt_pid, val, scrut_ty, &ordered, &sym_map, span)?;
        ctx.set_region_results(then_rid, &[packed]);
        pending.push((owner, pred, else_rid, then_rid));
        ctx.cur_region = else_rid;
    }
    while let Some((owner, pred, else_rid, then_rid)) = pending.pop() {
        ctx.set_region_results(else_rid, &[cur_val]);
        ctx.cur_region = owner;
        cur_val = ctx.emit_gamma(
            owner,
            pred,
            &[],
            &[else_rid, then_rid],
            &EdgeFact::unknown(),
            span,
        );
    }
    ctx.cur_region = owner_root;
    if ordered.len() == 1 {
        let (sym, def_id) = ordered[0];
        ctx.bind_local(def_id, Some(sym), cur_val);
    } else {
        for (i, &(sym, def_id)) in ordered.iter().enumerate() {
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            let elem = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::TupleGet(idx),
                &[cur_val],
                ctx.def_fact(def_id),
                span,
            );
            ctx.bind_local(def_id, Some(sym), elem);
        }
    }
    Ok(())
}

fn emit_alt_bound_pack(
    ctx: &mut ZirLowerer<'_>,
    alt_pid: PatId,
    val: ValueId,
    scrut_ty: TypeId,
    ordered: &[(SymId, DefId)],
    sym_map: &FastHashMap<SymId, DefId>,
    span: Span,
) -> Result<ValueId, ElabError> {
    let mark = ctx.mark_scope();
    bind_pat_with_or_map(ctx, alt_pid, val, scrut_ty, span, sym_map)?;
    let vals: Vec<ValueId> = ordered
        .iter()
        .map(|&(_, d)| ctx.def_values.get(&d).copied().unwrap_or(val))
        .collect();
    ctx.rollback_scope(mark);
    if vals.len() == 1 {
        Ok(vals[0])
    } else {
        Ok(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::TupleMake,
            &vals,
            EdgeFact::unknown(),
            span,
        ))
    }
}

fn collect_ordered_pat_binders(ctx: &ZirLowerer<'_>, root: PatId) -> Vec<(SymId, DefId)> {
    let mut out = Vec::new();
    let mut seen: FastHashMap<SymId, ()> = FastHashMap::default();
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => {
                if let Some(Resolution::Single(def_id)) = ctx.resolved.pat_resolution(pid)
                    && seen.insert(*sym, ()).is_none()
                {
                    out.push((*sym, *def_id));
                }
            }
            Pat::Tuple(items) => stack.extend(items.iter().rev().copied()),
            Pat::Or(alts) => {
                if let Some(&first) = alts.first() {
                    stack.push(first);
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                collect_field_binders(ctx, fields, &mut seen, &mut out, &mut stack);
                stack.extend(positional.iter().rev().copied());
            }
            Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                collect_field_binders(ctx, fields, &mut seen, &mut out, &mut stack);
            }
            _ => {}
        }
    }
    out
}

fn collect_field_binders(
    ctx: &ZirLowerer<'_>,
    fields: &[PatField],
    seen: &mut FastHashMap<SymId, ()>,
    out: &mut Vec<(SymId, DefId)>,
    stack: &mut Vec<PatId>,
) {
    for f in fields.iter().rev() {
        if let Some(sub) = f.pat {
            stack.push(sub);
        } else if let Some(&def_id) = ctx.binder_defs.get(&(f.name, f.span))
            && seen.insert(f.name, ()).is_none()
        {
            out.push((f.name, def_id));
        }
    }
}

fn resolve_pat_binder(
    ctx: &ZirLowerer<'_>,
    pid: PatId,
    sym: SymId,
    or_sym_defs: &FastHashMap<SymId, DefId>,
) -> Option<DefId> {
    if let Some(&def_id) = or_sym_defs.get(&sym) {
        return Some(def_id);
    }
    if let Some(Resolution::Single(def_id)) = ctx.resolved.pat_resolution(pid) {
        return Some(*def_id);
    }
    None
}

pub(crate) fn emit_range_pred(
    ctx: &mut ZirLowerer<'_>,
    scrut: ValueId,
    low: PatId,
    kind: RangeKind,
    high: Option<PatId>,
    bool_f: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let lo_int = pat_int_val(ctx, low, span)?;
    let lo_c = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(lo_int),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let ge_lo = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::Ge,
        &[scrut, lo_c],
        bool_f.clone(),
        span,
    );
    let Some(hi_pid) = high else {
        return Ok(ge_lo);
    };
    let hi_int = pat_int_val(ctx, hi_pid, span)?;
    let hi_c = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(hi_int),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let op = if matches!(kind, RangeKind::Below) {
        PrimOp::Lt
    } else {
        PrimOp::Le
    };
    let hi_cmp = ctx.emit_prim(ctx.cur_region, op, &[scrut, hi_c], bool_f.clone(), span);
    Ok(ctx.emit_prim(
        ctx.cur_region,
        PrimOp::And,
        &[ge_lo, hi_cmp],
        bool_f.clone(),
        span,
    ))
}

fn pat_int_val(ctx: &ZirLowerer<'_>, pid: PatId, span: Span) -> Result<Int, ElabError> {
    if let Some(Pat::Int { neg, text }) = ctx.ast.pat(pid)
        && let Some(raw) = ctx.interner.resolve(*text)
        && let Some(n) = parse_int_lexeme(raw, *neg)
    {
        return Ok(n);
    }
    Err(ElabError::UnsupportedExpr {
        kind: "non-integer range pattern bound",
        span,
    })
}

pub(crate) fn emit_is_pat_pred(
    ctx: &mut ZirLowerer<'_>,
    scrut: ValueId,
    scrut_ty: TypeId,
    ast_ty: zed_syntax::ast::TypeId,
    bool_f: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    match ctx.ast.ty(ast_ty) {
        Some(AstType::Atom(sym)) => Ok(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::AtomIs(*sym),
            &[scrut],
            bool_f.clone(),
            span,
        )),
        Some(AstType::AnyAtom) => Ok(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::IsAnyAtom,
            &[scrut],
            bool_f.clone(),
            span,
        )),
        Some(AstType::LitBool(b)) => Ok(emit_lit_eq(
            ctx,
            scrut,
            ConstVal::Bool(*b),
            ZirType::Bool,
            bool_f,
            span,
        )),
        Some(AstType::LitInt { neg, text }) => {
            let raw = ctx.interner.resolve(*text).unwrap_or("0");
            let n = parse_int_lexeme(raw, *neg).unwrap_or_else(Int::zero);
            Ok(emit_lit_eq(
                ctx,
                scrut,
                ConstVal::Int(n),
                ZirType::Int,
                bool_f,
                span,
            ))
        }
        Some(AstType::Name(path)) if path.len() == 1 => {
            let name = ctx.interner.resolve(path[0]).unwrap_or("");
            emit_named_is_pred(ctx, scrut, scrut_ty, name, bool_f, span)
        }
        _ => Err(ElabError::UnsupportedExpr {
            kind: "dynamic non-atom `is` match pattern",
            span,
        }),
    }
}

fn emit_named_is_pred(
    ctx: &mut ZirLowerer<'_>,
    scrut: ValueId,
    scrut_ty: TypeId,
    name: &str,
    bool_f: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let target_carrier = match name {
        "int" => Some(Carrier::Int),
        "bool" => Some(Carrier::Bool),
        "f64" => Some(Carrier::F64),
        "f32" => Some(Carrier::F32),
        "rat" => Some(Carrier::Rat),
        "Utf8String" | "String" => Some(Carrier::Utf8String),
        "Bytes" => Some(Carrier::Bytes),
        "Unit" => Some(Carrier::Unit),
        _ => None,
    };
    let Some(carrier) = target_carrier else {
        return Err(ElabError::UnsupportedExpr {
            kind: "dynamic non-atom `is` match pattern",
            span,
        });
    };
    let scrut_carriers = ctx.typed.arena.carriers(scrut_ty);
    if !scrut_carriers.contains(carrier) {
        return Ok(ctx.emit_const(ctx.cur_region, ConstVal::Bool(false), bool_f.clone(), span));
    }
    if scrut_carriers == carrier.mask() {
        return Ok(ctx.emit_const(ctx.cur_region, ConstVal::Bool(true), bool_f.clone(), span));
    }
    if scrut_carriers.diff(Carrier::Atom.mask()) == carrier.mask() {
        let is_atom = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::IsAnyAtom,
            &[scrut],
            bool_f.clone(),
            span,
        );
        return Ok(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::Not,
            &[is_atom],
            bool_f.clone(),
            span,
        ));
    }
    if matches!(ctx.typed.arena.get(scrut_ty), Some(TypeNode::Any)) {
        return Err(ElabError::UnsupportedExpr {
            kind: "dynamic non-atom `is` match pattern",
            span,
        });
    }
    Err(ElabError::UnsupportedExpr {
        kind: "dynamic multi-carrier `is` match pattern",
        span,
    })
}
