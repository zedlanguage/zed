//! ZIR lowering helpers for corpus-driven surface constructs:
//! - Named-field atom constructors with canonical slot permutation (`#tag(b:, a:)`)
//! - `char32(int | Utf8String) -> char32 | #invalid` scalar validation
//! - First-class eta-wrapped prelude functions (`min`, `max`, `abs`, bitwise ops)
//! - Destructuring `TupleParam` lambda parameters & minimal closure captures
//! - Active sub-pattern slot projection checks for named-field `Pat::Atom`

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::{DefId, DefKind, Resolution};
use zed_span::Span;
use zed_syntax::ast::{DeclId, ExprId, Param, Pat, PatField, PatId};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionKind, ValueId, ZirType};

use crate::atom_fields::AtomFieldSlotPlan;
use crate::elab::ElabError;
use crate::elab::lower_closure::{CapWork, CaptureInputs, CaptureScratch};
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::pat_ty::PatType;

/// Emits ZIR `IsAnyAtom(target)` (optionally negated) for `x is #_` and
/// non-atom complement tests (`x is T` on `T | #atoms`).
pub(crate) fn emit_zir_is_any_atom(
    ctx: &mut ZirLowerer<'_>,
    target: ValueId,
    invert: bool,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let tested = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::IsAnyAtom,
        &[target],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    if invert {
        ctx.emit_prim(ctx.cur_region, PrimOp::Not, &[tested], fact, span)
    } else {
        tested
    }
}

/// Emits ZIR for an atom constructor `#tag(...)`, reordering labeled arguments
/// into the canonical positional schema order when recorded on [`crate::TypedUnit`].
pub(crate) fn emit_zir_atom_wrap(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    tag: SymId,
    args: &[ValueId],
    ret_fact: EdgeFact,
    span: Span,
) -> ValueId {
    if args.is_empty() {
        return ctx.emit_const(ctx.cur_region, ConstVal::Atom(tag), ret_fact, span);
    }
    if let Some(perm) = ctx.typed.atom_ctor_order(call_id)
        && perm.len() == args.len()
    {
        let ordered: Vec<ValueId> = perm.iter().map(|&i| args[i]).collect();
        return ctx.emit_prim(
            ctx.cur_region,
            PrimOp::AtomWrap(tag),
            &ordered,
            ret_fact,
            span,
        );
    }
    ctx.emit_prim(ctx.cur_region, PrimOp::AtomWrap(tag), args, ret_fact, span)
}

/// Emits ZIR for prelude `char32(x)` over either `Utf8String` (single Unicode
/// scalar) or `int` (`0..=0xD7FF | 0xE000..=0x10FFFF`), yielding `#invalid`
/// outside the valid scalar range.
pub(crate) fn emit_zir_char32(
    ctx: &mut ZirLowerer<'_>,
    x: ValueId,
    arg_is_str: bool,
    ret_fact: EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let invalid_sym = ctx.interner.get("invalid").unwrap_or(SymId(0));
    let inv_f = EdgeFact::typed(ZirType::Atom(Some(invalid_sym)));
    let (br_bad, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let inv_v = ctx.emit_const(br_bad, ConstVal::Atom(invalid_sym), inv_f, span);
    ctx.set_region_results(br_bad, &[inv_v]);

    if arg_is_str {
        let cps_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        let cps = ctx.emit_prim(reg, PrimOp::StrCodepoints, &[x], cps_f, span);
        let len = ctx.emit_prim(reg, PrimOp::ArrayLen, &[cps], int_f.clone(), span);
        let one = ctx.emit_const(reg, ConstVal::Int(Int::one()), int_f.clone(), span);
        let ok = ctx.emit_prim(reg, PrimOp::Eq, &[len, one], bool_f, span);
        let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let zero = ctx.emit_const(br_ok, ConstVal::Int(Int::zero()), int_f.clone(), span);
        let ch = ctx.emit_prim(br_ok, PrimOp::ArrayGet, &[cps, zero], int_f, span);
        ctx.set_region_results(br_ok, &[ch]);
        return ctx.emit_gamma(reg, ok, &[], &[br_bad, br_ok], &ret_fact, span);
    }

    let c0 = ctx.emit_const(reg, ConstVal::Int(Int::zero()), int_f.clone(), span);
    let c_lo_hi = ctx.emit_const(reg, ConstVal::Int(Int::from(0xD7FF)), int_f.clone(), span);
    let c_hi_lo = ctx.emit_const(reg, ConstVal::Int(Int::from(0xE000)), int_f.clone(), span);
    let c_max = ctx.emit_const(reg, ConstVal::Int(Int::from(0x10_FFFF)), int_f, span);
    let ge0 = ctx.emit_prim(reg, PrimOp::Ge, &[x, c0], bool_f.clone(), span);
    let le_d7ff = ctx.emit_prim(reg, PrimOp::Le, &[x, c_lo_hi], bool_f.clone(), span);
    let low_ok = ctx.emit_prim(reg, PrimOp::And, &[ge0, le_d7ff], bool_f.clone(), span);
    let ge_e000 = ctx.emit_prim(reg, PrimOp::Ge, &[x, c_hi_lo], bool_f.clone(), span);
    let le_max = ctx.emit_prim(reg, PrimOp::Le, &[x, c_max], bool_f.clone(), span);
    let high_ok = ctx.emit_prim(reg, PrimOp::And, &[ge_e000, le_max], bool_f.clone(), span);
    let ok = ctx.emit_prim(reg, PrimOp::Or, &[low_ok, high_ok], bool_f, span);
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_ok, &[x]);
    ctx.emit_gamma(reg, ok, &[], &[br_bad, br_ok], &ret_fact, span)
}

/// Eta-wraps first-class prelude function values (`min`, `max`, `abs`, bitwise
/// ops) as closed ZIR lambdas so they can be passed to `><`, `.foldl`, etc.
pub(crate) fn lower_zir_prelude_name(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    sym: SymId,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    if !matches!(
        ctx.resolved.def(def_id).map(|d| d.kind),
        Some(DefKind::Prelude { is_func: true })
    ) {
        return Err(ElabError::UnresolvedBinding { name: sym, span });
    }
    let Some(name) = ctx.interner.resolve(sym) else {
        return Err(ElabError::UnresolvedBinding { name: sym, span });
    };
    let int_f = EdgeFact::typed(ZirType::Int);
    let lam = match name {
        "abs" => {
            let (rid, p) = ctx.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())]);
            let out = ctx.emit_prim(rid, PrimOp::Abs, &[p[0]], int_f, span);
            ctx.set_region_results(rid, &[out]);
            let fn_f = EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            });
            ctx.emit_lambda(ctx.cur_region, rid, 1, 1, &[], fn_f, span)
        }
        "min" | "max" => emit_zir_minmax_lambda(ctx, name == "min", span),
        "bitXor" | "bitAnd" | "bitOr" | "shl" | "shr" => {
            let op = match name {
                "bitXor" => PrimOp::BitXor,
                "bitAnd" => PrimOp::BitAnd,
                "bitOr" => PrimOp::BitOr,
                "shl" => PrimOp::Shl,
                _ => PrimOp::Shr,
            };
            emit_zir_binop_lambda(ctx, op, span)
        }
        _ => return Err(ElabError::UnresolvedBinding { name: sym, span }),
    };
    vals.push(lam);
    Ok(())
}

fn emit_zir_minmax_lambda(ctx: &mut ZirLowerer<'_>, is_min: bool, span: Span) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (rid, p) = ctx.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    );
    let cmp = if is_min { PrimOp::Lt } else { PrimOp::Gt };
    let pred = ctx.emit_prim(
        rid,
        cmp,
        &[p[0], p[1]],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (br_f, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_f, &[p[1]]);
    let (br_t, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_t, &[p[0]]);
    let out = ctx.emit_gamma(rid, pred, &[], &[br_f, br_t], &int_f, span);
    ctx.set_region_results(rid, &[out]);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    });
    ctx.emit_lambda(ctx.cur_region, rid, 2, 1, &[], fn_f, span)
}

fn emit_zir_binop_lambda(ctx: &mut ZirLowerer<'_>, op: PrimOp, span: Span) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (rid, p) = ctx.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    );
    let out = ctx.emit_prim(rid, op, &[p[0], p[1]], int_f, span);
    ctx.set_region_results(rid, &[out]);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    });
    ctx.emit_lambda(ctx.cur_region, rid, 2, 1, &[], fn_f, span)
}

/// Emits iterative `TupleGet`/`RecordGet` destructuring inside a ZIR lambda
/// body for every parameter carrying a `TupleParam` pattern.
pub(crate) fn bind_zir_lambda_param_pats(
    ctx: &mut ZirLowerer<'_>,
    lam_id: ExprId,
    params: &[Param],
    body_params: &[ValueId],
    span: Span,
) {
    let mut stack: Vec<(PatId, ValueId)> = Vec::new();
    for (i, _) in params.iter().enumerate() {
        let pidx = u32::try_from(i).unwrap_or(u32::MAX);
        if let Some(pid) = ctx.ast.expr_param_pat(lam_id, pidx)
            && let Some(&pval) = body_params.get(i)
        {
            stack.push((pid, pval));
        }
    }
    while let Some((pid, val)) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid).cloned() else {
            continue;
        };
        let sp = ctx.ast.pat_span(pid).unwrap_or(span);
        match pat {
            Pat::Wild | Pat::Error => {}
            Pat::Name(sym) => {
                let def_id = match ctx.resolved.pat_resolution(pid) {
                    Some(Resolution::Single(d)) => Some(*d),
                    _ => ctx.binder_defs.get(&(sym, sp)).copied(),
                };
                if let Some(d) = def_id {
                    ctx.bind_local(d, Some(sym), val);
                }
            }
            Pat::Tuple(items) => {
                for (j, &sub) in items.iter().enumerate().rev() {
                    let idx = u32::try_from(j).unwrap_or(u32::MAX);
                    let elem = ctx.emit_prim(
                        ctx.cur_region,
                        PrimOp::TupleGet(idx),
                        &[val],
                        EdgeFact::unknown(),
                        sp,
                    );
                    stack.push((sub, elem));
                }
            }
            Pat::Record(fields) => {
                for f in fields.iter().rev() {
                    let fv = ctx.emit_prim(
                        ctx.cur_region,
                        PrimOp::RecordGet(f.name),
                        &[val],
                        EdgeFact::unknown(),
                        f.span,
                    );
                    if let Some(sub) = f.pat {
                        stack.push((sub, fv));
                    } else if let Some(&d) = ctx.binder_defs.get(&(f.name, f.span)) {
                        ctx.bind_local(d, Some(f.name), fv);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Marks parameter names AND any nested `TupleParam` pattern binders as locally
/// bound during minimal closure-capture analysis.
pub(crate) fn bind_capture_param_slice(
    inputs: &CaptureInputs<'_>,
    params: &[Param],
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
    lambda_id: Option<ExprId>,
    decl_id: Option<DeclId>,
) {
    for (i, p) in params.iter().enumerate() {
        bound_names.push(p.name);
        if let Some(&def_id) = inputs.binder_defs.get(&(p.name, p.span)) {
            scratch.mark_bound(def_id);
        }
        let pidx = u32::try_from(i).unwrap_or(u32::MAX);
        let pat = lambda_id
            .and_then(|eid| inputs.ast.expr_param_pat(eid, pidx))
            .or_else(|| decl_id.and_then(|did| inputs.ast.decl_param_pat(did, pidx)));
        if let Some(pid) = pat {
            scratch.push_work(CapWork::Pat(pid));
        }
    }
}

/// Collects non-trivial tuple-slot predicate checks for a named-field
/// `Pat::Atom` mapped via [`AtomFieldSlotPlan`].
pub(crate) fn collect_atom_slot_active_checks(
    ctx: &ZirLowerer<'_>,
    fields: &[PatField],
    plan: &AtomFieldSlotPlan,
    pay_ty: &PatType,
) -> Vec<(u32, PatId, PatType, Span)> {
    let mut cur_ty = pay_ty.clone();
    let mut active = Vec::new();
    for (f, &slot) in fields.iter().zip(&plan.field_slots) {
        let Some(sub) = f.pat else {
            continue;
        };
        if !matches!(ctx.ast.pat(sub), Some(Pat::Wild | Pat::Name(_))) {
            let sub_ty = cur_ty.project_tuple_elem(&ctx.typed.arena, plan.total_arity, slot);
            let pos = u32::try_from(slot).unwrap_or(u32::MAX);
            active.push((pos, sub, sub_ty, f.span));
            cur_ty = cur_ty.filter_tuple_elem(
                &ctx.typed.arena,
                ctx.ast,
                ctx.interner,
                plan.total_arity,
                slot,
                sub,
            );
        }
    }
    active
}
