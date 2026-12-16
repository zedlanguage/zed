//! ZIR `PrimOp::ParFold` planning, direct emission, and shared type-extraction
//! helpers for [`crate::elab::lower_reduce`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::par_fold_flags::{self, ParFoldFlags};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::elab::reduce_plan::{
    ParFoldCombiner, SurfaceFoldPolicy, recognize_combiner, unwrap_annotated_reduce,
};

/// Packed configuration for [`emit_zir_par_fold`].
pub(crate) struct ParFoldEmitCfg<'a> {
    pub(crate) flags: ParFoldFlags,
    pub(crate) lhs_may_atom: bool,
    pub(crate) known_empty: bool,
    pub(crate) empty_sym: SymId,
    pub(crate) out_fact: &'a EdgeFact,
    pub(crate) span: Span,
}

/// Computes `ParFoldFlags` for ZIR lowering when `lhs >< rhs` is eligible for direct
/// `PrimOp::ParFold` lowering (`Int`, `F64`, `Bool`, or known-empty `Never` carrier).
pub(crate) fn plan_zir_par_fold(
    ctx: &mut ZirLowerer<'_>,
    lhs: ExprId,
    rhs: ExprId,
    pol: SurfaceFoldPolicy,
) -> Option<ParFoldFlags> {
    let comb = recognize_combiner(ctx.ast, ctx.resolved, ctx.interner, rhs, |def_id| {
        ctx.func_ids
            .get(def_id)
            .and_then(|&fid| ctx.builder.module().intrinsic_of(fid))
    })?;
    let elem_ty = ctx
        .typed
        .expr_type(lhs)
        .and_then(|lhs_ty| extract_coll_elem_ty(&ctx.typed.arena, lhs_ty))?;
    let carrier = if elem_ty == ctx.typed.arena.never {
        par_fold_flags::carrier::AUTO
    } else {
        let elem_fact = ctx.ty_cache.lower_opt(&ctx.typed.arena, Some(elem_ty));
        carrier_for_combiner(&elem_fact.ty, comb)?
    };
    let policy = policy_code_for_carrier(pol, carrier, comb)?;
    Some(ParFoldFlags {
        op: comb.flag_op(),
        policy,
        carrier,
        empty_returns_atom: true,
    })
}

pub(crate) const fn carrier_for_combiner(ty: &ZirType, comb: ParFoldCombiner) -> Option<u8> {
    match (ty, comb) {
        (
            ZirType::Int,
            ParFoldCombiner::Add
            | ParFoldCombiner::Mul
            | ParFoldCombiner::Min
            | ParFoldCombiner::Max
            | ParFoldCombiner::BitAnd
            | ParFoldCombiner::BitOr
            | ParFoldCombiner::BitXor,
        ) => Some(par_fold_flags::carrier::INT),
        (
            ZirType::F64,
            ParFoldCombiner::Add
            | ParFoldCombiner::Mul
            | ParFoldCombiner::Min
            | ParFoldCombiner::Max,
        ) => Some(par_fold_flags::carrier::F64),
        (
            ZirType::Bool,
            ParFoldCombiner::And
            | ParFoldCombiner::Or
            | ParFoldCombiner::ParAnd
            | ParFoldCombiner::ParOr,
        ) => Some(par_fold_flags::carrier::BOOL),
        _ => None,
    }
}

pub(crate) const fn policy_code_for_carrier(
    pol: SurfaceFoldPolicy,
    carrier: u8,
    comb: ParFoldCombiner,
) -> Option<u8> {
    let f64_or_empty =
        carrier == par_fold_flags::carrier::F64 || carrier == par_fold_flags::carrier::AUTO;
    match pol {
        SurfaceFoldPolicy::Default | SurfaceFoldPolicy::CanonicalTree => {
            Some(par_fold_flags::policy::CANONICAL_TREE)
        }
        SurfaceFoldPolicy::Compensated if f64_or_empty && matches!(comb, ParFoldCombiner::Add) => {
            Some(par_fold_flags::policy::COMPENSATED_F64)
        }
        SurfaceFoldPolicy::Exact if f64_or_empty && matches!(comb, ParFoldCombiner::Add) => {
            Some(par_fold_flags::policy::EXACT_F64)
        }
        _ => None,
    }
}

/// Entry hook from `lower_expr_enter.rs` for `Expr::Annotated`: routes policy-annotated
/// reductions to `enter_zir_reduce_with_policy` and unwraps ordinary annotations.
pub(crate) fn enter_zir_annotated(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    inner: ExprId,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if let Some((pol, reduce_eid, lhs, rhs)) = unwrap_annotated_reduce(ctx.ast, ctx.interner, eid) {
        return crate::elab::lower_reduce::enter_zir_reduce_with_policy(
            ctx, reduce_eid, lhs, rhs, pol, fact, span, work,
        );
    }
    work.push(LowerStep::EnterExpr(inner));
    Ok(())
}

/// Emits `PrimOp::ParFold` directly (with `IsAnyAtom` guard only when `lhs_may_atom`).
pub(crate) fn emit_zir_par_fold(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    lhs_val: ValueId,
    cfg: &ParFoldEmitCfg<'_>,
) -> ValueId {
    if cfg.lhs_may_atom {
        let bool_fact = EdgeFact::typed(ZirType::Bool);
        let is_atom = ctx.emit_prim(reg, PrimOp::IsAnyAtom, &[lhs_val], bool_fact, cfg.span);
        let (atom_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(atom_rid, &[lhs_val]);
        let (ok_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let inner_cfg = ParFoldEmitCfg {
            lhs_may_atom: false,
            ..*cfg
        };
        let inner = emit_zir_par_fold(ctx, ok_rid, lhs_val, &inner_cfg);
        ctx.set_region_results(ok_rid, &[inner]);
        return ctx.emit_gamma(
            reg,
            is_atom,
            &[],
            &[ok_rid, atom_rid],
            cfg.out_fact,
            cfg.span,
        );
    }
    if cfg.known_empty {
        return ctx.emit_const(
            reg,
            ConstVal::Atom(cfg.empty_sym),
            EdgeFact::typed(ZirType::Atom(Some(cfg.empty_sym))),
            cfg.span,
        );
    }
    let flags_val = ctx.emit_const(
        reg,
        ConstVal::Int(Int::from(cfg.flags.encode())),
        EdgeFact::typed(ZirType::Int),
        cfg.span,
    );
    ctx.emit_prim(
        reg,
        PrimOp::ParFold,
        &[lhs_val, flags_val],
        cfg.out_fact.clone(),
        cfg.span,
    )
}

pub(crate) fn extract_elem_fact(ctx: &mut ZirLowerer<'_>, lhs_ty: TypeId) -> EdgeFact {
    let elem = extract_coll_elem_ty(&ctx.typed.arena, lhs_ty);
    ctx.ty_cache.lower_opt(&ctx.typed.arena, elem)
}

pub(crate) fn extract_coll_elem_ty(arena: &TypeArena, root: TypeId) -> Option<TypeId> {
    let mut stack = vec![root];
    let mut found: Option<TypeId> = None;
    while let Some(tid) = stack.pop() {
        let elem = match arena.get(tid) {
            Some(
                TypeNode::Array { elem, .. } | TypeNode::Range { elem, .. } | TypeNode::Set(elem),
            ) => *elem,
            Some(TypeNode::Morphism { val, .. }) => *val,
            Some(TypeNode::Atom(_) | TypeNode::Never) => continue,
            Some(TypeNode::Union(ms)) => {
                stack.extend(ms.iter().copied());
                continue;
            }
            _ => return None,
        };
        match found {
            None => found = Some(elem),
            Some(prev) if prev == elem => {}
            Some(_) => return None,
        }
    }
    found
}

pub(crate) fn type_matches_atom(arena: &TypeArena, root: TypeId, target: Option<SymId>) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match arena.get(tid) {
            Some(TypeNode::Atom(s)) if target.is_none_or(|t| *s == t) => return true,
            Some(TypeNode::Any) => return true,
            Some(TypeNode::Union(ms)) => stack.extend(ms.iter().copied()),
            _ => {}
        }
    }
    false
}

pub(crate) fn strip_empty_atom(ty: &ZirType, empty_sym: SymId) -> Option<ZirType> {
    match ty {
        ZirType::Atom(Some(s)) if *s == empty_sym => None,
        ZirType::Union(ms) => {
            let mut kept: Vec<ZirType> = ms
                .iter()
                .filter(|m| !matches!(m, ZirType::Atom(Some(s)) if *s == empty_sym))
                .cloned()
                .collect();
            match kept.len() {
                0 => None,
                1 => kept.pop(),
                _ => Some(ZirType::Union(kept)),
            }
        }
        other => Some(other.clone()),
    }
}
