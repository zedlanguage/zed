//! Transparent and opaque `where` type refinements, conservative outer domain
//! bounds, refined subtyping with repair menus, structural interface contracts,
//! and surface bracket/predicate refinement lowering (`design/04-01 §1, §4.2.7`,
//! `design/04-02 §1.2, §3.4`, `design/04-06 §9`).

#![forbid(unsafe_code)]

mod container;
mod contract;
mod normalize;
mod normalize_cmp;
mod normalize_float;
mod opaque;
mod opaque_hash;
mod predicate;
mod subtype;

use std::collections::BTreeMap;

use zed_diag::DiagDoc;
use zed_domains::IntDomain;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BracketRefineItem, DeclId, ExprId, FloatClass, Param, TypeId as AstTypeId,
    TypeWhereRefine,
};
use zed_types::{TypeId, is_subtype, without_atoms};

use self::normalize_cmp::resolve_const_bracket_word;
use self::normalize_float::{
    apply_float_class_finite, lower_cmp_refinement, lower_measure_refinement,
};
pub(crate) use self::opaque::{propagate_with_expr_refinement, record_struct_field_refinement};
pub(crate) use self::opaque_hash::{check_call_and_ctor_refinements, merge_and_refinements};
use self::predicate::ast_expr_to_where_expr;
pub use self::predicate::bind_param_refinement;
pub(crate) use self::predicate::record_bind_refinement;
use crate::diag::E_INVALID_RANGE;
use crate::env::TypeEnv;
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
use crate::lit::{RangeSpec, lower_range_refinement};

pub(crate) use self::container::{
    check_container_extra, check_refined_fn_value_escape, propagate_container_refinement,
};
pub use self::contract::{
    InterfaceContract, InterfaceFieldContract, ProviderField, ProviderModel,
    check_provider_conformance, validate_interface_defaults,
};
pub use self::normalize::{
    RefineCoercionOutcome, RefinedType, check_refine_coercion, normalize_where_refinement,
};
pub use self::opaque::{ImplicationStore, OpaqueAtom, OpaqueAtomId, OpaqueFormula};
pub use self::opaque_hash::{compute_opaque_atom_id, derive_outer_bound};
pub use self::predicate::{
    RefinementScope, WhereBinOp, WhereExpr, WhereUnaryOp, validate_refinement_scope,
};
pub use self::subtype::{
    RefinementFailure, RepairKind, RepairOption, are_refined_disjoint, check_refined_subtype,
    refined_cover_base,
};
pub(crate) use self::subtype::{
    check_extra_refinement, check_struct_field_default_refinement, resolve_expr_extra_refinement,
};

/// Permanent diagnostic code for forward references in parameter/struct/interface
/// refinement lists (`design/04-02 §1.2.3`).
pub const E_WHERE_FORWARD_REF: &str = "E_WHERE_FORWARD_REF";
/// Permanent diagnostic code for unproved refined subtyping (always paired with
/// runtime guard / `.refine(p)` repair options alongside proof options, `design/04-06 §9`).
pub const E_WHERE_REFINEMENT_UNPROVED: &str = "E_WHERE_REFINEMENT_UNPROVED";
/// Permanent diagnostic code for statically refuted `x.refine(p)` coercions (`design/04-02 §1.2`).
pub const E_WHERE_ALWAYS_FAILING: &str = "E_WHERE_ALWAYS_FAILING";
/// Permanent diagnostic code for invalid refinement predicates (e.g. non-positive modulus).
pub const E_WHERE_INVALID_PREDICATE: &str = "E_WHERE_INVALID_PREDICATE";
/// Permanent diagnostic code for violated structural interface contracts (`design/04-01 §4.2.7`).
pub const E_INTERFACE_CONTRACT_VIOLATION: &str = "E_INTERFACE_CONTRACT_VIOLATION";

/// Checked opaque `where` clause attached to a surface refined type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WhereClauseCheck {
    pub(crate) binder: Option<SymId>,
    pub(crate) pred_expr: ExprId,
    pub(crate) refined: RefinedType,
    pub(crate) span: Span,
}

/// Residual non-transparent refinement constraints attached to a lowered AST type.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ExtraRefinement {
    pub(crate) len_domain: Option<IntDomain>,
    pub(crate) card_domain: Option<IntDomain>,
    pub(crate) num_domain: Option<IntDomain>,
    pub(crate) den_domain: Option<IntDomain>,
    pub(crate) where_clauses: Vec<WhereClauseCheck>,
    pub(crate) field_refines: BTreeMap<Vec<SymId>, ExtraRefinement>,
    pub(crate) elem_refine: Option<Box<ExtraRefinement>>,
    pub(crate) tuple_refines: BTreeMap<usize, ExtraRefinement>,
}

impl ExtraRefinement {
    #[must_use]
    pub(crate) fn is_empty(&self) -> bool {
        self.len_domain.is_none()
            && self.card_domain.is_none()
            && self.num_domain.is_none()
            && self.den_domain.is_none()
            && self.where_clauses.is_empty()
            && self.field_refines.is_empty()
            && self.elem_refine.is_none()
            && self.tuple_refines.is_empty()
    }

    #[must_use]
    pub(crate) fn scalar_only(&self) -> Self {
        Self {
            len_domain: self.len_domain.clone(),
            card_domain: self.card_domain.clone(),
            num_domain: self.num_domain.clone(),
            den_domain: self.den_domain.clone(),
            where_clauses: self.where_clauses.clone(),
            field_refines: BTreeMap::new(),
            elem_refine: None,
            tuple_refines: BTreeMap::new(),
        }
    }

    pub(crate) fn merge_scalar(&mut self, other: Self) -> bool {
        if !meet_opt_dom(&mut self.len_domain, other.len_domain)
            || !meet_opt_dom(&mut self.card_domain, other.card_domain)
            || !meet_opt_dom(&mut self.num_domain, other.num_domain)
            || !meet_opt_dom(&mut self.den_domain, other.den_domain)
            || self.where_clauses.iter().any(|a| {
                other
                    .where_clauses
                    .iter()
                    .any(|b| a.refined.opaque.and(&b.refined.opaque).is_bottom())
            })
        {
            return false;
        }
        self.where_clauses.extend(other.where_clauses);
        true
    }

    pub(crate) fn merge(&mut self, other: Self) -> bool {
        self::container::merge_extra_refinement(self, other)
    }
}

pub(super) fn meet_opt_dom(dst: &mut Option<IntDomain>, src: Option<IntDomain>) -> bool {
    let Some(rhs) = src else {
        return true;
    };
    match dst.take() {
        None => {
            *dst = Some(rhs);
            true
        }
        Some(lhs) => match lhs.meet(&rhs, zed_num::DEFAULT_CRT_MAX_BITS) {
            Ok(Some(tight)) => {
                *dst = Some(tight);
                true
            }
            Ok(None) => {
                *dst = Some(lhs);
                false
            }
            Err(_) => {
                *dst = Some(lhs);
                true
            }
        },
    }
}

/// Lowers all bracket and `where` refinements attached to `tid` onto `base`.
pub(crate) fn lower_type_refinements(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    tid: AstTypeId,
    base: TypeId,
) -> TypeId {
    let mut cur = base;
    let mut extra = env.refined_metas.get(&tid).cloned().unwrap_or_default();
    if let Some(groups) = ast.type_bracket_refines(tid) {
        for group in groups {
            let is_range_union = group.len() > 1
                && group.iter().all(|it| {
                    matches!(
                        it,
                        BracketRefineItem::Range { .. } | BracketRefineItem::UnknownWord { .. }
                    )
                });
            if is_range_union {
                let mut members = Vec::with_capacity(group.len());
                for &item in group {
                    members.push(apply_bracket_item(
                        env, ast, resolved, interner, cur, item, &mut extra,
                    ));
                }
                cur = env.arena.union(members);
            } else {
                for &item in group {
                    cur = apply_bracket_item(env, ast, resolved, interner, cur, item, &mut extra);
                }
            }
        }
    }
    if let Some(wrs) = ast.type_where_refines(tid) {
        for &wr in wrs {
            cur = apply_where_refine(env, ast, resolved, interner, cur, wr, &mut extra);
        }
    }
    if !extra.is_empty() {
        env.refined_metas.insert(tid, extra);
    }
    cur
}

fn apply_bracket_item(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    base: TypeId,
    item: BracketRefineItem,
    extra: &mut ExtraRefinement,
) -> TypeId {
    match item {
        BracketRefineItem::Cmp { op, rhs, span, .. } => {
            lower_cmp_refinement(env, ast, resolved, interner, base, (op, rhs, span))
        }
        BracketRefineItem::FloatClass {
            class: FloatClass::Finite,
            span,
        } => match apply_float_class_finite(&mut env.arena, base) {
            Some(ty) if !zed_types::is_empty(&env.arena, ty).unwrap_or(false) => ty,
            Some(_) => push_invalid_range(env, span, "empty floating-point `[finite]` refinement"),
            None => push_invalid_range(
                env,
                span,
                "`[finite]` float-class refinement requires a floating-point base type (`f16`, `bf16`, `f32`, or `f64`)",
            ),
        },
        BracketRefineItem::Measure {
            measure,
            constraint,
            span,
        } => lower_measure_refinement(
            env, ast, resolved, interner, base, measure, constraint, span, extra,
        ),
        BracketRefineItem::Range {
            low,
            kind,
            high,
            span,
        } => lower_range_refinement(
            env,
            ast,
            resolved,
            interner,
            RangeSpec {
                base,
                low,
                kind,
                high,
                span,
            },
        ),
        BracketRefineItem::UnknownWord { name, span } => {
            if let Some(ty) = resolve_const_bracket_word(env, base, name, span) {
                return ty;
            }
            let word = interner.resolve(name).unwrap_or("?");
            push_invalid_range(
                env,
                span,
                &format!(
                    "unknown bracket refinement word `{word}`; valid forms are measures (`len`, `card`, `num`, `den`), `finite`, comparison bounds (`> 0`, `x <= 5`), or ranges (`0..=10`); use `where` for general predicates"
                ),
            )
        }
    }
}

fn apply_where_refine(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    base: TypeId,
    wr: TypeWhereRefine,
    extra: &mut ExtraRefinement,
) -> TypeId {
    let inputs = CheckInputs {
        ast,
        resolved,
        interner,
        source: None,
    };
    let mark = env.begin_tx();
    if let Some(binder) = wr.binder
        && let Some(def_id) = env.binder_def(binder, wr.span)
    {
        env.set_def_type(def_id, base);
        env.bind_scope_sym(binder, def_id);
    }
    let pred_ty = check_expr_iter(
        env,
        &inputs,
        wr.pred,
        CheckMode::Synth,
        FnContext::default(),
    );
    let pure_pred = without_atoms(&mut env.arena, pred_ty);
    let pred_is_bool = is_subtype(&env.arena, pure_pred, env.arena.bool_ty).unwrap_or(false);
    if !pred_is_bool {
        env.push_diag(DiagDoc::error(
            E_WHERE_INVALID_PREDICATE,
            wr.span,
            "`where` refinement predicate must have type `bool`",
        ));
    }
    env.rollback_branch_narrowings(mark);
    if !pred_is_bool {
        return base;
    }
    let Some(binder) = wr.binder else {
        return base;
    };
    let Some(where_expr) = ast_expr_to_where_expr(env, ast, resolved, interner, wr.pred) else {
        return base;
    };
    match normalize_where_refinement(&mut env.arena, interner, base, binder, &where_expr, wr.span) {
        Ok(refined) => {
            if let Some(ld) = refined.len_domain.clone()
                && !meet_opt_dom(&mut extra.len_domain, Some(ld))
            {
                return push_invalid_range(env, wr.span, "empty `len` refinement");
            }
            let next_base = refined.base;
            if !refined.opaque.is_top() {
                if extra
                    .where_clauses
                    .iter()
                    .any(|c| c.refined.opaque.and(&refined.opaque).is_bottom())
                {
                    return push_invalid_range(env, wr.span, "contradictory `where` refinement");
                }
                extra.where_clauses.push(WhereClauseCheck {
                    binder: Some(binder),
                    pred_expr: wr.pred,
                    refined,
                    span: wr.span,
                });
            }
            next_base
        }
        Err(diag) => {
            env.push_diag(*diag);
            env.arena.never
        }
    }
}

pub(super) fn push_invalid_range(env: &mut TypeEnv, span: Span, msg: &str) -> TypeId {
    env.push_diag(DiagDoc::error(E_INVALID_RANGE, span, msg));
    env.arena.never
}

/// Records parameter and return residual refinements for callable `def_id`.
pub fn record_callable_refinements(
    env: &mut TypeEnv,
    def_id: DefId,
    params: &[Param],
    param_offset: usize,
    ret_ty_ast: Option<AstTypeId>,
) {
    for (i, p) in params.iter().enumerate() {
        if let Some(tid) = p.ty
            && let Some(ex) = env.refined_metas.get(&tid).cloned()
        {
            env.param_refined.insert((def_id, i + param_offset), ex);
        }
    }
    if let Some(rtid) = ret_ty_ast
        && let Some(ex) = env.refined_metas.get(&rtid).cloned()
    {
        env.fn_ret_refined.insert(def_id, ex);
    }
}

/// Checks and propagates residual refinements for a top-level `Bind` declaration.
pub fn check_bind_refinement(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    bind_def: Option<DefId>,
    (ty_ast, val_expr, val_ty, span, ann_span): (
        Option<AstTypeId>,
        ExprId,
        TypeId,
        Span,
        Option<Span>,
    ),
) {
    let vspan = inputs.ast.expr_span(val_expr).unwrap_or(span);
    let ann_ex = ty_ast.and_then(|tid| env.refined_metas.get(&tid).cloned());
    if let Some(ref ex) = ann_ex {
        check_extra_refinement(env, inputs, ex, val_expr, val_ty, vspan, ann_span);
    }
    check_refined_fn_value_escape(env, inputs, val_expr, vspan, ann_span);
    if let Some(def_id) = bind_def
        && let Some(ex) = ann_ex.or_else(|| resolve_expr_extra_refinement(env, inputs, val_expr))
    {
        env.def_refined.insert(def_id, ex);
    }
}

pub(crate) fn finish_bind_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    target_count: usize,
    val: (Option<AstTypeId>, ExprId, TypeId, Span, Option<Span>),
) {
    let bind_def = (target_count == 1)
        .then(|| inputs.resolved.decl_def(decl_id))
        .flatten();
    check_bind_refinement(env, inputs, bind_def, val);
    if let Some(def_id) = bind_def {
        env.set_def_type(def_id, val.2);
        env.orders.bind_def_from_expr(def_id, val.1);
    }
}

/// Checks a callable body or return expression against the return residual refinement of `fn_def`.
pub fn check_fn_ret_refinement(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    fn_def: Option<DefId>,
    body: ExprId,
    body_ty: TypeId,
    body_span: Span,
    ret_span: Span,
) {
    if let Some(fdef) = fn_def
        && let Some(ex) = env.fn_ret_refined.get(&fdef).cloned()
    {
        check_extra_refinement(env, inputs, &ex, body, body_ty, body_span, Some(ret_span));
    }
    check_refined_fn_value_escape(env, inputs, body, body_span, Some(ret_span));
}

/// Propagates a lowered type-alias's [`ExtraRefinement`] to `alias_def` and `use_tid`,
/// rejecting contradictory stacked refinements with `E_INVALID_RANGE`.
pub(crate) fn propagate_alias_refinement(
    env: &mut TypeEnv,
    alias_def: DefId,
    (alias_ast, use_tid): (Option<AstTypeId>, AstTypeId),
    lowered: TypeId,
    span: Span,
) -> TypeId {
    let incoming = if let Some(ex) = alias_ast.and_then(|a| env.refined_metas.get(&a).cloned()) {
        env.alias_refined.insert(alias_def, ex.clone());
        Some(ex)
    } else {
        env.alias_refined.get(&alias_def).cloned()
    };
    let Some(ex) = incoming else {
        return lowered;
    };
    if let Some(prev) = env.refined_metas.get_mut(&use_tid) {
        if !prev.merge(ex) {
            return push_invalid_range(env, span, "contradictory stacked type refinement");
        }
    } else {
        env.refined_metas.insert(use_tid, ex);
    }
    lowered
}
