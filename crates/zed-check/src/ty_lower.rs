//! Iterative AST [`zed_syntax::ast::Type`] -> [`zed_types::TypeId`] lowering
//! and fixed-width integer/float range refinements (`u8`..`u64`, `i8`..`i64`,
//! `int[0..=255]`, `f64[0.0..=1.0]`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId, RangeKind, Type as AstType, TypeId as AstTypeId};
use zed_types::TypeId;

use crate::coll_ops::check_annotation_key_type;
use crate::diag::E_UNKNOWN_TYPE;
use crate::env::TypeEnv;
use crate::lit::{RangeSpec, lower_bounded_arrow, lower_range_refinement};
pub use crate::lit::{
    eval_const_f64, eval_const_int, lower_builtin_type_name, parse_float_lexeme,
    parse_float_singleton, parse_int_lexeme,
};
use crate::record::{StructLowerPlan, collect_raw_fields, finish_struct_lowering};
use crate::where_refine::{
    lower_type_refinements, merge_and_refinements, propagate_alias_refinement,
    propagate_container_refinement,
};

enum LowerStep {
    Enter(AstTypeId),
    FinishAlias(DefId, AstTypeId, AstTypeId),
    FinishRefine(AstTypeId),
    FinishStruct(StructLowerPlan),
    FinishRecord(Vec<SymId>),
    FinishAtomApply(SymId, Vec<Option<SymId>>),
    FinishArray(AstTypeId),
    FinishPtr,
    FinishSizedArray(AstTypeId),
    FinishSet(Span, AstTypeId),
    FinishMap(Span, bool),
    FinishRangeType,
    FinishTuple(usize, AstTypeId),
    FinishNot,
    FinishAnd(AstTypeId, Vec<AstTypeId>, Span),
    FinishOr(usize),
    FinishDiff,
    FinishArrow(usize, bool, Span),
    FinishBoundedArrow(Span),
    FinishBiMap(Span),
    FinishRange(Option<ExprId>, RangeKind, Option<ExprId>, Span),
}

struct LowerCtx<'a> {
    env: &'a mut TypeEnv,
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a Interner,
    subst: Option<&'a FastHashMap<DefId, TypeId>>,
    active_aliases: FastHashSet<DefId>,
    work: Vec<LowerStep>,
    out: Vec<TypeId>,
}
/// Iteratively lowers an AST type expression into `env.arena` without native
/// recursion (safe on arbitrarily deep nested types).
pub fn lower_type(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: AstTypeId,
) -> TypeId {
    lower_type_opt(env, ast, resolved, interner, root, None)
}
/// Iteratively lowers an AST type expression while substituting definitions in
/// `subst` (`MuVar(i)` placeholders or formal type parameters).
pub(crate) fn lower_type_with_subst(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: AstTypeId,
    subst: &FastHashMap<DefId, TypeId>,
) -> TypeId {
    lower_type_opt(env, ast, resolved, interner, root, Some(subst))
}

fn lower_type_opt(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: AstTypeId,
    subst: Option<&FastHashMap<DefId, TypeId>>,
) -> TypeId {
    let _ = crate::arrow_names::extract_ast_type_shape(env, ast, resolved, interner, root);
    let mut ctx = LowerCtx {
        env,
        ast,
        resolved,
        interner,
        subst,
        active_aliases: FastHashSet::default(),
        work: vec![LowerStep::Enter(root)],
        out: Vec::new(),
    };
    while let Some(step) = ctx.work.pop() {
        step_lower(&mut ctx, step);
    }
    ctx.out.pop().unwrap_or(ctx.env.arena.never)
}
/// Iteratively lowers a registered `Decl::Struct` definition into its canonical
/// open structural record [`TypeId`] and caches [`crate::StructInfo`].
pub(crate) fn lower_struct_by_def(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    def_id: DefId,
) -> Option<TypeId> {
    if let Some(info) = env.struct_defs.get(&def_id) {
        return Some(info.record_ty);
    }
    let plan = collect_raw_fields(env, ast, Some(resolved), interner, def_id)?;
    let mut ctx = LowerCtx {
        env,
        ast,
        resolved,
        interner,
        subst: None,
        active_aliases: FastHashSet::default(),
        work: Vec::with_capacity(plan.raw_fields.len() + 1),
        out: Vec::new(),
    };
    ctx.active_aliases.insert(def_id);
    let field_asts: Vec<AstTypeId> = plan.raw_fields.iter().map(|f| f.ast_ty).collect();
    ctx.work.push(LowerStep::FinishStruct(plan));
    for tid in field_asts.into_iter().rev() {
        ctx.work.push(LowerStep::Enter(tid));
    }
    while let Some(step) = ctx.work.pop() {
        step_lower(&mut ctx, step);
    }
    ctx.out.pop()
}

fn step_lower(ctx: &mut LowerCtx<'_>, step: LowerStep) {
    match step {
        LowerStep::Enter(tid) => enter_ast_type(ctx, tid),
        LowerStep::FinishAlias(def_id, alias_ast, use_tid) => {
            ctx.active_aliases.remove(&def_id);
            let lowered = ctx.out.last().copied().unwrap_or(ctx.env.arena.never);
            ctx.env.lowered_aliases.insert(def_id, lowered);
            let sp = ctx.ast.type_span(use_tid).unwrap_or_else(Span::synthetic);
            if let Some(slot) = ctx.out.last_mut() {
                *slot = propagate_alias_refinement(
                    ctx.env,
                    def_id,
                    (Some(alias_ast), use_tid),
                    lowered,
                    sp,
                );
            }
        }
        LowerStep::FinishRefine(tid) => {
            let base = ctx.out.pop().unwrap_or(ctx.env.arena.never);
            let out =
                lower_type_refinements(ctx.env, ctx.ast, ctx.resolved, ctx.interner, tid, base);
            ctx.out.push(ctx.env.restrict_member(tid, out));
        }
        LowerStep::FinishStruct(plan) => {
            ctx.active_aliases.remove(&plan.def_id);
            let start = ctx.out.len().saturating_sub(plan.raw_fields.len());
            let field_tys: Vec<TypeId> = ctx.out.drain(start..).collect();
            ctx.out.push(finish_struct_lowering(
                ctx.env,
                ctx.interner,
                plan,
                field_tys,
            ));
        }
        LowerStep::FinishRecord(names) => {
            let start = ctx.out.len().saturating_sub(names.len());
            let field_tys: Vec<TypeId> = ctx.out.drain(start..).collect();
            ctx.out
                .push(ctx.env.arena.record(names.into_iter().zip(field_tys)));
        }
        LowerStep::FinishAtomApply(tag, labels) => {
            let start = ctx.out.len().saturating_sub(labels.len());
            let args: Vec<TypeId> = ctx.out.drain(start..).collect();
            let ty = crate::prelude_corpus::finish_atom_apply_type(ctx.env, tag, labels, args);
            ctx.out.push(ty);
        }
        LowerStep::FinishRange(low, kind, high, span) => {
            let base = ctx.out.pop().unwrap_or(ctx.env.arena.never);
            let spec = RangeSpec {
                base,
                low,
                kind,
                high,
                span,
            };
            let r = lower_range_refinement(ctx.env, ctx.ast, ctx.resolved, ctx.interner, spec);
            ctx.out.push(r);
        }
        other => step_lower_combinator(ctx, other),
    }
}

fn step_lower_combinator(ctx: &mut LowerCtx<'_>, step: LowerStep) {
    let nev = ctx.env.arena.never;
    let ty = match step {
        LowerStep::FinishArray(_)
        | LowerStep::FinishPtr
        | LowerStep::FinishRangeType
        | LowerStep::FinishNot => {
            let elem = ctx.out.pop().unwrap_or(nev);
            match step {
                LowerStep::FinishArray(tid) => {
                    propagate_container_refinement(ctx.env, ctx.ast, tid);
                    ctx.env.arena.array(elem)
                }
                LowerStep::FinishPtr => crate::ffi::wire::lower_ffi_ptr_type(&mut ctx.env.arena),
                LowerStep::FinishRangeType => ctx.env.arena.range(elem),
                _ => ctx.env.arena.neg(elem),
            }
        }
        LowerStep::FinishSizedArray(tid) => {
            let elem = ctx.out.pop().unwrap_or(nev);
            crate::tensor::lower_sized_array_type(ctx.env, ctx.ast, ctx.interner, tid, elem)
        }
        LowerStep::FinishSet(span, tid) => {
            let elem = ctx.out.pop().unwrap_or(nev);
            check_annotation_key_type(ctx.env, ctx.interner, elem, span);
            propagate_container_refinement(ctx.env, ctx.ast, tid);
            ctx.env.arena.set(elem)
        }
        LowerStep::FinishMap(span, is_zset) => {
            let (val, key) = (ctx.out.pop().unwrap_or(nev), ctx.out.pop().unwrap_or(nev));
            crate::stream_ops::lower_zset_or_map(ctx.env, ctx.interner, key, val, is_zset, span)
        }
        LowerStep::FinishAnd(tid, children, span) => {
            let start = ctx.out.len().saturating_sub(children.len());
            let items: Vec<TypeId> = ctx.out.drain(start..).collect();
            let inter = ctx.env.arena.inter(items);
            merge_and_refinements(ctx.env, tid, &children, inter, span)
        }
        LowerStep::FinishTuple(n, _) | LowerStep::FinishOr(n) => {
            let start = ctx.out.len().saturating_sub(n);
            let items: Vec<TypeId> = ctx.out.drain(start..).collect();
            match step {
                LowerStep::FinishTuple(_, tid) => {
                    propagate_container_refinement(ctx.env, ctx.ast, tid);
                    ctx.env.arena.tuple(items)
                }
                _ => ctx.env.arena.union(items),
            }
        }
        LowerStep::FinishDiff => {
            let (without, base) = (ctx.out.pop().unwrap_or(nev), ctx.out.pop().unwrap_or(nev));
            ctx.env.arena.diff(base, without)
        }
        LowerStep::FinishBoundedArrow(span) => {
            let ret = ctx.out.pop().unwrap_or(nev);
            let upper = ctx.out.pop().unwrap_or(nev);
            let lower = ctx.out.pop().unwrap_or(nev);
            lower_bounded_arrow(ctx.env, ctx.interner, lower, upper, ret, span)
        }
        LowerStep::FinishBiMap(span) => {
            let val = ctx.out.pop().unwrap_or(nev);
            let key = ctx.out.pop().unwrap_or(nev);
            check_annotation_key_type(ctx.env, ctx.interner, key, span);
            check_annotation_key_type(ctx.env, ctx.interner, val, span);
            ctx.env.arena.bimap(key, val, true)
        }
        LowerStep::FinishArrow(param_count, partial, span) => {
            let ret = ctx.out.pop().unwrap_or(nev);
            let start = ctx.out.len().saturating_sub(param_count);
            let params: Vec<TypeId> = ctx.out.drain(start..).collect();
            if partial && params.len() == 1 {
                check_annotation_key_type(ctx.env, ctx.interner, params[0], span);
                ctx.env.arena.morphism(params[0], ret, true)
            } else {
                ctx.env.arena.func(params, ret)
            }
        }
        _ => return,
    };
    ctx.out.push(ty);
}

fn enter_ast_type(ctx: &mut LowerCtx<'_>, tid: AstTypeId) {
    let Some(ty) = ctx.ast.ty(tid) else {
        ctx.out.push(ctx.env.arena.never);
        return;
    };
    let span = ctx.ast.type_span(tid).unwrap_or_else(Span::synthetic);
    if ctx.env.has_type_refinements(ctx.ast, tid) {
        ctx.work.push(LowerStep::FinishRefine(tid));
    }
    match ty {
        AstType::Name(path) => lower_named_type(ctx, tid, path, span),
        AstType::Apply { path, args } => {
            let head = (path.len() == 1 && !is_user_type_def(ctx.resolved, tid))
                .then(|| ctx.interner.resolve(path[0]))
                .flatten();
            match (head, args.as_slice()) {
                (Some(kind @ ("Set" | "Range" | "Vec" | "Ptr" | "Stream")), [a0]) => {
                    ctx.env.resolved_builtin_spans.insert(span);
                    let finish = match kind {
                        "Set" => LowerStep::FinishSet(span, tid),
                        "Range" => LowerStep::FinishRangeType,
                        "Ptr" => LowerStep::FinishPtr,
                        _ => LowerStep::FinishArray(tid),
                    };
                    ctx.work.extend([finish, LowerStep::Enter(a0.ty)]);
                }
                (Some(kind @ ("Map" | "ZSet")), [k, v]) => {
                    ctx.env.resolved_builtin_spans.insert(span);
                    let step = LowerStep::FinishMap(span, kind == "ZSet");
                    ctx.work
                        .extend([step, LowerStep::Enter(v.ty), LowerStep::Enter(k.ty)]);
                }
                (Some(q @ ("Fixed" | "UFixed" | "Quant")), _) => {
                    ctx.env.resolved_builtin_spans.insert(span);
                    let a = &ctx.env.arena;
                    ctx.out.push(if q == "Quant" { a.f32_ty } else { a.rat_ty });
                }
                _ => lower_named_type(ctx, tid, path, span),
            }
        }
        AstType::Atom(sym) => ctx.out.push(ctx.env.arena.atom(*sym)),
        AstType::AnyAtom => ctx.out.push(ctx.env.arena.any_atom),
        AstType::Infer | AstType::Hole => ctx.out.push(ctx.env.arena.any),
        AstType::Record(fields) => {
            if fields.is_empty() {
                ctx.out.push(ctx.env.arena.any_struct);
            } else {
                let names: Vec<SymId> = fields.iter().map(|f| f.name).collect();
                ctx.work.push(LowerStep::FinishRecord(names));
                for f in fields.iter().rev() {
                    ctx.work.push(LowerStep::Enter(f.ty));
                }
            }
        }
        AstType::LitBool(b) => ctx.out.push(ctx.env.arena.bool_lit(*b)),
        AstType::LitInt { neg, text } => {
            let raw = ctx
                .interner
                .resolve(*text)
                .and_then(|s| parse_int_lexeme(s, *neg));
            ctx.out
                .push(raw.map_or(ctx.env.arena.int_ty, |v| ctx.env.arena.int_singleton(v)));
        }
        AstType::LitRat { .. } => ctx.out.push(ctx.env.arena.rat_ty),
        AstType::LitFloat { neg, text } => {
            let raw = ctx.interner.resolve(*text);
            let ty = raw.and_then(|s| parse_float_singleton(&mut ctx.env.arena, s, *neg));
            ctx.out.push(ty.unwrap_or(ctx.env.arena.f64_ty));
        }
        AstType::LitString(_) => ctx.out.push(ctx.env.arena.str_ty),
        AstType::Error => ctx.out.push(ctx.env.arena.never),
        _ => enter_compound_ast_type(ctx, tid, ty, span),
    }
}

fn enter_compound_ast_type(ctx: &mut LowerCtx<'_>, tid: AstTypeId, ty: &AstType, span: Span) {
    match ty {
        AstType::AtomApply { name, args } => {
            let labels: Vec<Option<SymId>> = args.iter().map(|a| a.name).collect();
            ctx.work.push(LowerStep::FinishAtomApply(*name, labels));
            for arg in args.iter().rev() {
                ctx.work.push(LowerStep::Enter(arg.ty));
            }
        }
        AstType::Range {
            base,
            low,
            kind,
            high,
        } => ctx.work.extend([
            LowerStep::FinishRange(*low, *kind, *high, span),
            LowerStep::Enter(*base),
        ]),
        AstType::Array(inner) => {
            let step = if ctx.ast.array_type_dims(tid).is_some() {
                LowerStep::FinishSizedArray(tid)
            } else {
                LowerStep::FinishArray(tid)
            };
            ctx.work.extend([step, LowerStep::Enter(*inner)]);
        }
        AstType::Not(inner) => ctx
            .work
            .extend([LowerStep::FinishNot, LowerStep::Enter(*inner)]),
        AstType::Tuple(items) | AstType::And(items) | AstType::Or(items) => {
            let step = match ty {
                AstType::Tuple(_) => LowerStep::FinishTuple(items.len(), tid),
                AstType::And(_) => LowerStep::FinishAnd(tid, items.clone(), span),
                _ => LowerStep::FinishOr(items.len()),
            };
            ctx.work.push(step);
            ctx.work
                .extend(items.iter().rev().copied().map(LowerStep::Enter));
        }
        AstType::Diff { base, without } => ctx.work.extend([
            LowerStep::FinishDiff,
            LowerStep::Enter(*without),
            LowerStep::Enter(*base),
        ]),
        AstType::BiMap { key, val } => ctx.work.extend([
            LowerStep::FinishBiMap(span),
            LowerStep::Enter(*val),
            LowerStep::Enter(*key),
        ]),
        AstType::Arrow {
            params,
            partial,
            ret,
        } => {
            if let Some(upper) = ctx.ast.arrow_domain_upper(tid)
                && params.len() == 1
            {
                ctx.work.extend([
                    LowerStep::FinishBoundedArrow(span),
                    LowerStep::Enter(*ret),
                    LowerStep::Enter(upper),
                    LowerStep::Enter(params[0].ty),
                ]);
                return;
            }
            ctx.work
                .push(LowerStep::FinishArrow(params.len(), *partial, span));
            ctx.work.push(LowerStep::Enter(*ret));
            for p in params.iter().rev() {
                ctx.work.push(LowerStep::Enter(p.ty));
            }
        }
        _ => {}
    }
}

fn is_user_type_def(resolved: &ResolvedUnit, tid: AstTypeId) -> bool {
    matches!(resolved.type_resolution(tid), Some(Resolution::Single(d))
        if resolved.def(*d).is_some_and(|x| !matches!(x.kind, DefKind::Prelude { .. })))
}

fn lower_named_type(ctx: &mut LowerCtx<'_>, tid: AstTypeId, path: &[SymId], span: Span) {
    if let Some(Resolution::Single(def_id)) = ctx.resolved.type_resolution(tid) {
        if let Some(subst) = ctx.subst
            && let Some(&mapped) = subst.get(def_id)
        {
            ctx.out.push(mapped);
            return;
        }
        if ctx
            .resolved
            .def(*def_id)
            .is_some_and(|d| matches!(d.kind, DefKind::TypeParam))
        {
            ctx.out.push(ctx.env.arena.any);
            return;
        }
        if let Some(&cached) = ctx.env.lowered_aliases.get(def_id) {
            let alias = ctx.env.type_aliases.get(def_id).copied();
            ctx.out.push(propagate_alias_refinement(
                ctx.env,
                *def_id,
                (alias, tid),
                cached,
                span,
            ));
            return;
        }
        if let Some(&alias_ast) = ctx.env.type_aliases.get(def_id) {
            if !ctx.active_aliases.insert(*def_id) {
                return fail_unknown_type(ctx, span, "cyclic type alias definition");
            }
            ctx.work.extend([
                LowerStep::FinishAlias(*def_id, alias_ast, tid),
                LowerStep::Enter(alias_ast),
            ]);
            return;
        }
        if ctx.active_aliases.contains(def_id) && ctx.env.struct_ast_decls.contains_key(def_id) {
            return fail_unknown_type(ctx, span, "cyclic struct type definition");
        }
    }
    if let [sym] = path
        && let Some(name) = ctx.interner.resolve(*sym)
        && let Some(prim) = crate::ffi::wire::lower_builtin_or_ffi_named_type(
            ctx.env,
            name,
            is_user_type_def(ctx.resolved, tid),
            span,
        )
    {
        ctx.out.push(prim);
        return;
    }
    let display: String = path
        .iter()
        .map(|&s| ctx.interner.resolve(s).unwrap_or("?"))
        .collect::<Vec<_>>()
        .join(".");
    fail_unknown_type(ctx, span, format!("unknown type `{display}`"));
}

fn fail_unknown_type(ctx: &mut LowerCtx<'_>, span: Span, msg: impl Into<String>) {
    ctx.env.push_diag(DiagDoc::error(E_UNKNOWN_TYPE, span, msg));
    ctx.out.push(ctx.env.arena.never);
}
