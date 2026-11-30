//! Iterative AST [`zed_syntax::ast::Type`] -> [`zed_types::TypeId`] lowering
//! and fixed-width integer/float range refinements (`u8`..`u64`, `i8`..`i64`,
//! `int[0..=255]`, `f64[0.0..=1.0]`).

use zed_diag::DiagDoc;
use zed_domains::{Bound, Interval};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId, RangeKind, Type as AstType, TypeId as AstTypeId};
use zed_types::{TypeArena, TypeId};

use crate::diag::E_UNKNOWN_TYPE;
use crate::env::TypeEnv;
use crate::lit::{RangeSpec, lower_range_refinement};
pub use crate::lit::{
    eval_const_f64, eval_const_int, parse_float_lexeme, parse_float_singleton, parse_int_lexeme,
};
use crate::record::{StructLowerPlan, collect_raw_struct_fields, finish_struct_lowering};

enum LowerStep {
    Enter(AstTypeId),
    FinishAlias(DefId),
    FinishStruct(StructLowerPlan),
    FinishRecord(Vec<SymId>),
    FinishAtomApply(SymId, usize),
    FinishArray,
    FinishSet,
    FinishTuple(usize),
    FinishNot,
    FinishAnd(usize),
    FinishOr(usize),
    FinishDiff,
    FinishArrow {
        param_count: usize,
        partial: bool,
    },
    FinishRange {
        low: Option<ExprId>,
        kind: RangeKind,
        high: Option<ExprId>,
        span: Span,
    },
}

struct LowerCtx<'a> {
    env: &'a mut TypeEnv,
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a Interner,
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
    let mut ctx = LowerCtx {
        env,
        ast,
        resolved,
        interner,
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
    let plan = collect_raw_struct_fields(env, ast, interner, def_id)?;
    let mut ctx = LowerCtx {
        env,
        ast,
        resolved,
        interner,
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
        LowerStep::FinishAlias(def_id) => {
            ctx.active_aliases.remove(&def_id);
            let lowered = ctx.out.last().copied().unwrap_or(ctx.env.arena.never);
            ctx.env.lowered_aliases.insert(def_id, lowered);
        }
        LowerStep::FinishStruct(plan) => {
            ctx.active_aliases.remove(&plan.def_id);
            let start = ctx.out.len().saturating_sub(plan.raw_fields.len());
            let field_tys: Vec<TypeId> = ctx.out.drain(start..).collect();
            let rec_ty = finish_struct_lowering(ctx.env, ctx.interner, plan, field_tys);
            ctx.out.push(rec_ty);
        }
        LowerStep::FinishRecord(names) => {
            let start = ctx.out.len().saturating_sub(names.len());
            let field_tys: Vec<TypeId> = ctx.out.drain(start..).collect();
            let rec_ty = ctx.env.arena.record(names.into_iter().zip(field_tys));
            ctx.out.push(rec_ty);
        }
        LowerStep::FinishAtomApply(tag, n) => {
            let start = ctx.out.len().saturating_sub(n);
            let args: Vec<TypeId> = ctx.out.drain(start..).collect();
            let payload = match args.as_slice() {
                [] => ctx.env.arena.any,
                [only] => *only,
                _ => ctx.env.arena.tuple(args),
            };
            let ty = ctx.env.arena.atom_payload(tag, payload);
            ctx.out.push(ty);
        }
        LowerStep::FinishRange {
            low,
            kind,
            high,
            span,
        } => {
            let base = ctx.out.pop().unwrap_or(ctx.env.arena.never);
            let spec = RangeSpec {
                base,
                low,
                kind,
                high,
                span,
            };
            let refined = lower_range_refinement(ctx.env, ctx.ast, ctx.interner, spec);
            ctx.out.push(refined);
        }
        other => step_lower_combinator(ctx, other),
    }
}

fn step_lower_combinator(ctx: &mut LowerCtx<'_>, step: LowerStep) {
    match step {
        LowerStep::FinishArray => {
            let elem = ctx.out.pop().unwrap_or(ctx.env.arena.never);
            let ty = ctx.env.arena.array(elem);
            ctx.out.push(ty);
        }
        LowerStep::FinishSet => {
            let elem = ctx.out.pop().unwrap_or(ctx.env.arena.never);
            let ty = ctx.env.arena.set(elem);
            ctx.out.push(ty);
        }
        LowerStep::FinishTuple(n) => {
            let start = ctx.out.len().saturating_sub(n);
            let items: Vec<TypeId> = ctx.out.drain(start..).collect();
            let ty = ctx.env.arena.tuple(items);
            ctx.out.push(ty);
        }
        LowerStep::FinishNot => {
            let inner = ctx.out.pop().unwrap_or(ctx.env.arena.never);
            let ty = ctx.env.arena.neg(inner);
            ctx.out.push(ty);
        }
        LowerStep::FinishAnd(n) => {
            let start = ctx.out.len().saturating_sub(n);
            let items: Vec<TypeId> = ctx.out.drain(start..).collect();
            let ty = ctx.env.arena.inter(items);
            ctx.out.push(ty);
        }
        LowerStep::FinishOr(n) => {
            let start = ctx.out.len().saturating_sub(n);
            let items: Vec<TypeId> = ctx.out.drain(start..).collect();
            let ty = ctx.env.arena.union(items);
            ctx.out.push(ty);
        }
        LowerStep::FinishDiff => {
            let without = ctx.out.pop().unwrap_or(ctx.env.arena.never);
            let base = ctx.out.pop().unwrap_or(ctx.env.arena.never);
            let ty = ctx.env.arena.diff(base, without);
            ctx.out.push(ty);
        }
        LowerStep::FinishArrow {
            param_count,
            partial,
        } => {
            let ret = ctx.out.pop().unwrap_or(ctx.env.arena.never);
            let start = ctx.out.len().saturating_sub(param_count);
            let params: Vec<TypeId> = ctx.out.drain(start..).collect();
            let ty = if partial && params.len() == 1 {
                ctx.env.arena.morphism(params[0], ret, true)
            } else {
                ctx.env.arena.func(params, ret)
            };
            ctx.out.push(ty);
        }
        _ => {}
    }
}

fn enter_ast_type(ctx: &mut LowerCtx<'_>, tid: AstTypeId) {
    let Some(ty) = ctx.ast.ty(tid) else {
        ctx.out.push(ctx.env.arena.never);
        return;
    };
    let span = ctx.ast.type_span(tid).unwrap_or_else(Span::synthetic);
    match ty {
        AstType::Name(path) => lower_named_type(ctx, tid, path, span),
        AstType::Apply { path, args } => {
            if path.len() == 1 && ctx.interner.resolve(path[0]) == Some("Set") && args.len() == 1 {
                ctx.work.push(LowerStep::FinishSet);
                ctx.work.push(LowerStep::Enter(args[0].ty));
            } else {
                lower_named_type(ctx, tid, path, span);
            }
        }
        AstType::Atom(sym) => ctx.out.push(ctx.env.arena.atom(*sym)),
        AstType::AnyAtom => ctx.out.push(ctx.env.arena.any_atom),
        AstType::Infer => ctx.out.push(ctx.env.arena.any),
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
            let ty = ctx
                .interner
                .resolve(*text)
                .and_then(|s| parse_int_lexeme(s, *neg))
                .map_or(ctx.env.arena.int_ty, |v| ctx.env.arena.int_singleton(v));
            ctx.out.push(ty);
        }
        AstType::LitRat { .. } => ctx.out.push(ctx.env.arena.rat_ty),
        AstType::LitFloat { neg, text } => {
            let ty = ctx
                .interner
                .resolve(*text)
                .and_then(|s| parse_float_singleton(&mut ctx.env.arena, s, *neg))
                .unwrap_or(ctx.env.arena.f64_ty);
            ctx.out.push(ty);
        }
        AstType::LitString(_) => ctx.out.push(ctx.env.arena.str_ty),
        AstType::Error => ctx.out.push(ctx.env.arena.never),
        _ => enter_compound_ast_type(ctx, ty, span),
    }
}

fn enter_compound_ast_type(ctx: &mut LowerCtx<'_>, ty: &AstType, span: Span) {
    match ty {
        AstType::AtomApply { name, args } => {
            ctx.work.push(LowerStep::FinishAtomApply(*name, args.len()));
            for arg in args.iter().rev() {
                ctx.work.push(LowerStep::Enter(arg.ty));
            }
        }
        AstType::Range {
            base,
            low,
            kind,
            high,
        } => {
            ctx.work.push(LowerStep::FinishRange {
                low: *low,
                kind: *kind,
                high: *high,
                span,
            });
            ctx.work.push(LowerStep::Enter(*base));
        }
        AstType::Array(inner) => {
            ctx.work.push(LowerStep::FinishArray);
            ctx.work.push(LowerStep::Enter(*inner));
        }
        AstType::Not(inner) => {
            ctx.work.push(LowerStep::FinishNot);
            ctx.work.push(LowerStep::Enter(*inner));
        }
        AstType::Tuple(items) => {
            ctx.work.push(LowerStep::FinishTuple(items.len()));
            for &item in items.iter().rev() {
                ctx.work.push(LowerStep::Enter(item));
            }
        }
        AstType::And(items) => {
            ctx.work.push(LowerStep::FinishAnd(items.len()));
            for &item in items.iter().rev() {
                ctx.work.push(LowerStep::Enter(item));
            }
        }
        AstType::Or(items) => {
            ctx.work.push(LowerStep::FinishOr(items.len()));
            for &item in items.iter().rev() {
                ctx.work.push(LowerStep::Enter(item));
            }
        }
        AstType::Diff { base, without } => {
            ctx.work.push(LowerStep::FinishDiff);
            ctx.work.push(LowerStep::Enter(*without));
            ctx.work.push(LowerStep::Enter(*base));
        }
        AstType::Arrow {
            params,
            partial,
            ret,
        } => {
            ctx.work.push(LowerStep::FinishArrow {
                param_count: params.len(),
                partial: *partial,
            });
            ctx.work.push(LowerStep::Enter(*ret));
            for p in params.iter().rev() {
                ctx.work.push(LowerStep::Enter(p.ty));
            }
        }
        _ => {}
    }
}

fn lower_named_type(ctx: &mut LowerCtx<'_>, tid: AstTypeId, path: &[SymId], span: Span) {
    if let Some(Resolution::Single(def_id)) = ctx.resolved.type_resolution(tid) {
        if let Some(&cached) = ctx.env.lowered_aliases.get(def_id) {
            ctx.out.push(cached);
            return;
        }
        if let Some(&alias_ast) = ctx.env.type_aliases.get(def_id) {
            if !ctx.active_aliases.insert(*def_id) {
                ctx.env.push_diag(DiagDoc::error(
                    E_UNKNOWN_TYPE,
                    span,
                    "cyclic type alias definition",
                ));
                ctx.out.push(ctx.env.arena.never);
                return;
            }
            ctx.work.push(LowerStep::FinishAlias(*def_id));
            ctx.work.push(LowerStep::Enter(alias_ast));
            return;
        }
        if ctx.env.struct_ast_decls.contains_key(def_id) {
            if !ctx.active_aliases.insert(*def_id) {
                ctx.env.push_diag(DiagDoc::error(
                    E_UNKNOWN_TYPE,
                    span,
                    "cyclic struct type definition",
                ));
                ctx.out.push(ctx.env.arena.never);
                return;
            }
            if let Some(plan) = collect_raw_struct_fields(ctx.env, ctx.ast, ctx.interner, *def_id) {
                let field_asts: Vec<AstTypeId> = plan.raw_fields.iter().map(|f| f.ast_ty).collect();
                ctx.work.push(LowerStep::FinishStruct(plan));
                for f_tid in field_asts.into_iter().rev() {
                    ctx.work.push(LowerStep::Enter(f_tid));
                }
                return;
            }
            ctx.active_aliases.remove(def_id);
        }
    }
    if path.len() == 1
        && let Some(name) = ctx.interner.resolve(path[0])
        && let Some(prim) = lower_builtin_type_name(&mut ctx.env.arena, name)
    {
        ctx.out.push(prim);
        return;
    }
    let display = path
        .iter()
        .map(|&s| ctx.interner.resolve(s).unwrap_or("?"))
        .collect::<Vec<_>>()
        .join(".");
    ctx.env.push_diag(DiagDoc::error(
        E_UNKNOWN_TYPE,
        span,
        format!("unknown type `{display}`"),
    ));
    ctx.out.push(ctx.env.arena.never);
}

/// Maps every R1 built-in primitive and fixed-width refined integer name to its
/// canonical [`TypeId`].
#[must_use]
pub fn lower_builtin_type_name(arena: &mut TypeArena, name: &str) -> Option<TypeId> {
    match name {
        "int" => Some(arena.int_ty),
        "rat" => Some(arena.rat_ty),
        "f16" => Some(arena.f16_ty),
        "bf16" => Some(arena.bf16_ty),
        "f32" => Some(arena.f32_ty),
        "f64" => Some(arena.f64_ty),
        "bool" => Some(arena.bool_ty),
        "Utf8String" | "String" => Some(arena.str_ty),
        "Bytes" => Some(arena.bytes_ty),
        "Unit" => Some(arena.unit),
        "Never" | "never" => Some(arena.never),
        "Any" | "any" => Some(arena.any),
        "Float" => Some(arena.union([arena.f16_ty, arena.bf16_ty, arena.f32_ty, arena.f64_ty])),
        "Num" => Some(arena.union([
            arena.int_ty,
            arena.rat_ty,
            arena.f16_ty,
            arena.bf16_ty,
            arena.f32_ty,
            arena.f64_ty,
        ])),
        "u8" => Some(arena.int_interval(Interval::from_i64(0, i64::from(u8::MAX)))),
        "u16" => Some(arena.int_interval(Interval::from_i64(0, i64::from(u16::MAX)))),
        "u32" => Some(arena.int_interval(Interval::from_i64(0, i64::from(u32::MAX)))),
        "u64" => Some(arena.int_interval(Interval::closed(
            Bound::Finite(Int::zero()),
            Bound::Finite(Int::from(u64::MAX)),
        ))),
        "i8" => {
            Some(arena.int_interval(Interval::from_i64(i64::from(i8::MIN), i64::from(i8::MAX))))
        }
        "i16" => {
            Some(arena.int_interval(Interval::from_i64(i64::from(i16::MIN), i64::from(i16::MAX))))
        }
        "i32" => {
            Some(arena.int_interval(Interval::from_i64(i64::from(i32::MIN), i64::from(i32::MAX))))
        }
        "i64" => Some(arena.int_interval(Interval::from_i64(i64::MIN, i64::MAX))),
        _ => None,
    }
}
