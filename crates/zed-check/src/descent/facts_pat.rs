//! Pattern structural-subterm extraction, pattern numeric-guard extraction,
//! call-argument slot mapping, and type finiteness helpers for [`super::facts`].

use zed_domains::{Interval, ScalarDomain};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{
    AstArena, BoundaryItem, CallArg, ElseArm, Expr, ExprId, IndexKey, InitTarget, MatchArm, Pat,
    PatId, RangeKind, Stmt,
};
use zed_types::{TypeArena, TypeId, TypeNode, has_negative_recursive_occurrence, is_finite_type};

use crate::descent::facts::{BodyWalker, WalkOp, push_non_tail};
use crate::descent::numeric_expr::{NumericGuard, extract_numeric_guards};
use crate::env::{FnSig, type_to_scalar_domain};

/// Structural provenance of a local variable relative to a formal parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SubtermFact {
    pub(crate) param_index: usize,
    pub(crate) strict: bool,
}

/// Argument mapped to one callee parameter slot (expression or punned `label:`).
#[derive(Clone, Copy)]
pub(crate) enum SlotArg {
    Expr(ExprId),
    Punned(SymId),
}

pub(crate) fn map_call_args_to_slots(
    callee: &FnSig,
    receiver: Option<ExprId>,
    args: &[CallArg],
) -> Vec<Option<SlotArg>> {
    let mut slots = vec![None; callee.params.len()];
    let mut next_pos = 0usize;
    if let Some(recv) = receiver
        && !slots.is_empty()
    {
        slots[0] = Some(SlotArg::Expr(recv));
        next_pos = 1;
    }
    let param_idx: Option<zed_hash::FastHashMap<SymId, usize>> =
        (callee.params.len() > 8).then(|| {
            callee
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| (p.name, i))
                .collect()
        });
    for arg in args {
        if let Some(label) = arg.label {
            let found = match &param_idx {
                Some(map) => map.get(&label).copied(),
                None => callee.params.iter().position(|p| p.name == label),
            };
            if let Some(idx) = found {
                slots[idx] = Some(match arg.value {
                    Some(e) => SlotArg::Expr(e),
                    None => SlotArg::Punned(label),
                });
            }
        } else if next_pos < slots.len() {
            slots[next_pos] = arg.value.map(SlotArg::Expr);
            next_pos += 1;
        }
    }
    slots
}

pub(crate) fn extract_param_interval(arena: &TypeArena, ty: TypeId) -> Option<Interval> {
    match type_to_scalar_domain(arena, ty) {
        ScalarDomain::Int(id) => Some(id.interval().clone()),
        _ => None,
    }
}

pub(crate) fn is_structural_descent_type(arena: &TypeArena, ty: TypeId) -> bool {
    if has_negative_recursive_occurrence(arena, ty) {
        return false;
    }
    if arena.contains_mu(ty) {
        return true;
    }
    matches!(
        arena.get(ty),
        Some(
            TypeNode::Array { .. }
                | TypeNode::Tuple(_)
                | TypeNode::Record(_)
                | TypeNode::AtomPayload { .. }
                | TypeNode::Union(_)
                | TypeNode::Set(_)
                | TypeNode::Morphism { finite: true, .. }
        )
    )
}

pub(crate) fn is_finite_collection_ty(arena: &TypeArena, ty: TypeId) -> bool {
    if is_finite_type(arena, ty) {
        return true;
    }
    matches!(
        arena.get(ty),
        Some(
            TypeNode::Array { .. }
                | TypeNode::Set(_)
                | TypeNode::Morphism { finite: true, .. }
                | TypeNode::Range { finite: true, .. }
                | TypeNode::Utf8String
                | TypeNode::Bytes
        )
    )
}

/// Iteratively extracts strictly proper structural subterm binders from a
/// `match` pattern matched against a variable carrying `base` subterm provenance.
pub(crate) fn extract_pat_subterms(
    ast: &AstArena,
    root: PatId,
    base: SubtermFact,
    out: &mut Vec<(SymId, SubtermFact)>,
) {
    let mut raw: Vec<(SymId, SubtermFact)> = Vec::new();
    let mut stack = vec![(root, base.strict)];
    while let Some((pid, strict)) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => raw.push((
                *sym,
                SubtermFact {
                    param_index: base.param_index,
                    strict,
                },
            )),
            Pat::Atom {
                fields, positional, ..
            } => {
                for &p in positional {
                    stack.push((p, true));
                }
                push_field_pat_subterms(fields, base.param_index, &mut stack, &mut raw);
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                push_field_pat_subterms(fields, base.param_index, &mut stack, &mut raw);
            }
            Pat::Tuple(items) => {
                for &p in items {
                    stack.push((p, true));
                }
            }
            Pat::List { items, rest } => {
                for &p in items {
                    stack.push((p, true));
                }
                if let Some(r) = rest {
                    raw.push((
                        *r,
                        SubtermFact {
                            param_index: base.param_index,
                            strict: strict || !items.is_empty(),
                        },
                    ));
                }
            }
            Pat::Or(alts) => {
                for &p in alts {
                    stack.push((p, strict));
                }
            }
            _ => {}
        }
    }
    for (sym, fact) in raw {
        if let Some((_, prev)) = out.iter_mut().find(|(s, _)| *s == sym) {
            prev.strict &= fact.strict;
        } else {
            out.push((sym, fact));
        }
    }
}

/// Iteratively collects every variable name bound by a pattern (for shadowing).
pub(crate) fn collect_pat_binders(ast: &AstArena, root: PatId, out: &mut Vec<SymId>) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => out.push(*sym),
            Pat::Atom {
                fields, positional, ..
            } => {
                stack.extend_from_slice(positional);
                for f in fields {
                    match f.pat {
                        Some(p) => stack.push(p),
                        None => out.push(f.name),
                    }
                }
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                for f in fields {
                    match f.pat {
                        Some(p) => stack.push(p),
                        None => out.push(f.name),
                    }
                }
            }
            Pat::Tuple(items) | Pat::Or(items) => stack.extend_from_slice(items),
            Pat::List { items, rest } => {
                stack.extend_from_slice(items);
                if let Some(r) = rest {
                    out.push(*r);
                }
            }
            _ => {}
        }
    }
}

fn push_field_pat_subterms(
    fields: &[zed_syntax::ast::PatField],
    param_index: usize,
    stack: &mut Vec<(PatId, bool)>,
    out: &mut Vec<(SymId, SubtermFact)>,
) {
    for f in fields {
        if let Some(p) = f.pat {
            stack.push((p, true));
        } else {
            out.push((
                f.name,
                SubtermFact {
                    param_index,
                    strict: true,
                },
            ));
        }
    }
}

/// Extracts integer literal/range guards from a `match` arm pattern and updates
/// `prior_negated` for subsequent fallback arms (`0 -> ...`, `_ -> ...`).
pub(crate) fn extract_pat_numeric_guards(
    ast: &AstArena,
    interner: &Interner,
    pat_id: PatId,
    var: SymId,
    arm_guards: &mut Vec<NumericGuard>,
    prior_negated: &mut Vec<NumericGuard>,
) {
    let Some(pat) = ast.pat(pat_id) else {
        return;
    };
    match pat {
        Pat::Int { neg, text } => {
            if let Some(v) = interner
                .resolve(*text)
                .and_then(|s| crate::lit::parse_int_lexeme(s, *neg))
            {
                arm_guards.push(NumericGuard::Lower {
                    var,
                    bound: v.clone(),
                });
                arm_guards.push(NumericGuard::Upper {
                    var,
                    bound: v.clone(),
                });
                prior_negated.push(NumericGuard::NeConst { var, val: v });
            }
        }
        Pat::Range { low, kind, high } => {
            if let Some(lo) = pat_int_val(ast, interner, *low) {
                arm_guards.push(NumericGuard::Lower { var, bound: lo });
            }
            if let Some(hi_pat) = high
                && let Some(hi) = pat_int_val(ast, interner, *hi_pat)
            {
                let upper = match kind {
                    RangeKind::Below => hi.sub(&Int::one()),
                    RangeKind::Through | RangeKind::Open => hi,
                };
                arm_guards.push(NumericGuard::Upper { var, bound: upper });
            }
        }
        _ => {}
    }
}

fn pat_int_val(ast: &AstArena, interner: &Interner, pid: PatId) -> Option<Int> {
    let Some(Pat::Int { neg, text }) = ast.pat(pid) else {
        return None;
    };
    interner
        .resolve(*text)
        .and_then(|s| crate::lit::parse_int_lexeme(s, *neg))
}

impl BodyWalker<'_> {
    pub(crate) fn visit_match(
        &mut self,
        scrutinee: ExprId,
        arms: &[MatchArm],
        in_tail: bool,
        stack: &mut Vec<WalkOp>,
    ) {
        let scrut_sub = self.expr_subterm_fact(scrutinee);
        let scrut_name = match self.inputs.ast.expr(scrutinee) {
            Some(Expr::Name(s)) if !self.shadowed_syms.contains(s) => Some(*s),
            _ => None,
        };
        let mut prior_g: Vec<NumericGuard> = Vec::new();
        let mut plans = Vec::with_capacity(arms.len());
        for arm in arms {
            let mut pat_g = prior_g.clone();
            let mut subs = Vec::new();
            let mut binders = Vec::new();
            collect_pat_binders(self.inputs.ast, arm.pat, &mut binders);
            if let Some(base) = scrut_sub {
                extract_pat_subterms(self.inputs.ast, arm.pat, base, &mut subs);
            }
            if let Some(var) = scrut_name {
                let mut scratch = Vec::new();
                let next_prior = if arm.guard.is_none() {
                    &mut prior_g
                } else {
                    &mut scratch
                };
                extract_pat_numeric_guards(
                    self.inputs.ast,
                    self.inputs.interner,
                    arm.pat,
                    var,
                    &mut pat_g,
                    next_prior,
                );
            }
            let mut guard_g = Vec::new();
            if let Some(ge) = arm.guard {
                extract_numeric_guards(
                    self.inputs.ast,
                    self.inputs.interner,
                    ge,
                    true,
                    &mut guard_g,
                );
            }
            plans.push((pat_g, guard_g, binders, subs, arm.guard, arm.body));
        }

        for (pat_g, guard_g, binders, subs, guard_expr, body) in plans.into_iter().rev() {
            self.push_scope_mark(stack);
            stack.push(WalkOp::ExitBranch);
            stack.push(WalkOp::Visit {
                expr: body,
                in_tail,
            });
            if !guard_g.is_empty() {
                stack.push(WalkOp::PushGuards(guard_g));
            }
            if let Some(ge) = guard_expr {
                push_non_tail(ge, stack);
            }
            stack.push(WalkOp::EnterBranch);
            if !subs.is_empty() {
                stack.push(WalkOp::PushSubterms(subs));
            }
            if !binders.is_empty() {
                self.count_distinct_binders(&binders);
                stack.push(WalkOp::ShadowSyms(binders));
            }
            if !pat_g.is_empty() {
                stack.push(WalkOp::PushGuards(pat_g));
            }
        }
        push_non_tail(scrutinee, stack);
    }

    pub(crate) fn visit_else(
        &mut self,
        expr: ExprId,
        arms: &[ElseArm],
        in_tail: bool,
        stack: &mut Vec<WalkOp>,
    ) {
        for a in arms.iter().rev() {
            let mut binders = Vec::new();
            if let Some(pid) = a.pat {
                collect_pat_binders(self.inputs.ast, pid, &mut binders);
            }
            self.push_scope_mark(stack);
            stack.push(WalkOp::Visit {
                expr: a.body,
                in_tail,
            });
            if !binders.is_empty() {
                self.count_distinct_binders(&binders);
                stack.push(WalkOp::ShadowSyms(binders));
            }
        }
        push_non_tail(expr, stack);
    }

    pub(crate) fn push_initial_stmt(
        &mut self,
        target: &InitTarget,
        value: ExprId,
        stack: &mut Vec<WalkOp>,
    ) {
        match target {
            InitTarget::Typed { name, .. } => {
                self.out.local_binding_count += 1;
                stack.push(WalkOp::ShadowSyms(vec![*name]));
                push_non_tail(value, stack);
            }
            InitTarget::Names(names) => {
                if !names.is_empty() {
                    self.count_distinct_binders(names);
                    stack.push(WalkOp::ShadowSyms(names.clone()));
                }
                push_non_tail(value, stack);
            }
            InitTarget::Indexed { name, keys } => {
                self.out.local_binding_count += 1;
                stack.push(WalkOp::ShadowSyms(vec![*name]));
                self.push_keyed_value(keys, value, stack);
            }
            InitTarget::FrameBoundary { keys, .. } => self.push_keyed_value(keys, value, stack),
        }
    }

    pub(crate) fn push_indexed_def(
        &mut self,
        name: SymId,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        stack: &mut Vec<WalkOp>,
    ) {
        self.out.local_binding_count += 1;
        stack.push(WalkOp::ShadowSyms(vec![name]));
        for b in boundaries.iter().rev() {
            push_non_tail(b.value, stack);
        }
        self.push_keyed_value(keys, value, stack);
    }

    fn push_keyed_value(&mut self, keys: &[IndexKey], value: ExprId, stack: &mut Vec<WalkOp>) {
        self.push_scope_mark(stack);
        push_non_tail(value, stack);
        for k in keys.iter().rev() {
            match k {
                IndexKey::Bound { name, iter, .. } => {
                    self.out.local_binding_count += 1;
                    stack.push(WalkOp::ShadowSyms(vec![*name]));
                    push_non_tail(*iter, stack);
                }
                IndexKey::Expr { expr, .. } => push_non_tail(*expr, stack),
            }
        }
    }
}

pub(crate) fn collect_loop_shadow_names(
    ast: &AstArena,
    body: ExprId,
    step_var: Option<SymId>,
) -> Vec<SymId> {
    let mut out = Vec::new();
    if let Some(t) = step_var {
        out.push(t);
    }
    if let Some(Expr::Block { stmts, .. }) = ast.expr(body) {
        for &sid in stmts {
            if let Some(Stmt::Initial { target, .. }) = ast.stmt(sid) {
                match target {
                    InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
                        out.push(*name);
                    }
                    InitTarget::Names(names) => out.extend(names.iter().copied()),
                    InitTarget::FrameBoundary { .. } => {}
                }
            }
        }
    }
    out
}
