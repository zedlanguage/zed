//! Barrier-aware incremental cone checking (`cone-check`, Layer 2, zero dep on `zed-stage`).

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Stmt, StmtId};
use zed_types::{TypeArena, TypeId, TypeNode, is_subtype, without_atoms};
use zed_zir::{ConstVal, EdgeFact, Purity};

use crate::diag::E_TYPE_MISMATCH;
use crate::elab::lower_type_to_edge_fact;
use crate::env::{FnSig, TypeEnv};
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
use crate::narrow::narrow_condition;

/// Set of definition and expression handles blocked behind unsettled PE nodes.
#[derive(Clone, Debug, Default)]
pub struct PendingPeBarrier {
    blocked_defs: FastHashSet<DefId>,
    blocked_exprs: FastHashSet<u32>,
}

impl PendingPeBarrier {
    /// Creates an empty barrier.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    /// Marks `def` as blocked.
    pub fn block_def(&mut self, def: DefId) {
        self.blocked_defs.insert(def);
    }
    /// Releases `def`.
    pub fn unblock_def(&mut self, def: DefId) {
        self.blocked_defs.remove(&def);
    }
    /// Marks `expr` as blocked.
    pub fn block_expr(&mut self, expr: ExprId) {
        self.blocked_exprs.insert(expr.0);
    }
    /// Releases `expr`.
    pub fn unblock_expr(&mut self, expr: ExprId) {
        self.blocked_exprs.remove(&expr.0);
    }
    /// Returns `true` when `def` is blocked.
    #[must_use]
    pub fn is_def_blocked(&self, def: DefId) -> bool {
        self.blocked_defs.contains(&def)
    }
    /// Returns `true` when `expr` is blocked.
    #[must_use]
    pub fn is_expr_blocked(&self, expr: ExprId) -> bool {
        self.blocked_exprs.contains(&expr.0)
    }
    /// Returns `true` when no pending PE blockers are active.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.blocked_defs.is_empty() && self.blocked_exprs.is_empty()
    }
}

/// Immutable snapshot of settled upstream facts injected into a frontier check.
#[derive(Clone, Debug, Default)]
pub struct KnownFacts {
    /// Settled compile-time constants for definitions.
    pub const_defs: FastHashMap<DefId, ConstVal>,
    /// Settled compile-time constants for expressions.
    pub const_exprs: FastHashMap<u32, ConstVal>,
    /// Settled callable signatures.
    pub fn_sigs: FastHashMap<DefId, FnSig>,
    /// Settled callable purity classifications.
    pub fn_purity: FastHashMap<DefId, Purity>,
}

impl KnownFacts {
    /// Creates an empty fact table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
}

/// Kind of newly discovered `Check -> PE` promotion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PePromotionKind {
    /// Narrowed/evaluated exact compile-time constant.
    SingletonConstant(ConstVal),
    /// Branch condition proved statically `true` or `false`.
    StaticGuard(bool),
    /// Pure call with statically known constant arguments.
    PureCallRedex {
        /// Uniquely resolved callee definition.
        callee: DefId,
    },
}

/// Newly discovered PE candidate emitted by a frontier check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscoveredPe {
    /// Expression eligible for partial evaluation.
    pub expr: ExprId,
    /// Classification of the unlocked PE redex.
    pub kind: PePromotionKind,
    /// Source span for diagnostics.
    pub span: Span,
}

/// Unresolved upstream PE blocker encountered before checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DynamicDemand {
    /// Expression referencing the blocked entity.
    pub expr: ExprId,
    /// Blocking definition handle, if triggered by a definition reference.
    pub blocker_def: Option<DefId>,
    /// Source span of the blocked reference.
    pub span: Span,
}

/// Outcome of [`check_expr_frontier`].
#[derive(Clone, Debug, Default)]
pub struct CheckStepOutput {
    /// Checked semantic type (`None` when blocked).
    pub expr_ty: Option<TypeId>,
    /// Lowered ZIR [`EdgeFact`] (`None` when blocked).
    pub edge_fact: Option<EdgeFact>,
    /// Expression-level edge facts updated while checking this frontier.
    pub updated_facts: Vec<(ExprId, EdgeFact)>,
    /// Diagnostics emitted while checking (empty when blocked).
    pub diagnostics: Vec<DiagDoc>,
    /// Newly discovered `Check -> PE` promotions.
    pub discovered_pe: Vec<DiscoveredPe>,
    /// Pending PE blockers that prevented checking from starting.
    pub dynamic_demands: Vec<DynamicDemand>,
    /// `true` when checking was skipped due to a pending PE blocker.
    pub blocked: bool,
}

/// Decision returned by [`check_guard_frontier`] for an `if` branch guard.
#[derive(Clone, Debug)]
pub enum GuardDecision {
    /// Guard is statically `true`; `else` arm may be pruned without checking.
    TakeThen {
        /// Dead `else` expression (if present) to mark `Pruned`.
        pruned_else: Option<ExprId>,
        /// True when proven via a settled PE constant rather than narrowing.
        from_static: bool,
    },
    /// Guard is statically `false`; `then` arm may be pruned without checking.
    TakeElse {
        /// Dead `then` expression to mark `Pruned`.
        pruned_then: ExprId,
        /// True when proven via a settled PE constant rather than narrowing.
        from_static: bool,
    },
    /// Both branches remain reachable under narrowed environments.
    BothLive {
        /// Narrowed variable types valid inside `then`.
        then_narrowed: Vec<(DefId, TypeId)>,
        /// Narrowed variable types valid inside `else`.
        else_narrowed: Vec<(DefId, TypeId)>,
        /// Variables narrowed to exact singleton constants inside `then`.
        then_singletons: Vec<(DefId, ConstVal)>,
        /// Variables narrowed to exact singleton constants inside `else`.
        else_singletons: Vec<(DefId, ConstVal)>,
    },
    /// Guard depends on pending PE blockers and must wait.
    Blocked {
        /// Upstream blockers required before evaluating this guard.
        blockers: Vec<DynamicDemand>,
    },
}

/// Scans `root` iteratively for blocked expressions/definitions, stopping at blockers.
#[must_use]
pub fn find_pending_barriers(
    inp: &CheckInputs<'_>,
    bar: &PendingPeBarrier,
    root: ExprId,
) -> Vec<DynamicDemand> {
    if bar.is_empty() {
        return Vec::new();
    }
    let res = inp.resolved;
    let pick = |xs: &[DefId]| xs.iter().copied().find(|d| bar.is_def_blocked(*d));
    let ov = |o| res.overloads.get(o).and_then(|s| pick(&s.candidates));
    let mut demands = Vec::new();
    walk_expr_preorder(inp.ast, root, |eid| {
        let blocker = if bar.is_expr_blocked(eid) {
            Some(None)
        } else {
            match res.expr_resolution(eid) {
                Some(Resolution::Single(d)) if bar.is_def_blocked(*d) => Some(Some(*d)),
                Some(Resolution::Overload(o)) => ov(*o).map(Some),
                Some(Resolution::Ufcs { candidates, .. }) => pick(candidates).map(Some),
                _ => None,
            }
        };
        if let Some(blocker_def) = blocker {
            let span = inp.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            demands.push(DynamicDemand {
                expr: eid,
                blocker_def,
                span,
            });
            return false;
        }
        true
    });
    demands
}

/// Checks `target` using settled `known` facts; skips if [`find_pending_barriers`] hits.
pub fn check_expr_frontier(
    env: &mut TypeEnv,
    inp: &CheckInputs<'_>,
    known: &KnownFacts,
    bar: &PendingPeBarrier,
    target: ExprId,
    mode: CheckMode,
    fn_ctx: FnContext,
) -> CheckStepOutput {
    let dynamic_demands = find_pending_barriers(inp, bar, target);
    if !dynamic_demands.is_empty() {
        return CheckStepOutput {
            dynamic_demands,
            blocked: true,
            ..CheckStepOutput::default()
        };
    }
    seed_facts(env, inp, known, target);
    let diag_start = env.diags.len();
    let ty = match known.const_exprs.get(&target.0) {
        Some(val) => {
            let cty = const_val_to_type(&mut env.arena, val);
            env.set_expr_type(target, cty);
            cty
        }
        None => check_expr_iter(env, inp, target, mode, fn_ctx),
    };
    let fact = lower_type_to_edge_fact(&env.arena, ty);
    let span = inp.ast.expr_span(target).unwrap_or_else(Span::synthetic);
    let mk = |kind| DiscoveredPe {
        expr: target,
        kind,
        span,
    };
    let mut discovered_pe = Vec::new();
    if let Some(val) = extract_singleton_const(&env.arena, ty) {
        if let ConstVal::Bool(b) = &val {
            discovered_pe.push(mk(PePromotionKind::StaticGuard(*b)));
        }
        discovered_pe.push(mk(PePromotionKind::SingletonConstant(val)));
    } else if let Some(Expr::Call { args, .. }) = inp.ast.expr(target)
        && let Some(&callee) = env.selected_calls.get(target.0)
        && known.fn_purity.get(&callee) == Some(&Purity::Pure)
        && args.iter().all(|a| {
            a.value.is_some_and(|e| {
                let ety = env.expr_types.get(e.0);
                known.const_exprs.contains_key(&e.0)
                    || ety
                        .and_then(|&t| extract_singleton_const(&env.arena, t))
                        .is_some()
            })
        })
    {
        discovered_pe.push(mk(PePromotionKind::PureCallRedex { callee }));
    }
    CheckStepOutput {
        expr_ty: Some(ty),
        edge_fact: Some(fact.clone()),
        updated_facts: vec![(target, fact)],
        diagnostics: env.diags[diag_start..].to_vec(),
        discovered_pe,
        ..CheckStepOutput::default()
    }
}

/// Evaluates an `if` branch guard `if_expr` without checking either arm body.
pub fn check_guard_frontier(
    env: &mut TypeEnv,
    inp: &CheckInputs<'_>,
    known: &KnownFacts,
    bar: &PendingPeBarrier,
    if_expr: ExprId,
) -> GuardDecision {
    let mk_both = |tn, en, ts, es| GuardDecision::BothLive {
        then_narrowed: tn,
        else_narrowed: en,
        then_singletons: ts,
        else_singletons: es,
    };
    let (cond, tb, eb) = match inp.ast.expr(if_expr) {
        Some(Expr::If {
            cond,
            then_branch,
            else_branch,
        }) => (*cond, *then_branch, *else_branch),
        _ => return mk_both(vec![], vec![], vec![], vec![]),
    };
    let blockers = find_pending_barriers(inp, bar, cond);
    if !blockers.is_empty() {
        return GuardDecision::Blocked { blockers };
    }
    let decide = |b, from_static| match b {
        true => GuardDecision::TakeThen {
            pruned_else: eb,
            from_static,
        },
        false => GuardDecision::TakeElse {
            pruned_then: tb,
            from_static,
        },
    };
    seed_facts(env, inp, known, cond);
    if let Some(ConstVal::Bool(b)) = known.const_exprs.get(&cond.0) {
        return decide(*b, true);
    }
    let cond_ty = check_expr_iter(env, inp, cond, CheckMode::Synth, FnContext::default());
    let found = without_atoms(&mut env.arena, cond_ty);
    if !is_subtype(&env.arena, found, env.arena.bool_ty).unwrap_or(false) {
        let sp = inp.ast.expr_span(cond).unwrap_or_else(Span::synthetic);
        let msg = "`if` condition must be `bool`";
        env.push_diag(DiagDoc::error(E_TYPE_MISMATCH, sp, msg));
    }
    if cond_ty == env.arena.bool_true || cond_ty == env.arena.bool_false {
        return decide(cond_ty == env.arena.bool_true, false);
    }
    let (tu, tn, ts) = probe_branch(env, inp, cond, true);
    if tu {
        return decide(false, false);
    }
    let (eu, en, es) = probe_branch(env, inp, cond, false);
    if eu {
        return decide(true, false);
    }
    mk_both(tn, en, ts, es)
}

/// Converts a settled ZIR [`ConstVal`] into its exact singleton [`TypeId`].
#[must_use]
pub fn const_val_to_type(arena: &mut TypeArena, val: &ConstVal) -> TypeId {
    match val {
        ConstVal::Unit => arena.unit,
        ConstVal::Bool(b) => arena.bool_lit(*b),
        ConstVal::Int(n) => arena.int_singleton(n.clone()),
        ConstVal::Rat(_) => arena.rat_ty,
        ConstVal::F64(f) => arena.f64_interval(zed_domains::FloatInterval64::singleton(*f)),
        ConstVal::F32(f) => arena.f32_interval(zed_domains::FloatInterval32::singleton(*f)),
        ConstVal::Str(_) => arena.str_ty,
        ConstVal::Bytes(_) => arena.bytes_ty,
        ConstVal::Atom(sym) => arena.atom(*sym),
    }
}

/// Extracts an exact [`ConstVal`] when `ty` is a singleton constant type.
#[must_use]
pub fn extract_singleton_const(arena: &TypeArena, ty: TypeId) -> Option<ConstVal> {
    if ty == arena.unit {
        return Some(ConstVal::Unit);
    }
    if ty == arena.bool_true || ty == arena.bool_false {
        return Some(ConstVal::Bool(ty == arena.bool_true));
    }
    match arena.get(ty)? {
        TypeNode::Int(dom) => dom.interval().as_singleton().cloned().map(ConstVal::Int),
        TypeNode::Atom(sym) => Some(ConstVal::Atom(*sym)),
        _ => None,
    }
}

type ProbeOut = (bool, Vec<(DefId, TypeId)>, Vec<(DefId, ConstVal)>);

fn probe_branch(env: &mut TypeEnv, inp: &CheckInputs<'_>, cond: ExprId, pol: bool) -> ProbeOut {
    let mark = env.begin_tx();
    let prev = env.unreachable;
    narrow_condition(env, inp.ast, inp.resolved, inp.interner, cond, pol);
    let unreach = env.unreachable && !prev;
    let (mut narrowed, mut singletons) = (Vec::new(), Vec::new());
    for (def_id, &ty) in env.narrowed.iter() {
        narrowed.push((def_id, ty));
        if let Some(c) = extract_singleton_const(&env.arena, ty) {
            singletons.push((def_id, c));
        }
    }
    env.rollback_branch_narrowings(mark);
    (unreach, narrowed, singletons)
}

fn seed_facts(env: &mut TypeEnv, inp: &CheckInputs<'_>, k: &KnownFacts, root: ExprId) {
    if k.const_defs.is_empty() && k.fn_sigs.is_empty() {
        return;
    }
    walk_expr_preorder(inp.ast, root, |eid| {
        if let Some(Resolution::Single(d)) = inp.resolved.expr_resolution(eid) {
            if let Some(sig) = k.fn_sigs.get(d) {
                let fty = env.arena.func(sig.params.iter().map(|p| p.ty), sig.ret_ty);
                env.set_def_type(*d, fty);
                env.fn_sigs.insert(*d, sig.clone());
            }
            if let Some(val) = k.const_defs.get(d) {
                let cty = const_val_to_type(&mut env.arena, val);
                env.set_def_type(*d, cty);
            }
        }
        true
    });
}

fn walk_expr_preorder(ast: &AstArena, root: ExprId, mut visit: impl FnMut(ExprId) -> bool) {
    let mut s = vec![root];
    while let Some(eid) = s.pop() {
        if visit(eid) {
            push_children_rev(ast, eid, &mut s);
        }
    }
}

fn push_children_rev(ast: &AstArena, eid: ExprId, s: &mut Vec<ExprId>) {
    use Expr as E;
    let Some(expr) = ast.expr(eid) else { return };
    match expr {
        E::Unary { operand: e, .. }
        | E::Is { expr: e, .. }
        | E::Field { receiver: e, .. }
        | E::SafeField { receiver: e, .. }
        | E::ReadFacet { receiver: e, .. } => s.push(*e),
        E::Binary { lhs: a, rhs: b, .. }
        | E::InfixCall { lhs: a, rhs: b, .. }
        | E::Index {
            receiver: a,
            index: b,
        } => s.extend([*b, *a]),
        E::Range { start, end, .. } => s.extend(end.iter().copied().chain([*start])),
        E::Tuple(xs) | E::Array(xs) => s.extend(xs.iter().rev().copied()),
        E::Record(fs) => s.extend(fs.iter().rev().filter_map(|f| f.value)),
        E::Call { callee: c, args }
        | E::MethodCall {
            receiver: c, args, ..
        } => {
            s.extend(args.iter().rev().filter_map(|a| a.value).chain([*c]));
        }
        E::Lambda { params, body } => {
            s.push(*body);
            s.extend(params.iter().rev().filter_map(|p| p.default));
        }
        E::If {
            cond: c,
            then_branch: t,
            else_branch: e,
        } => {
            s.extend(e.iter().chain([t, c]).copied());
        }
        E::Else { expr, arms } => s.extend(arms.iter().rev().map(|a| a.body).chain([*expr])),
        E::Match { scrutinee, arms } => {
            for a in arms.iter().rev() {
                s.push(a.body);
                s.extend(a.guard);
            }
            s.push(*scrutinee);
        }
        E::With { base, updates } => s.extend(updates.iter().rev().map(|u| u.value).chain([*base])),
        E::For { gens, guard, body } => {
            s.extend([*body].into_iter().chain(*guard));
            s.extend(gens.iter().rev().map(|g| g.iter));
        }
        E::Block { stmts, tail } => push_block_rev(ast, stmts, *tail, s),
        _ => {}
    }
}

fn push_block_rev(ast: &AstArena, stmts: &[StmtId], tail: Option<ExprId>, s: &mut Vec<ExprId>) {
    s.extend(tail);
    for &sid in stmts.iter().rev() {
        let Some(st) = ast.stmt(sid) else { continue };
        match st {
            Stmt::Bind { value: e, .. } | Stmt::Expr(e) | Stmt::Push { value: e, .. } => s.push(*e),
            Stmt::Return(es) => s.extend(es.iter().rev().copied()),
            Stmt::Decl(did) => {
                let mut id = *did;
                while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
                    id = *decl;
                }
                let Some(d) = ast.decl(id) else { continue };
                match d {
                    Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
                        s.push(*body);
                        s.extend(params.iter().rev().filter_map(|p| p.default));
                    }
                    Decl::Bind { value: e, .. } | Decl::Push { value: e, .. } | Decl::Expr(e) => {
                        s.push(*e);
                    }
                    _ => {}
                }
            }
            Stmt::Error => {}
        }
    }
}
