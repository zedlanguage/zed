//! Pure R1 constant and checked-call partial evaluator (`r1-pe-eval`) metered
//! strictly by [`crate::StageLimits`] `(W, M)` with content-addressed BLAKE3
//! memoization and `zed-kernel` value interop.

use zed_check::elab::{parse_rat_lit, unescape_string_lit};
use zed_hash::{Digest, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_kernel::BuiltinAtoms;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, Decl, DeclId, Expr, ExprId, Stmt, UnaryOp};
use zed_zir::{ConstVal, Purity};

use crate::StageLimits;
use crate::ast_walk::unwrap_decl_id;
use crate::eval_memo::CallMemo;
pub(crate) use crate::eval_ops::EvalBudget;
use crate::eval_ops::{ScopeFrames, parse_float_const, parse_int_const};
use crate::eval_r1_call::{
    check_call_frame_bubbles, enter_eval_string_interp, finish_eval_call, finish_eval_string_interp,
};
use crate::eval_r1_kernel::{builtin_atoms_from_ref, eval_binary_metered, eval_unary_metered};
use crate::purity::{is_expr_syntactically_pure, propagate_transitive_impurity};

pub use crate::eval_memo::{eval_r1_expr, eval_r1_expr_with_cache};
pub use crate::eval_ops::{
    PeCache, const_to_kernel_value, const_val_mem_bytes, eval_kernel_term_metered,
    kernel_value_to_const,
};

/// Reason why partial evaluation declined to fold an expression into a constant.
/// Resource limits never change program semantics—they only switch placement
/// from compile-time to runtime (`Residualized`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResidualReason {
    /// Step budget `StageLimits::work_limit` (`W`) reached.
    WorkLimitExceeded,
    /// Memory budget `StageLimits::mem_limit_bytes` (`M`) reached.
    MemoryLimitExceeded,
    /// Callee or expression is not proved pure.
    Impure,
    /// Expression depends on a runtime / non-static value.
    NonStaticOperand,
    /// Expression evaluated to a failure atom or unsupported form.
    RuntimeFailure,
}

/// Outcome of evaluating a single PE redex under [`StageLimits`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PeEvalOutcome {
    /// Folded deterministically to an exact compile-time constant.
    Evaluated(ConstVal),
    /// Left residualized for runtime execution.
    Residualized {
        /// Deterministic reason why compile-time folding was declined.
        reason: ResidualReason,
    },
}

/// Pure function table indexed by [`DefId`] for compile-time call unfolding.
#[derive(Clone, Debug, Default)]
pub struct PureFnTable {
    /// Maps pure top-level function `DefId` -> `(DeclId, param_names, body_expr)`.
    pub funcs: FastHashMap<DefId, (DeclId, Vec<SymId>, ExprId)>,
    /// Purity grade per callable `DefId`.
    pub purity: FastHashMap<DefId, Purity>,
    /// Memoized results of settled zero-argument pure functions.
    pub(crate) settled_zero_arg: FastHashMap<DefId, ConstVal>,
    /// Original outer `Decl::Annotated` handles for callable definitions carrying annotations.
    pub(crate) raw_annotated_decls: FastHashMap<DefId, DeclId>,
}

impl PureFnTable {
    /// Registers a top-level callable declaration if its AST body is pure R1.
    pub fn register_decl(&mut self, ast: &AstArena, resolved: &ResolvedUnit, decl_id: DeclId) {
        let cur = unwrap_decl_id(ast, decl_id);
        let Some(def_id) = resolved.decl_def(cur) else {
            return;
        };
        if cur != decl_id {
            self.raw_annotated_decls.insert(def_id, decl_id);
        }
        match ast.decl(cur) {
            Some(Decl::Function { params, body, .. }) => {
                let pure = is_expr_syntactically_pure(ast, *body)
                    && params
                        .iter()
                        .filter_map(|p| p.default)
                        .all(|d| is_expr_syntactically_pure(ast, d));
                self.purity
                    .insert(def_id, if pure { Purity::Pure } else { Purity::Impure });
                if pure {
                    let pnames: Vec<SymId> = params.iter().map(|p| p.name).collect();
                    self.funcs.insert(def_id, (cur, pnames, *body));
                }
            }
            Some(Decl::Method { .. }) => {
                self.purity.insert(def_id, Purity::Impure);
            }
            _ => {}
        }
    }

    /// Propagates impurity transitively across all registered call edges in `O(V + E)`.
    pub fn finalize_transitive_purity(
        &mut self,
        ast: &AstArena,
        resolved: &ResolvedUnit,
        interner: &Interner,
    ) {
        for (&def_id, &raw_did) in &self.raw_annotated_decls {
            if decl_has_pe_barrier_annot(ast, interner, raw_did) {
                self.funcs.remove(&def_id);
                self.purity.insert(def_id, Purity::Impure);
            }
        }
        propagate_transitive_impurity(ast, resolved, interner, &mut self.funcs, &mut self.purity);
    }
}

fn decl_has_pe_barrier_annot(ast: &AstArena, interner: &Interner, mut decl_id: DeclId) -> bool {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(decl_id) {
        if annots
            .iter()
            .any(|a| matches!(interner.resolve(a.name), Some("fuel" | "cryptosafe")))
        {
            return true;
        }
        decl_id = *decl;
    }
    false
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal evaluation entry threads AST, resolution, interner, root expr, known consts, pure table, limits, and optional call memo"
)]
pub(crate) fn eval_r1_expr_inner(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: ExprId,
    known_consts: &FastHashMap<DefId, ConstVal>,
    pure_fns: &PureFnTable,
    limits: StageLimits,
    mut memo: Option<&mut CallMemo<'_>>,
) -> PeEvalOutcome {
    let mut budget = EvalBudget::new(limits);
    let mut scopes = ScopeFrames::new();
    let ctx = EvalCtx {
        ast,
        resolved,
        interner,
        atoms: builtin_atoms_from_ref(interner),
        known_consts,
        pure_fns,
    };
    match eval_expr_iter(&ctx, root, &mut scopes, &mut budget, &mut memo) {
        Ok(val) => PeEvalOutcome::Evaluated(val),
        Err(reason) => PeEvalOutcome::Residualized { reason },
    }
}

pub(crate) struct EvalCtx<'a> {
    pub(crate) ast: &'a AstArena,
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) interner: &'a Interner,
    pub(crate) atoms: BuiltinAtoms,
    pub(crate) known_consts: &'a FastHashMap<DefId, ConstVal>,
    pub(crate) pure_fns: &'a PureFnTable,
}

pub(crate) enum EvalStep {
    Enter(ExprId),
    LookupPun(ExprId, usize, SymId),
    Unary(UnaryOp),
    Binary(BinOp),
    ShortLhs(BinOp, ExprId),
    IfCond(ExprId, Option<ExprId>),
    CallFinish(ExprId, usize),
    StringInterpFinish(ExprId, usize),
    PopBlockScope,
    PopCallFrame,
    CacheCallResult(Digest),
    BindLocal(SymId),
    CheckCallBubbles(DefId, DeclId),
    PushUnit,
    Discard,
}

fn pop_val(vals: &mut Vec<ConstVal>, budget: &mut EvalBudget) -> Result<ConstVal, ResidualReason> {
    let val = vals.pop().ok_or(ResidualReason::RuntimeFailure)?;
    budget.release_val(&val);
    Ok(val)
}

fn pop_bool(vals: &mut Vec<ConstVal>, budget: &mut EvalBudget) -> Result<bool, ResidualReason> {
    match pop_val(vals, budget)? {
        ConstVal::Bool(b) => Ok(b),
        _ => Err(ResidualReason::RuntimeFailure),
    }
}

fn resolve_sym<'a>(ctx: &'a EvalCtx<'_>, sym: SymId) -> Result<&'a str, ResidualReason> {
    ctx.interner
        .resolve(sym)
        .ok_or(ResidualReason::RuntimeFailure)
}

fn eval_expr_iter(
    ctx: &EvalCtx<'_>,
    root: ExprId,
    scopes: &mut ScopeFrames,
    budget: &mut EvalBudget,
    memo: &mut Option<&mut CallMemo<'_>>,
) -> Result<ConstVal, ResidualReason> {
    let mut work = vec![EvalStep::Enter(root)];
    let mut vals: Vec<ConstVal> = Vec::new();
    while let Some(step) = work.pop() {
        budget.tick()?;
        step_eval_work(ctx, step, scopes, &mut work, &mut vals, budget, memo)?;
    }
    let out = pop_val(&mut vals, budget)?;
    debug_assert_eq!(budget.mem_used, 0);
    Ok(out)
}

fn step_eval_work(
    ctx: &EvalCtx<'_>,
    step: EvalStep,
    scopes: &mut ScopeFrames,
    work: &mut Vec<EvalStep>,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
    memo: &mut Option<&mut CallMemo<'_>>,
) -> Result<(), ResidualReason> {
    match step {
        EvalStep::Enter(eid) => enter_eval_expr(ctx, eid, scopes, work, vals, budget)?,
        EvalStep::LookupPun(call_id, arg_idx, sym) => {
            let res = ctx.resolved.call_arg_pun_resolution(call_id, arg_idx);
            let v = lookup_resolved_val(ctx, res, sym, scopes)?;
            push_val(v, vals, budget)?;
        }
        EvalStep::Unary(op) => {
            let operand = pop_val(vals, budget)?;
            let out = eval_unary_metered(op, operand, ctx.atoms, budget.remaining_kernel_limits())?;
            push_val(out, vals, budget)?;
        }
        EvalStep::Binary(op) => step_eval_binary(ctx, op, vals, budget)?,
        EvalStep::ShortLhs(op, rhs) => {
            let b = pop_bool(vals, budget)?;
            if (op == BinOp::And && !b) || (op == BinOp::Or && b) {
                push_val(ConstVal::Bool(b), vals, budget)?;
            } else {
                work.push(EvalStep::Enter(rhs));
            }
        }
        EvalStep::IfCond(then_br, else_br) => {
            if pop_bool(vals, budget)? {
                work.push(EvalStep::Enter(then_br));
            } else if let Some(eb) = else_br {
                work.push(EvalStep::Enter(eb));
            } else {
                push_val(ConstVal::Unit, vals, budget)?;
            }
        }
        EvalStep::CallFinish(call_id, argc) => {
            finish_eval_call(ctx, call_id, argc, scopes, work, vals, budget, memo)?;
        }
        EvalStep::StringInterpFinish(interp_id, hole_count) => {
            finish_eval_string_interp(ctx, interp_id, hole_count, vals, budget)?;
        }
        EvalStep::PopBlockScope => budget.release_bytes(scopes.pop_block()),
        EvalStep::PopCallFrame => budget.release_bytes(scopes.pop_call()),
        EvalStep::CacheCallResult(key) => {
            if let (Some(m), Some(val)) = (memo.as_deref_mut(), vals.last()) {
                m.store_call(key, val);
            }
        }
        EvalStep::BindLocal(sym) => {
            let val = vals.pop().ok_or(ResidualReason::RuntimeFailure)?;
            let new_bytes = const_val_mem_bytes(&val);
            let freed = scopes.bind_local(sym, val, new_bytes);
            budget.release_bytes(freed);
        }
        EvalStep::CheckCallBubbles(def_id, decl_id) => {
            check_call_frame_bubbles(ctx, def_id, decl_id, scopes, work, vals, budget, memo)?;
        }
        EvalStep::PushUnit => push_val(ConstVal::Unit, vals, budget)?,
        EvalStep::Discard => {
            if let Some(v) = vals.pop() {
                budget.release_val(&v);
            }
        }
    }
    Ok(())
}

fn step_eval_binary(
    ctx: &EvalCtx<'_>,
    op: BinOp,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
) -> Result<(), ResidualReason> {
    let r = pop_val(vals, budget)?;
    let l = pop_val(vals, budget)?;
    let lim = budget.remaining_kernel_limits();
    let out = eval_binary_metered(op, l, r, ctx.atoms, lim, budget.max_pow_bits())?;
    push_val(out, vals, budget)
}

pub(crate) fn try_eval_prelude_call(
    ctx: &EvalCtx<'_>,
    def_id: DefId,
    ast_args: &[zed_syntax::ast::CallArg],
    args: &[ConstVal],
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
) -> Option<Result<(), ResidualReason>> {
    let info = ctx.resolved.defs.get(def_id)?;
    if !matches!(info.kind, zed_resolve::DefKind::Prelude { is_func: true }) {
        return None;
    }
    let name = ctx.interner.resolve(info.name)?;
    if ast_args.iter().any(|a| a.label.is_some()) {
        return Some(Err(ResidualReason::NonStaticOperand));
    }
    let lim = budget.remaining_kernel_limits();
    let out = match crate::eval_r1_kernel::eval_prelude_metered(
        name,
        args,
        Some(ctx.interner),
        ctx.atoms,
        lim,
        budget.max_pow_bits(),
    ) {
        Ok(v) => v,
        Err(e) => return Some(Err(e)),
    };
    Some(push_val(out, vals, budget))
}

fn enter_eval_expr(
    ctx: &EvalCtx<'_>,
    eid: ExprId,
    scopes: &mut ScopeFrames,
    work: &mut Vec<EvalStep>,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
) -> Result<(), ResidualReason> {
    let expr = ctx.ast.expr(eid).ok_or(ResidualReason::RuntimeFailure)?;
    match expr {
        Expr::Int(sym) => push_val(parse_int_const(ctx.interner, *sym)?, vals, budget),
        Expr::Rat(sym) => {
            let raw = resolve_sym(ctx, *sym)?;
            let r = parse_rat_lit(raw).ok_or(ResidualReason::RuntimeFailure)?;
            push_val(ConstVal::Rat(r), vals, budget)
        }
        Expr::Float(sym) => push_val(parse_float_const(ctx.interner, *sym)?, vals, budget),
        Expr::Bool(b) => push_val(ConstVal::Bool(*b), vals, budget),
        Expr::String(sym) => {
            let raw = resolve_sym(ctx, *sym)?;
            let unescaped = unescape_string_lit(raw).ok_or(ResidualReason::RuntimeFailure)?;
            push_val(ConstVal::Str(unescaped), vals, budget)
        }
        Expr::StringInterp { parts, .. } => enter_eval_string_interp(ctx, eid, parts, work),
        Expr::Atom(sym) => push_val(ConstVal::Atom(*sym), vals, budget),
        Expr::Name(sym) => {
            let v = lookup_resolved_val(ctx, ctx.resolved.expr_resolution(eid), *sym, scopes)?;
            push_val(v, vals, budget)
        }
        Expr::Unary { op, operand } => {
            work.extend([EvalStep::Unary(*op), EvalStep::Enter(*operand)]);
            Ok(())
        }
        Expr::Binary {
            op: op @ (BinOp::And | BinOp::Or),
            lhs,
            rhs,
        } => {
            work.extend([EvalStep::ShortLhs(*op, *rhs), EvalStep::Enter(*lhs)]);
            Ok(())
        }
        Expr::Binary { op, lhs, rhs } => {
            work.extend([
                EvalStep::Binary(*op),
                EvalStep::Enter(*rhs),
                EvalStep::Enter(*lhs),
            ]);
            Ok(())
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.extend([
                EvalStep::IfCond(*then_branch, *else_branch),
                EvalStep::Enter(*cond),
            ]);
            Ok(())
        }
        Expr::Call { args, .. } => {
            work.push(EvalStep::CallFinish(eid, args.len()));
            for (idx, a) in args.iter().enumerate().rev() {
                if let Some(e) = a.value {
                    work.push(EvalStep::Enter(e));
                } else if let Some(lbl) = a.label {
                    work.push(EvalStep::LookupPun(eid, idx, lbl));
                } else {
                    return Err(ResidualReason::NonStaticOperand);
                }
            }
            Ok(())
        }
        Expr::Block { stmts, tail } => enter_block_expr(ctx, stmts, *tail, scopes, work),
        _ => Err(ResidualReason::NonStaticOperand),
    }
}

pub(crate) fn push_val(
    val: ConstVal,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
) -> Result<(), ResidualReason> {
    budget.charge_val(&val)?;
    vals.push(val);
    Ok(())
}

fn lookup_resolved_val(
    ctx: &EvalCtx<'_>,
    res: Option<&Resolution>,
    sym: SymId,
    scopes: &ScopeFrames,
) -> Result<ConstVal, ResidualReason> {
    if let Some(Resolution::Single(def_id)) = res
        && ctx
            .resolved
            .defs
            .get(*def_id)
            .is_some_and(|info| info.kind == DefKind::Value)
    {
        return ctx
            .known_consts
            .get(def_id)
            .cloned()
            .ok_or(ResidualReason::NonStaticOperand);
    }
    scopes
        .lookup_local(sym)
        .cloned()
        .ok_or(ResidualReason::NonStaticOperand)
}

fn enter_block_expr(
    ctx: &EvalCtx<'_>,
    stmts: &[zed_syntax::ast::StmtId],
    tail: Option<ExprId>,
    scopes: &mut ScopeFrames,
    work: &mut Vec<EvalStep>,
) -> Result<(), ResidualReason> {
    if stmts
        .iter()
        .any(|&sid| crate::unit_env_prune::block_stmt_is_nonstatic(ctx.ast, sid, tail.is_none()))
    {
        return Err(ResidualReason::NonStaticOperand);
    }
    scopes.push_block();
    work.push(EvalStep::PopBlockScope);
    work.push(tail.map_or(EvalStep::PushUnit, EvalStep::Enter));
    for &sid in stmts.iter().rev() {
        match ctx.ast.stmt(sid) {
            Some(Stmt::Bind { targets, value, .. }) if targets.len() == 1 => {
                let zed_syntax::ast::BindTarget::Name(sym) = targets[0] else {
                    return Err(ResidualReason::NonStaticOperand);
                };
                work.extend([EvalStep::BindLocal(sym), EvalStep::Enter(*value)]);
            }
            Some(Stmt::Expr(e)) => work.extend([EvalStep::Discard, EvalStep::Enter(*e)]),
            _ => return Err(ResidualReason::NonStaticOperand),
        }
    }
    Ok(())
}
