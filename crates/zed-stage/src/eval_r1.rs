//! Pure R1 constant and checked-call partial evaluator (`r1-pe-eval`) metered
//! strictly by [`crate::StageLimits`] `(W, M)` with content-addressed BLAKE3
//! memoization and `zed-kernel` value interop.

use zed_check::elab::unescape_string_lit;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::DEFAULT_POW_MAX_BITS;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, Decl, DeclId, Expr, ExprId, Stmt, UnaryOp};
use zed_zir::{ConstVal, Purity};

use crate::StageLimits;
use crate::ast_walk::unwrap_decl_id;
use crate::eval_ops::{
    ScopeFrames, apply_binary, apply_unary, bind_call_args, eval_prelude_const, parse_float_const,
    parse_int_const,
};
use crate::purity::{is_expr_syntactically_pure, propagate_transitive_impurity};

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
}

impl PureFnTable {
    /// Registers a top-level callable declaration if its AST body is pure R1.
    pub fn register_decl(&mut self, ast: &AstArena, resolved: &ResolvedUnit, decl_id: DeclId) {
        let cur = unwrap_decl_id(ast, decl_id);
        let Some(def_id) = resolved.decl_def(cur) else {
            return;
        };
        match ast.decl(cur) {
            Some(Decl::Function { params, body, .. }) => {
                let pure = is_expr_syntactically_pure(ast, *body);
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
        propagate_transitive_impurity(ast, resolved, interner, &mut self.funcs, &mut self.purity);
    }
}

struct EvalBudget {
    steps_used: u64,
    work_limit: u64,
    mem_used: usize,
    mem_limit: usize,
}

impl EvalBudget {
    const fn new(limits: StageLimits) -> Self {
        Self {
            steps_used: 0,
            work_limit: limits.work_limit,
            mem_used: 0,
            mem_limit: limits.mem_limit_bytes,
        }
    }

    fn tick(&mut self) -> Result<(), ResidualReason> {
        self.steps_used = self.steps_used.saturating_add(1);
        if self.steps_used > self.work_limit {
            Err(ResidualReason::WorkLimitExceeded)
        } else {
            Ok(())
        }
    }

    fn charge_bytes(&mut self, bytes: usize) -> Result<(), ResidualReason> {
        self.mem_used = self.mem_used.saturating_add(bytes);
        if self.mem_used > self.mem_limit {
            Err(ResidualReason::MemoryLimitExceeded)
        } else {
            Ok(())
        }
    }

    fn release_bytes(&mut self, bytes: usize) {
        self.mem_used = self.mem_used.saturating_sub(bytes);
    }

    fn charge_val(&mut self, val: &ConstVal) -> Result<(), ResidualReason> {
        self.charge_bytes(const_val_mem_bytes(val))
    }

    fn release_val(&mut self, val: &ConstVal) {
        self.release_bytes(const_val_mem_bytes(val));
    }

    fn max_pow_bits(&self) -> u64 {
        let rem = self.mem_limit.saturating_sub(self.mem_used);
        (rem as u64).saturating_mul(8).min(DEFAULT_POW_MAX_BITS)
    }
}

/// Evaluates a pure R1 expression `root` iteratively against settled top-level
/// `known_consts` and `pure_fns`, strictly metered by `limits`.
#[must_use]
pub fn eval_r1_expr(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: ExprId,
    known_consts: &FastHashMap<DefId, ConstVal>,
    pure_fns: &PureFnTable,
    limits: StageLimits,
) -> PeEvalOutcome {
    let mut budget = EvalBudget::new(limits);
    let mut scopes = ScopeFrames::new();
    let ctx = EvalCtx {
        ast,
        resolved,
        interner,
        known_consts,
        pure_fns,
    };
    match eval_expr_iter(&ctx, root, &mut scopes, &mut budget) {
        Ok(val) => PeEvalOutcome::Evaluated(val),
        Err(reason) => PeEvalOutcome::Residualized { reason },
    }
}

struct EvalCtx<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a Interner,
    known_consts: &'a FastHashMap<DefId, ConstVal>,
    pure_fns: &'a PureFnTable,
}

enum EvalStep {
    Enter(ExprId),
    LookupPun(SymId),
    Unary(UnaryOp),
    Binary(BinOp),
    ShortLhs(BinOp, ExprId),
    IfCond(ExprId, Option<ExprId>),
    CallFinish(ExprId, usize),
    PopBlockScope,
    PopCallFrame,
    BindLocal(SymId),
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
) -> Result<ConstVal, ResidualReason> {
    let mut work = vec![EvalStep::Enter(root)];
    let mut vals: Vec<ConstVal> = Vec::new();
    while let Some(step) = work.pop() {
        budget.tick()?;
        match step {
            EvalStep::Enter(eid) => {
                enter_eval_expr(ctx, eid, scopes, &mut work, &mut vals, budget)?;
            }
            EvalStep::LookupPun(sym) => {
                let v = scopes
                    .lookup_local(sym)
                    .cloned()
                    .ok_or(ResidualReason::NonStaticOperand)?;
                push_val(v, &mut vals, budget)?;
            }
            EvalStep::Unary(op) => {
                let out = apply_unary(op, pop_val(&mut vals, budget)?)?;
                push_val(out, &mut vals, budget)?;
            }
            EvalStep::Binary(op) => {
                let r = pop_val(&mut vals, budget)?;
                let l = pop_val(&mut vals, budget)?;
                let out = apply_binary(op, l, r, budget.max_pow_bits())?;
                push_val(out, &mut vals, budget)?;
            }
            EvalStep::ShortLhs(op, rhs) => {
                let b = pop_bool(&mut vals, budget)?;
                if (op == BinOp::And && !b) || (op == BinOp::Or && b) {
                    push_val(ConstVal::Bool(b), &mut vals, budget)?;
                } else {
                    work.push(EvalStep::Enter(rhs));
                }
            }
            EvalStep::IfCond(then_br, else_br) => {
                if pop_bool(&mut vals, budget)? {
                    work.push(EvalStep::Enter(then_br));
                } else if let Some(eb) = else_br {
                    work.push(EvalStep::Enter(eb));
                } else {
                    push_val(ConstVal::Unit, &mut vals, budget)?;
                }
            }
            EvalStep::CallFinish(call_id, argc) => {
                finish_eval_call(ctx, call_id, argc, scopes, &mut work, &mut vals, budget)?;
            }
            EvalStep::PopBlockScope => budget.release_bytes(scopes.pop_block()),
            EvalStep::PopCallFrame => budget.release_bytes(scopes.pop_call()),
            EvalStep::BindLocal(sym) => {
                let val = vals.pop().ok_or(ResidualReason::RuntimeFailure)?;
                let new_bytes = const_val_mem_bytes(&val);
                let freed = scopes.bind_local(sym, val, new_bytes);
                budget.release_bytes(freed);
            }
            EvalStep::PushUnit => push_val(ConstVal::Unit, &mut vals, budget)?,
            EvalStep::Discard => {
                if let Some(v) = vals.pop() {
                    budget.release_val(&v);
                }
            }
        }
    }
    let out = pop_val(&mut vals, budget)?;
    debug_assert_eq!(budget.mem_used, 0);
    Ok(out)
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
        Expr::Float(sym) => push_val(parse_float_const(ctx.interner, *sym)?, vals, budget),
        Expr::Bool(b) => push_val(ConstVal::Bool(*b), vals, budget),
        Expr::String(sym) => {
            let raw = resolve_sym(ctx, *sym)?;
            let unescaped = unescape_string_lit(raw).ok_or(ResidualReason::RuntimeFailure)?;
            push_val(ConstVal::Str(unescaped), vals, budget)
        }
        Expr::Atom(sym) => push_val(ConstVal::Atom(*sym), vals, budget),
        Expr::Name(sym) => eval_name_expr(ctx, eid, *sym, scopes, vals, budget),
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
            for a in args.iter().rev() {
                if let Some(e) = a.value {
                    work.push(EvalStep::Enter(e));
                } else if let Some(lbl) = a.label {
                    work.push(EvalStep::LookupPun(lbl));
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

fn push_val(
    val: ConstVal,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
) -> Result<(), ResidualReason> {
    budget.charge_val(&val)?;
    vals.push(val);
    Ok(())
}

fn eval_name_expr(
    ctx: &EvalCtx<'_>,
    eid: ExprId,
    sym: SymId,
    scopes: &ScopeFrames,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
) -> Result<(), ResidualReason> {
    if let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(eid)
        && ctx
            .resolved
            .defs
            .get(*def_id)
            .is_some_and(|info| info.kind == DefKind::Value)
    {
        let val = ctx
            .known_consts
            .get(def_id)
            .cloned()
            .ok_or(ResidualReason::NonStaticOperand)?;
        return push_val(val, vals, budget);
    }
    let val = scopes
        .lookup_local(sym)
        .cloned()
        .ok_or(ResidualReason::NonStaticOperand)?;
    push_val(val, vals, budget)
}

fn enter_block_expr(
    ctx: &EvalCtx<'_>,
    stmts: &[zed_syntax::ast::StmtId],
    tail: Option<ExprId>,
    scopes: &mut ScopeFrames,
    work: &mut Vec<EvalStep>,
) -> Result<(), ResidualReason> {
    scopes.push_block();
    work.push(EvalStep::PopBlockScope);
    if let Some(t) = tail {
        work.push(EvalStep::Enter(t));
    } else {
        work.push(EvalStep::PushUnit);
    }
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

fn finish_eval_call(
    ctx: &EvalCtx<'_>,
    call_id: ExprId,
    argc: usize,
    scopes: &mut ScopeFrames,
    work: &mut Vec<EvalStep>,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
) -> Result<(), ResidualReason> {
    let start = vals.len().saturating_sub(argc);
    let args: Vec<ConstVal> = vals.drain(start..).collect();
    let drained_bytes: usize = args.iter().map(const_val_mem_bytes).sum();
    budget.release_bytes(drained_bytes);
    let ast_args = match ctx.ast.expr(call_id) {
        Some(Expr::Call { args, .. }) => args.as_slice(),
        _ => return Err(ResidualReason::RuntimeFailure),
    };
    let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(call_id) else {
        return Err(ResidualReason::NonStaticOperand);
    };
    if let Some(info) = ctx.resolved.defs.get(*def_id)
        && matches!(info.kind, DefKind::Prelude { is_func: true })
        && let Some(name) = ctx.interner.resolve(info.name)
    {
        if ast_args.iter().any(|a| a.label.is_some()) {
            return Err(ResidualReason::NonStaticOperand);
        }
        let out = eval_prelude_const(name, &args)?;
        return push_val(out, vals, budget);
    }
    let Some((_, param_names, body)) = ctx.pure_fns.funcs.get(def_id) else {
        return Err(ResidualReason::Impure);
    };
    if args.is_empty()
        && param_names.is_empty()
        && let Some(val) = ctx.pure_fns.settled_zero_arg.get(def_id)
    {
        return push_val(val.clone(), vals, budget);
    }
    let frame = bind_call_args(param_names, ast_args, args)?;
    let frame_bytes: usize = frame.values().map(const_val_mem_bytes).sum();
    budget.charge_bytes(frame_bytes)?;
    scopes.push_call(frame, frame_bytes);
    work.extend([EvalStep::PopCallFrame, EvalStep::Enter(*body)]);
    Ok(())
}
