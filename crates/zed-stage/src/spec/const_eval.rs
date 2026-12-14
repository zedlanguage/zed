//! Metered, strictly iterative partial expression evaluator for call-site
//! specialization (`StageLimits(W, M)` enforced deterministically).

#![forbid(unsafe_code)]

use zed_check::elab::unescape_string_lit;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::DEFAULT_POW_MAX_BITS;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, CallArg, Expr, ExprId, UnaryOp};
use zed_zir::ConstVal;

use crate::StageLimits;
use crate::eval_ops::{parse_float_const, parse_int_const};
use crate::eval_r1::{PureFnTable, const_val_mem_bytes};
use crate::eval_r1_kernel::{eval_binary_metered, eval_unary_metered, synthetic_builtin_atoms};
use crate::spec::SpecFallbackReason;
use crate::spec::mask::{FnParamInfo, match_arg_param_slot, resolve_direct_fn};

/// Deterministic work and memory meter shared across a specialization pass.
#[derive(Clone, Copy)]
pub(crate) struct SpecBudget {
    pub(crate) work_used: u64,
    pub(crate) mem_used: usize,
    pub(crate) limits: StageLimits,
}

impl SpecBudget {
    pub(crate) const fn new(limits: StageLimits) -> Self {
        Self {
            work_used: 0,
            mem_used: 0,
            limits,
        }
    }

    pub(crate) fn tick(&mut self, steps: u64) -> Result<(), SpecFallbackReason> {
        self.work_used = self.work_used.saturating_add(steps);
        if self.work_used > self.limits.work_limit {
            Err(SpecFallbackReason::WorkLimitExceeded)
        } else {
            Ok(())
        }
    }

    pub(crate) fn charge_bytes(&mut self, bytes: usize) -> Result<(), SpecFallbackReason> {
        self.mem_used = self.mem_used.saturating_add(bytes);
        if self.mem_used > self.limits.mem_limit_bytes {
            Err(SpecFallbackReason::MemoryLimitExceeded)
        } else {
            Ok(())
        }
    }

    pub(crate) fn remaining_kernel_limits(&self) -> StageLimits {
        let w = self.limits.work_limit.saturating_sub(self.work_used).max(1);
        let m = self
            .limits
            .mem_limit_bytes
            .saturating_sub(self.mem_used)
            .max(64);
        StageLimits {
            work_limit: w,
            mem_limit_bytes: m,
        }
    }
}

/// Outcome of partially evaluating an expression under specialized bindings.
#[derive(PartialEq, Eq)]
pub(crate) enum SpecEval {
    Const(ConstVal),
    Dynamic,
    LimitExceeded(SpecFallbackReason),
}

enum Step {
    Enter(ExprId),
    Unary(UnaryOp),
    Binary(BinOp),
    ShortLhs(BinOp, ExprId),
    IfCond(ExprId, Option<ExprId>),
    EnterPureCall { fn_idx: usize, slots: Vec<usize> },
    PopPureOverlay(usize),
}

pub(crate) struct ConstEvalCtx<'a> {
    pub(crate) ast: &'a AstArena,
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) interner: &'a Interner,
    pub(crate) pure_fns: &'a PureFnTable,
    pub(crate) fns: &'a [FnParamInfo],
    pub(crate) fn_by_def: &'a FastHashMap<DefId, usize>,
}

/// Evaluates `root` iteratively against `env_consts` (`Param`/`Local`/`Value`
/// bindings) and pure unit callees, strictly metered by `budget`.
pub(crate) fn eval_spec_expr(
    ctx: &ConstEvalCtx<'_>,
    env_consts: &FastHashMap<DefId, ConstVal>,
    budget: &mut SpecBudget,
    root: ExprId,
) -> SpecEval {
    let mut overlay: Vec<(DefId, ConstVal)> = Vec::new();
    let mut work = vec![Step::Enter(root)];
    let mut vals: Vec<ConstVal> = Vec::new();
    while let Some(step) = work.pop() {
        if let Err(reason) = budget.tick(1) {
            return SpecEval::LimitExceeded(reason);
        }
        match apply_step(
            ctx,
            env_consts,
            &mut overlay,
            budget,
            step,
            &mut work,
            &mut vals,
        ) {
            Some(Ok(())) => {}
            None => return SpecEval::Dynamic,
            Some(Err(reason)) => return SpecEval::LimitExceeded(reason),
        }
    }
    vals.pop().map_or(SpecEval::Dynamic, SpecEval::Const)
}

fn apply_step(
    ctx: &ConstEvalCtx<'_>,
    env_consts: &FastHashMap<DefId, ConstVal>,
    overlay: &mut Vec<(DefId, ConstVal)>,
    budget: &mut SpecBudget,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<ConstVal>,
) -> Option<Result<(), SpecFallbackReason>> {
    match step {
        Step::Enter(eid) => enter_expr(ctx, env_consts, overlay, budget, eid, work, vals),
        Step::EnterPureCall { fn_idx, slots } => {
            enter_pure_call_frame(ctx, fn_idx, slots, overlay, work, vals).map(Ok)
        }
        Step::PopPureOverlay(mark) => {
            overlay.truncate(mark);
            Some(Ok(()))
        }
        other => apply_val_step(other, budget, work, vals),
    }
}

fn apply_val_step(
    step: Step,
    budget: &mut SpecBudget,
    work: &mut Vec<Step>,
    vals: &mut Vec<ConstVal>,
) -> Option<Result<(), SpecFallbackReason>> {
    let top = vals.pop()?;
    match step {
        Step::Unary(op) => {
            let lim = budget.remaining_kernel_limits();
            let out = eval_unary_metered(op, top, synthetic_builtin_atoms(), lim).ok()?;
            let res = budget.charge_bytes(const_val_mem_bytes(&out));
            vals.push(out);
            Some(res)
        }
        Step::Binary(op) => {
            let l = vals.pop()?;
            let lim = budget.remaining_kernel_limits();
            let out = eval_binary_metered(
                op,
                l,
                top,
                synthetic_builtin_atoms(),
                lim,
                DEFAULT_POW_MAX_BITS,
            )
            .ok()?;
            let res = budget.charge_bytes(const_val_mem_bytes(&out));
            vals.push(out);
            Some(res)
        }
        Step::ShortLhs(op, rhs) => {
            let ConstVal::Bool(b) = top else {
                return None;
            };
            match (op, b) {
                (BinOp::And, false) => vals.push(ConstVal::Bool(false)),
                (BinOp::Or, true) => vals.push(ConstVal::Bool(true)),
                _ => work.push(Step::Enter(rhs)),
            }
            Some(Ok(()))
        }
        Step::IfCond(tb, eb) => {
            let ConstVal::Bool(b) = top else {
                return None;
            };
            if b {
                work.push(Step::Enter(tb));
            } else if let Some(e) = eb {
                work.push(Step::Enter(e));
            } else {
                vals.push(ConstVal::Unit);
            }
            Some(Ok(()))
        }
        _ => None,
    }
}

fn enter_pure_call_frame(
    ctx: &ConstEvalCtx<'_>,
    fn_idx: usize,
    slots: Vec<usize>,
    overlay: &mut Vec<(DefId, ConstVal)>,
    work: &mut Vec<Step>,
    vals: &mut Vec<ConstVal>,
) -> Option<()> {
    let start = vals.len().checked_sub(slots.len())?;
    let arg_vals: Vec<ConstVal> = vals.drain(start..).collect();
    let mark = overlay.len();
    let info = &ctx.fns[fn_idx];
    for (slot, val) in slots.into_iter().zip(arg_vals) {
        if let Some(Some(pdef)) = info.param_defs.get(slot) {
            overlay.push((*pdef, val));
        }
    }
    work.push(Step::PopPureOverlay(mark));
    work.push(Step::Enter(info.body));
    Some(())
}

fn lookup_const(
    env_consts: &FastHashMap<DefId, ConstVal>,
    overlay: &[(DefId, ConstVal)],
    def_id: DefId,
) -> Option<ConstVal> {
    overlay
        .iter()
        .rev()
        .find_map(|(d, v)| (*d == def_id).then(|| v.clone()))
        .or_else(|| env_consts.get(&def_id).cloned())
}

fn enter_expr(
    ctx: &ConstEvalCtx<'_>,
    env_consts: &FastHashMap<DefId, ConstVal>,
    overlay: &[(DefId, ConstVal)],
    budget: &mut SpecBudget,
    eid: ExprId,
    work: &mut Vec<Step>,
    vals: &mut Vec<ConstVal>,
) -> Option<Result<(), SpecFallbackReason>> {
    match ctx.ast.expr(eid)? {
        Expr::Bool(b) => vals.push(ConstVal::Bool(*b)),
        Expr::Int(sym) => vals.push(parse_int_const(ctx.interner, *sym).ok()?),
        Expr::Float(sym) => vals.push(parse_float_const(ctx.interner, *sym).ok()?),
        Expr::String(sym) => {
            let s = ctx.interner.resolve(*sym).and_then(unescape_string_lit)?;
            let v = ConstVal::Str(s);
            let res = budget.charge_bytes(const_val_mem_bytes(&v));
            vals.push(v);
            return Some(res);
        }
        Expr::Atom(sym) => vals.push(ConstVal::Atom(*sym)),
        Expr::Name(_) => {
            let Resolution::Single(def_id) = ctx.resolved.expr_resolution(eid)? else {
                return None;
            };
            vals.push(lookup_const(env_consts, overlay, *def_id)?);
        }
        Expr::Unary { op, operand } => {
            work.push(Step::Unary(*op));
            work.push(Step::Enter(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::And | BinOp::Or) {
                work.push(Step::ShortLhs(*op, *rhs));
                work.push(Step::Enter(*lhs));
            } else {
                work.push(Step::Binary(*op));
                work.push(Step::Enter(*rhs));
                work.push(Step::Enter(*lhs));
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.push(Step::IfCond(*then_branch, *else_branch));
            work.push(Step::Enter(*cond));
        }
        Expr::Block {
            stmts,
            tail: Some(t),
        } if stmts.is_empty() => work.push(Step::Enter(*t)),
        Expr::Call { callee, args } => {
            return enter_pure_call(ctx, eid, *callee, args, work).map(Ok);
        }
        _ => return None,
    }
    Some(Ok(()))
}

fn enter_pure_call(
    ctx: &ConstEvalCtx<'_>,
    call_eid: ExprId,
    callee: ExprId,
    args: &[CallArg],
    work: &mut Vec<Step>,
) -> Option<()> {
    let cdef = resolve_direct_fn(ctx.resolved, call_eid, Some(callee))?;
    if !ctx.pure_fns.funcs.contains_key(&cdef) {
        return None;
    }
    let &fn_idx = ctx.fn_by_def.get(&cdef)?;
    let info = &ctx.fns[fn_idx];
    if args.len() != info.param_names.len() {
        return None;
    }
    let mut slots = Vec::with_capacity(args.len());
    let mut arg_exprs = Vec::with_capacity(args.len());
    for (pos, arg) in args.iter().enumerate() {
        slots.push(match_arg_param_slot(info, arg, pos)?);
        arg_exprs.push(arg.value?);
    }
    work.push(Step::EnterPureCall { fn_idx, slots });
    for e in arg_exprs.into_iter().rev() {
        work.push(Step::Enter(e));
    }
    Some(())
}

#[cfg(test)]
#[path = "const_eval_tests.rs"]
mod tests;
