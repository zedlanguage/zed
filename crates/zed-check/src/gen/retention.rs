//! Per-variable retention window inference (`design/03-04 §4.6`) and
//! `with bound(n)` facet argument validation (`§4.4`).

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, LoopSyntaxSummary};

use crate::env::TypeEnv;
use crate::gen_check::boundary_expr::{
    RelativeOffset, classify_relative_offset, classify_relative_offset_typed, extract_const_i64,
};
use crate::gen_check::flow::LoopFlowAnalysis;
use crate::infer::CheckInputs;

/// Inferred physical retention window for a single generation variable (`§4.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetentionWindow {
    /// Window `0`: every read of old `x` strictly precedes write `x'`, enabling
    /// static zero-copy Perceus in-place overwrite.
    InPlaceZero,
    /// Fixed ring-buffer window of `k >= 1` historical frames.
    Fixed(u64),
}

impl RetentionWindow {
    /// Returns the numeric frame count (`0` for `InPlaceZero`, `k` for `Fixed(k)`).
    #[must_use]
    pub const fn frames(self) -> u64 {
        match self {
            Self::InPlaceZero => 0,
            Self::Fixed(k) => k,
        }
    }

    /// Raises this window to cover at least `needed` historical frames.
    #[must_use]
    pub const fn max_frames(self, needed: u64) -> Self {
        let cur = self.frames();
        let best = if needed > cur { needed } else { cur };
        if best == 0 {
            Self::InPlaceZero
        } else {
            Self::Fixed(best)
        }
    }
}

pub use crate::gen_check::bounds_prop::{FamilyRetentionMode, infer_2d_family_retention};

/// Infers per-variable retention windows (`0` for static in-place overwrite,
/// `1` when old `x` is shared across sibling updates or `until`, `k` for
/// `frames[t - k]` on that variable, or `n` for `with bound(n)`).
#[must_use]
pub fn infer_retention_windows(
    arena: &AstArena,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
    flow: &LoopFlowAnalysis,
    step_var: Option<SymId>,
    loop_name: Option<SymId>,
    demanded_bound: Option<u64>,
) -> FastHashMap<SymId, RetentionWindow> {
    infer_retention_windows_with(
        summary,
        flow,
        step_var,
        loop_name,
        demanded_bound,
        |idx, sv| classify_relative_offset(arena, interner, idx, sv),
    )
}

/// Type-aware per-variable retention window inference supporting bounded dynamic
/// lookbacks `frames[t - k]` when `zed-domains` proves `k : int[1..=W]` (allocating
/// `RetentionWindow::Fixed(W)`).
pub(crate) fn infer_retention_windows_typed(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    summary: &LoopSyntaxSummary,
    flow: &LoopFlowAnalysis,
    step_var: Option<SymId>,
    loop_name: Option<SymId>,
    demanded_bound: Option<u64>,
) -> FastHashMap<SymId, RetentionWindow> {
    infer_retention_windows_with(
        summary,
        flow,
        step_var,
        loop_name,
        demanded_bound,
        |idx, sv| classify_relative_offset_typed(env, inputs, idx, sv),
    )
}

fn infer_retention_windows_with(
    summary: &LoopSyntaxSummary,
    flow: &LoopFlowAnalysis,
    step_var: Option<SymId>,
    loop_name: Option<SymId>,
    demanded_bound: Option<u64>,
    classify: impl Fn(zed_syntax::ast::ExprId, Option<SymId>) -> RelativeOffset,
) -> FastHashMap<SymId, RetentionWindow> {
    let mut windows: FastHashMap<SymId, RetentionWindow> = FastHashMap::default();
    let mut per_var_lookback: FastHashMap<SymId, u64> = FastHashMap::default();
    let mut unscoped_lookback = demanded_bound.unwrap_or(0);
    for lb in &summary.frame_lookbacks {
        if loop_name.is_some() && lb.loop_name != loop_name {
            continue;
        }
        let Some(idx) = lb.index else {
            continue;
        };
        let need = match classify(idx, step_var) {
            RelativeOffset::NegativeLookback(k) => u64::try_from(k).unwrap_or(1),
            RelativeOffset::BoundedDynamicLookback { upper } => u64::try_from(upper).unwrap_or(1),
            RelativeOffset::Constant(c) if c < 0 => c.unsigned_abs(),
            RelativeOffset::ZeroOffset
            | RelativeOffset::ForwardRead(_)
            | RelativeOffset::Constant(_)
            | RelativeOffset::UnboundedLookback
            | RelativeOffset::Unrelated => continue,
        };
        if let Some(field) = flow.lookback_fields.get(&lb.expr).copied() {
            let entry = per_var_lookback.entry(field).or_insert(0);
            *entry = (*entry).max(need);
        } else {
            unscoped_lookback = unscoped_lookback.max(need);
        }
    }
    for &var in &summary.gen_vars {
        let mut win = RetentionWindow::InPlaceZero;
        if flow.cross_step_old_reads.contains(&var) {
            win = win.max_frames(1);
        }
        let var_lb = per_var_lookback.get(&var).copied().unwrap_or(0);
        let needed = var_lb.max(unscoped_lookback);
        if needed > 0 {
            win = win.max_frames(needed);
        }
        windows.insert(var, win);
    }
    windows
}

/// Validation result for `with bound(n)` on a `::frames` expression (`§4.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundFacetValidation {
    /// Valid compile-time integer bound `n >= 0`.
    Valid(u64),
    /// Invalid `with bound(...)` argument with static diagnostic message and span.
    Invalid {
        /// Human-readable error message.
        message: &'static str,
        /// Primary offending span.
        span: Span,
    },
}

/// Validates the argument list of `expr with bound(...)`: requires exactly one
/// positional/unlabeled compile-time integer `n >= 0` and rejects `overflow:`.
#[must_use]
pub fn validate_bound_facet(
    arena: &AstArena,
    interner: &Interner,
    args: &[CallArg],
    span: Span,
) -> BoundFacetValidation {
    for arg in args {
        if let Some(lbl) = arg.label
            && interner.resolve(lbl) == Some("overflow")
        {
            return BoundFacetValidation::Invalid {
                message: "`with bound(n)` does not accept an `overflow:` argument",
                span: arg.span,
            };
        }
    }
    if args.len() != 1 {
        return BoundFacetValidation::Invalid {
            message: "`with bound(n)` expects exactly one non-negative integer argument",
            span,
        };
    }
    let Some(val_expr) = args[0].value else {
        return BoundFacetValidation::Invalid {
            message: "`with bound(n)` requires a compile-time integer literal >= 0",
            span: args[0].span,
        };
    };
    let Some(n) = extract_const_i64(arena, interner, val_expr) else {
        return BoundFacetValidation::Invalid {
            message: "`with bound(n)` requires a compile-time constant integer >= 0",
            span: args[0].span,
        };
    };
    if n < 0 {
        return BoundFacetValidation::Invalid {
            message: "`with bound(n)` requires a non-negative integer (`n >= 0`)",
            span: args[0].span,
        };
    }
    BoundFacetValidation::Valid(u64::try_from(n).unwrap_or(0))
}

pub(crate) fn register_block_aliases(
    ctx: &super::flow::FlowScanCtx<'_>,
    stmts: &[zed_syntax::ast::StmtId],
    out: &mut super::flow::LoopFlowAnalysis,
) -> Vec<(SymId, Option<u32>)> {
    use zed_syntax::ast::{BindTarget, Decl, Stmt, primed_base_name};
    let mut saved = Vec::new();
    for &sid in stmts {
        let targets: Option<&[BindTarget]> = match ctx.arena.stmt(sid) {
            Some(Stmt::Bind { targets, .. }) => Some(targets),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = ctx.arena.decl(did) {
                    did = *decl;
                }
                match ctx.arena.decl(did) {
                    Some(Decl::Bind { targets, .. }) => Some(targets),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(targets) = targets else { continue };
        for t in targets {
            if let BindTarget::Name(sym) = *t
                && primed_base_name(ctx.interner, sym).is_none()
            {
                let idx = u32::try_from(out.break_dag.bindings.len()).unwrap_or(u32::MAX);
                out.break_dag
                    .bindings
                    .push(super::checkpoint::BindingNodeInput {
                        name: sym,
                        stmt: super::checkpoint::BRANCH_ALIAS_STMT,
                        deps: Vec::new(),
                        reads_gen_or_frames: false,
                        reads_primed: false,
                    });
                let prev = out.binding_index.insert(sym, idx);
                saved.push((sym, prev));
            }
        }
    }
    saved
}

pub(crate) fn restore_block_aliases(
    binding_index: &mut FastHashMap<SymId, u32>,
    saved: Vec<(SymId, Option<u32>)>,
) {
    for (sym, prev) in saved.into_iter().rev() {
        if let Some(old) = prev {
            binding_index.insert(sym, old);
        } else {
            binding_index.remove(&sym);
        }
    }
}

pub(crate) fn collect_stmt_local_syms(
    ctx: &super::flow::FlowScanCtx<'_>,
    sid: zed_syntax::ast::StmtId,
) -> Vec<SymId> {
    use zed_syntax::ast::{BindTarget, Decl, Stmt, primed_base_name};
    let targets: Option<&[BindTarget]> = match ctx.arena.stmt(sid) {
        Some(Stmt::Bind { targets, .. }) => Some(targets),
        Some(&Stmt::Decl(mut did)) => {
            while let Some(Decl::Annotated { decl, .. }) = ctx.arena.decl(did) {
                did = *decl;
            }
            match ctx.arena.decl(did) {
                Some(Decl::Bind { targets, .. }) => Some(targets),
                _ => None,
            }
        }
        _ => None,
    };
    let Some(targets) = targets else {
        return Vec::new();
    };
    targets
        .iter()
        .filter_map(|t| match *t {
            BindTarget::Name(sym) if primed_base_name(ctx.interner, sym).is_none() => Some(sym),
            _ => None,
        })
        .collect()
}

pub(crate) fn scan_block_expr(
    ctx: &super::flow::FlowScanCtx<'_>,
    stmts: &[zed_syntax::ast::StmtId],
    tail: Option<zed_syntax::ast::ExprId>,
    owner: super::flow::ReadOwner,
    in_until: bool,
    tasks: &mut Vec<super::flow::ScanTask>,
    out: &mut super::flow::LoopFlowAnalysis,
) {
    use super::flow::{ReadOwner, ScanTask};
    let keep_owner = !matches!(owner, ReadOwner::General);
    let mut stmt_shadows: Vec<Vec<SymId>> = Vec::new();
    if keep_owner {
        tasks.push(ScanTask::PopBlockOwner);
        let mut all_shadows = Vec::new();
        for &s in stmts {
            let syms = collect_stmt_local_syms(ctx, s);
            all_shadows.extend_from_slice(&syms);
            stmt_shadows.push(syms);
        }
        if !all_shadows.is_empty() {
            tasks.push(ScanTask::PopShadow(all_shadows));
        }
    } else {
        let saved = register_block_aliases(ctx, stmts, out);
        if !saved.is_empty() {
            tasks.push(ScanTask::PopAliases(saved));
        }
    }
    if let Some(t) = tail {
        tasks.push(ScanTask::Expr {
            id: t,
            owner,
            in_until,
        });
    }
    for (idx, &s) in stmts.iter().enumerate().rev() {
        if keep_owner
            && let Some(syms) = stmt_shadows.get_mut(idx)
            && !syms.is_empty()
        {
            tasks.push(ScanTask::PushShadow(std::mem::take(syms)));
        }
        tasks.push(ScanTask::Stmt {
            id: s,
            top_level: false,
        });
    }
    if keep_owner {
        tasks.push(ScanTask::PushBlockOwner(owner));
    }
}

pub(crate) fn collect_pat_bound_syms(
    arena: &AstArena,
    interner: &Interner,
    root: zed_syntax::ast::PatId,
) -> Vec<SymId> {
    use zed_syntax::ast::{Pat, primed_base_name};
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        match arena.pat(pid) {
            Some(Pat::Name(sym)) if primed_base_name(interner, *sym).is_none() => out.push(*sym),
            Some(Pat::Atom {
                fields, positional, ..
            }) => {
                stack.extend(positional.iter().copied());
                for f in fields {
                    match f.pat {
                        Some(p) => stack.push(p),
                        None if primed_base_name(interner, f.name).is_none() => out.push(f.name),
                        None => {}
                    }
                }
            }
            Some(Pat::Ctor { fields, .. } | Pat::Record(fields)) => {
                for f in fields {
                    match f.pat {
                        Some(p) => stack.push(p),
                        None if primed_base_name(interner, f.name).is_none() => out.push(f.name),
                        None => {}
                    }
                }
            }
            Some(Pat::Tuple(items) | Pat::Or(items)) => stack.extend(items.iter().copied()),
            Some(Pat::List { items, rest }) => {
                stack.extend(items.iter().copied());
                if let Some(r) = *rest
                    && primed_base_name(interner, r).is_none()
                {
                    out.push(r);
                }
            }
            Some(Pat::Is {
                binder: Some(sym), ..
            }) if primed_base_name(interner, *sym).is_none() => out.push(*sym),
            _ => {}
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

pub(crate) fn push_indexed_scan(
    keys: &[zed_syntax::ast::IndexKey],
    value: zed_syntax::ast::ExprId,
    boundaries: &[zed_syntax::ast::BoundaryItem],
    owner: super::flow::ReadOwner,
    tasks: &mut Vec<super::flow::ScanTask>,
) {
    for b in boundaries.iter().rev() {
        tasks.push(super::flow::ScanTask::Expr {
            id: b.value,
            owner,
            in_until: false,
        });
        for k in b.keys.iter().rev() {
            push_key_scan(*k, owner, tasks);
        }
    }
    tasks.push(super::flow::ScanTask::Expr {
        id: value,
        owner,
        in_until: false,
    });
    for k in keys.iter().rev() {
        push_key_scan(*k, owner, tasks);
    }
}

fn push_key_scan(
    key: zed_syntax::ast::IndexKey,
    owner: super::flow::ReadOwner,
    tasks: &mut Vec<super::flow::ScanTask>,
) {
    let eid = match key {
        zed_syntax::ast::IndexKey::Bound { iter, .. } => iter,
        zed_syntax::ast::IndexKey::Expr { expr, .. } => expr,
    };
    tasks.push(super::flow::ScanTask::Expr {
        id: eid,
        owner,
        in_until: false,
    });
}

pub(crate) fn seed_body_tasks(
    ctx: &super::flow::FlowScanCtx<'_>,
    body: zed_syntax::ast::ExprId,
    tasks: &mut Vec<super::flow::ScanTask>,
) -> bool {
    match ctx.arena.expr(body) {
        Some(zed_syntax::ast::Expr::Block { stmts, tail }) => {
            if let Some(t) = *tail {
                tasks.push(super::flow::ScanTask::Expr {
                    id: t,
                    owner: super::flow::ReadOwner::General,
                    in_until: false,
                });
            }
            for &s in stmts.iter().rev() {
                tasks.push(super::flow::ScanTask::Stmt {
                    id: s,
                    top_level: true,
                });
            }
            true
        }
        Some(_) => {
            tasks.push(super::flow::ScanTask::Expr {
                id: body,
                owner: super::flow::ReadOwner::General,
                in_until: false,
            });
            true
        }
        None => false,
    }
}

/// Certified multi-dimensional hyperplane wavefront schedule preserved from
/// `solve_hyperplane_wavefront` (`W5`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexedWavefrontPlan {
    /// Primitive integer hyperplane normal `n ∈ Z^d` satisfying `n · d_k >= 1`.
    pub normal: Vec<i64>,
    /// Deduplicated canonical constant dependence vectors `d_k = p - p_src`.
    pub dependence_vectors: Vec<Vec<i64>>,
}
