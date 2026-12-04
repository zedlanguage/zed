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
