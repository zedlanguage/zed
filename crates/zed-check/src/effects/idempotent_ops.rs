//! Enforcement of `idempotentWrite` rejections (`0 != 1`, `design/05-09 §3`)
//! and sound exploitations (`1 == 2`, `design/05-09 §4`):
//! - Speculation (`SpeculativeSelect` / `ParFork` / `&&&` / `|||`) rejects even
//!   `idempotentWrite == true` writes.
//! - DCE / Form-0 `E_DEAD_EFFECTLESS_BLOCK` preserves `idempotentWrite == true`.
//! - `Theta` (`t_min == 0`) rejects unguarded hoisting; `t_min >= 1` coalesces
//!   loop-invariant idempotent writes (`N >= 1 -> 1`).
//! - Concurrent writes reject overlapping keys even when `idempotentWrite == true`.
//! - `retry` / `hedge` admits `idempotentWrite == true` or explicit key witness;
//!   rejects non-idempotent writes (`E_NON_IDEMPOTENT_RETRY` / `E_NON_IDEMPOTENT_HEDGE`).
//! - Recovery & cleanup certification (`op(x) else #timeout -> op(x)`, `onError + close`).
//! - Tier-2 live-patch rewind eligibility (`can_promote_idempotent_rewind`).
//! - Adjacent duplicate write coalescing (`w(x); w(x) -> w(x)`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_kernel::port::Commutes;
use zed_span::Span;

use super::idempotent::{
    E_IDEMPOTENT_CONCURRENT_CONFLICT, E_IDEMPOTENT_SPECULATION, E_IDEMPOTENT_ZERO_TRIP_HOIST,
    E_NON_IDEMPOTENT_HEDGE, E_NON_IDEMPOTENT_RETRY, EffectOpNode, IdempotentWriteSummary,
    compose_effect_sequence,
};

/// Speculative execution context where `0 -> 1` execution is unsound (`design/05-09 §3.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpeculationKind {
    /// `JoinMode::SpeculativeSelect` branch arm.
    SpeculativeSelect,
    /// Speculative `ParFork` lane.
    ParForkSpeculative,
    /// Cancellable parallel conjunction (`&&&`).
    ParAnd,
    /// Cancellable parallel disjunction (`|||`).
    ParOr,
}

impl SpeculationKind {
    /// Human-readable label for diagnostics.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::SpeculativeSelect => "SpeculativeSelect",
            Self::ParForkSpeculative => "speculative ParFork",
            Self::ParAnd => "&&&",
            Self::ParOr => "|||",
        }
    }
}

/// Rejects ANY `writesExternal == true` operation inside speculative execution—
/// **including `idempotentWrite == true`**—because `0 != 1` (`design/05-09 §3.1`).
pub fn check_speculation_rejects_idempotent_write(
    summary: &IdempotentWriteSummary,
    kind: SpeculationKind,
    op_name: &str,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if summary.allows_speculation() {
        return Ok(());
    }
    let idemp_note = if summary.idempotent_write {
        "even though this write is `idempotentWrite == true` (1 == 2), speculative execution can turn 0 executions into 1 (0 != 1)"
    } else {
        "external writes cannot execute speculatively because discarded branches must have zero observable side effects"
    };
    Err(Box::new(
        DiagDoc::error(
            E_IDEMPOTENT_SPECULATION,
            span,
            format!(
                "speculative `{}` cannot execute external write `{op_name}` (`0 != 1`)",
                kind.label()
            ),
        )
        .with_note(idemp_note),
    ))
}

/// Dead-code elimination / Form-0 effectfulness decision (`design/05-09 §3.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DceDecision {
    /// Operation mutates external state (`1 != 0`) and MUST NOT be elided or
    /// diagnosed as `E_DEAD_EFFECTLESS_BLOCK`.
    KeepEffectful,
    /// Operation is pure (`writesExternal == false`) and eligible for DCE.
    ElidePure,
}

/// Enforces `design/05-09 §3.2`: an `idempotentWrite == true` write MUST NOT be
/// elided by DCE or rejected by Form-0 `E_DEAD_EFFECTLESS_BLOCK` (`1 != 0`).
#[must_use]
pub const fn check_dce_cannot_elide_idempotent_write(
    summary: &IdempotentWriteSummary,
) -> DceDecision {
    if summary.is_dead_effectless() {
        DceDecision::ElidePure
    } else {
        DceDecision::KeepEffectful
    }
}

/// Planned lowering for an external write inside a `Theta` loop (`design/05-09 §§3.3, 4.7`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoopWritePlan {
    /// Pure operation: no external write ordering hazard.
    PureInvariant,
    /// Loop proved non-empty (`t_min >= 1`) with invariant args and no
    /// intervening conflict: coalesce `N >= 1` identical idempotent writes to 1.
    CoalesceToSingleWrite,
    /// Keep write inside the loop body (non-idempotent, variant args, or conflict).
    KeepInLoop,
}

/// Checks loop hoisting & write-coalescing legality (`design/05-09 §§3.3, 4.7`).
///
/// - When `request_unguarded_hoist && trip_min == 0` on ANY `writesExternal == true`
///   operation (even `idempotentWrite == true`), fails closed with
///   [`E_IDEMPOTENT_ZERO_TRIP_HOIST`] (`0 != 1`).
/// - When `trip_min >= 1`, `idempotent_write == true`, `invariant_args == true`,
///   and `!has_intervening_conflict`, returns [`LoopWritePlan::CoalesceToSingleWrite`].
pub fn check_loop_hoist_eligibility(
    summary: &IdempotentWriteSummary,
    trip_min: u64,
    invariant_args: bool,
    has_intervening_conflict: bool,
    request_unguarded_hoist: bool,
    op_name: &str,
    span: Span,
) -> Result<LoopWritePlan, Box<DiagDoc>> {
    if !summary.writes_external {
        return Ok(LoopWritePlan::PureInvariant);
    }
    if trip_min == 0 {
        if request_unguarded_hoist {
            return Err(Box::new(
                DiagDoc::error(
                    E_IDEMPOTENT_ZERO_TRIP_HOIST,
                    span,
                    format!(
                        "cannot hoist external write `{op_name}` out of potentially 0-trip loop (`t_min == 0`)"
                    ),
                )
                .with_note(
                    "idempotency proves 1 == 2, not 0 == 1; prove `t_min >= 1` or guard the hoisted write with the loop entry predicate",
                ),
            ));
        }
        return Ok(LoopWritePlan::KeepInLoop);
    }
    if summary.idempotent_write && invariant_args && !has_intervening_conflict {
        Ok(LoopWritePlan::CoalesceToSingleWrite)
    } else {
        Ok(LoopWritePlan::KeepInLoop)
    }
}

/// Descriptor for one side of an unordered concurrent external write pair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConcurrentWriteSite {
    /// Operation label.
    pub op_name: String,
    /// Target port identifier.
    pub port_id: u64,
    /// Optional statically resolved key identity.
    pub key_expr_id: Option<u64>,
    /// Declared port commutation class.
    pub commutes: Commutes,
    /// Whether this write is individually `idempotentWrite == true`.
    pub idempotent_write: bool,
}

/// Rejects overlapping non-commuting concurrent writes EVEN WHEN BOTH carry
/// `idempotentWrite == true` (`design/05-09 §3.4`: idempotency does not imply
/// commutativity).
pub fn check_concurrent_idempotent_writes(
    first: &ConcurrentWriteSite,
    second: &ConcurrentWriteSite,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if first.port_id != second.port_id {
        return Ok(());
    }
    let both_commute = matches!(first.commutes, Commutes::All | Commutes::Keypath)
        && matches!(second.commutes, Commutes::All | Commutes::Keypath);
    if both_commute {
        return Ok(());
    }
    let disjoint_keys = first.commutes == Commutes::DistinctKeys
        && second.commutes == Commutes::DistinctKeys
        && matches!(
            (first.key_expr_id, second.key_expr_id),
            (Some(k1), Some(k2)) if k1 != k2
        );
    if disjoint_keys {
        return Ok(());
    }
    Err(Box::new(
        DiagDoc::error(
            E_IDEMPOTENT_CONCURRENT_CONFLICT,
            span,
            format!(
                "concurrent external writes `{}` and `{}` on port#{} may overlap without `#distinctKeys` or commutativity",
                first.op_name, second.op_name, first.port_id
            ),
        )
        .with_note(
            "idempotency (`f(x); f(x) == f(x)`) does not imply commutativity (`f(x); f(y) == f(y); f(x)`); sequence with `@after(...)` or prove `#distinctKeys`",
        ),
    ))
}

/// Resilience combinator kind subject to `idempotentWrite` checking (`design/05-09 §4.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ResiliencePolicyKind {
    /// `retry(n, backoff:)` policy.
    Retry,
    /// `hedge(timeout:)` tail-latency backup request policy.
    Hedge,
}

impl ResiliencePolicyKind {
    /// Diagnostic code emitted on non-idempotent rejection.
    #[must_use]
    pub const fn error_code(self) -> &'static str {
        match self {
            Self::Retry => E_NON_IDEMPOTENT_RETRY,
            Self::Hedge => E_NON_IDEMPOTENT_HEDGE,
        }
    }

    /// Surface combinator name.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Retry => "retry",
            Self::Hedge => "hedge",
        }
    }
}

/// Enforces `design/05-09 §4.1`: admits `retry` / `hedge` iff `!writes_external`,
/// `idempotent_write == true`, or `has_idempotency_key == true`; otherwise fails
/// closed with [`E_NON_IDEMPOTENT_RETRY`] or [`E_NON_IDEMPOTENT_HEDGE`].
pub fn check_retry_or_hedge_idempotency(
    summary: &IdempotentWriteSummary,
    policy: ResiliencePolicyKind,
    has_idempotency_key: bool,
    op_name: &str,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if summary.allows_retry_or_hedge(has_idempotency_key) {
        return Ok(());
    }
    let insert_at = Span::new(span.file, span.start, span.start);
    let diag = DiagDoc::error(
        policy.error_code(),
        span,
        format!(
            "`{}` refused on non-idempotent external write `{op_name}` (`{:?}`)",
            policy.label(),
            summary.reason
        ),
    )
    .with_note(
        "supply an explicit idempotency-key witness or target an `@idempotent` port operation",
    )
    .with_repair(
        RepairOption::single(
            insert_at,
            "with idempotencyKey(reqId) ",
            "attach an explicit deduplicating idempotency-key witness",
        )
        .with_safety(RepairSafety::LocalControlOrFallback),
    );
    Err(Box::new(diag))
}

/// Static certificate proving a recovery or cleanup sequence duplicate-safe
/// (`op(x) else #timeout -> op(x)` or `onError + close`; `design/05-09 §4.1–§4.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecoveryCert {
    /// Operation certified safe under duplicate execution.
    pub op_name: String,
    /// `true` iff certified via `ResourceSpec::close` latch idempotency.
    pub via_close_latch: bool,
}

/// Certifies an explicit error-recovery or multi-path cleanup sequence
/// (`op(x) else #timeout -> op(x)`, `onError` + `close`) iff both paths are
/// deterministic, pure or `idempotentWrite == true`, and their composition
/// `[primary, recovery]` satisfies Normative Rule 2 without non-idempotent
/// writes, same-port RMW interference, or conflicting overlapping writes.
pub fn certify_recovery_or_cleanup_sequence(
    primary: &EffectOpNode,
    recovery: &EffectOpNode,
    span: Span,
) -> Result<RecoveryCert, Box<DiagDoc>> {
    if !primary.args_deterministic || !recovery.args_deterministic {
        return Err(Box::new(
            DiagDoc::error(
                E_NON_IDEMPOTENT_RETRY,
                span,
                format!(
                    "recovery sequence for `{}` requires deterministic arguments",
                    primary.op_name
                ),
            )
            .with_note("non-deterministic arguments can diverge on recovery replay"),
        ));
    }
    let composed = compose_effect_sequence(&[primary.clone(), recovery.clone()]);
    if !composed.idempotent_write {
        return Err(Box::new(
            DiagDoc::error(
                E_NON_IDEMPOTENT_RETRY,
                span,
                format!(
                    "recovery sequence `{}` -> `{}` is not composite-idempotent ({:?})",
                    primary.op_name, recovery.op_name, composed.reason
                ),
            )
            .with_note(
                "error recovery and duplicate cleanup require composite `idempotentWrite == true`",
            ),
        ));
    }
    let via_close_latch = primary.is_resource_close || recovery.is_resource_close;
    Ok(RecoveryCert {
        op_name: primary.op_name.clone(),
        via_close_latch,
    })
}
