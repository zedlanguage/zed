//! Enforcement of `idempotentWrite` rejections (`0 != 1`, `design/05-09 §3`),
//! sound exploitations (`1 == 2`, `design/05-09 §4`), and EOP combinator gating.

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_intern::Interner;
use zed_kernel::port::Commutes;
use zed_resolve::{Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};

pub use super::idempotent::{
    E_EOP_NON_IDEMPOTENT_COMBINATOR, EopCombinatorKind, EopCombinatorSite,
};
use super::idempotent::{
    E_IDEMPOTENT_CONCURRENT_CONFLICT, E_IDEMPOTENT_SPECULATION, E_IDEMPOTENT_ZERO_TRIP_HOIST,
    E_NON_IDEMPOTENT_HEDGE, E_NON_IDEMPOTENT_RETRY, EffectOpNode, IdempotentWriteSummary,
    compose_effect_sequence,
};
use super::{EffectTable, ExternalEffects};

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

/// Static effect gate for `Retry`, `Hedge`, `Race`, and `PurePar` (`design/05-09 §§3–4`).
///
/// `PurePar` requires `!readsExternal && !writesExternal`; `Retry`/`Hedge`/`Race`
/// require `!writesExternal || idempotentWrite` (or `has_idempotency_key`).
/// Violations fail closed with [`E_EOP_NON_IDEMPOTENT_COMBINATOR`].
pub fn check_eop_combinator_idempotency(site: &EopCombinatorSite<'_>) -> Result<(), Box<DiagDoc>> {
    let writes = site.effects.writes_external || site.idempotency.writes_external;
    match site.kind {
        EopCombinatorKind::PurePar if !site.effects.reads_external && !writes => Ok(()),
        EopCombinatorKind::PurePar => {
            let msg = format!(
                "pure parallel `{}` requires `!readsExternal && !writesExternal`, got `{}` (reads={}, writes={writes})",
                site.kind.label(),
                site.op_name,
                site.effects.reads_external,
            );
            Err(Box::new(DiagDoc::error(E_EOP_NON_IDEMPOTENT_COMBINATOR, site.span, msg).with_note(
                "pure `&&&`/`|||` forbids external reads/writes even under `@idempotentWrite` (`0 != 1`)",
            )))
        }
        EopCombinatorKind::Retry | EopCombinatorKind::Hedge | EopCombinatorKind::Race
            if !writes || site.idempotency.idempotent_write || site.has_idempotency_key =>
        {
            Ok(())
        }
        EopCombinatorKind::Retry | EopCombinatorKind::Hedge | EopCombinatorKind::Race => {
            let at = Span::new(site.span.file, site.span.start, site.span.start);
            let msg = format!(
                "`{}` refused on non-idempotent external write `{}` (`{:?}`)",
                site.kind.label(),
                site.op_name,
                site.idempotency.reason,
            );
            let rep =
                RepairOption::single(at, "@idempotentWrite ", "mark write `@idempotentWrite`")
                    .with_safety(RepairSafety::LocalControlOrFallback);
            Err(Box::new(
                DiagDoc::error(E_EOP_NON_IDEMPOTENT_COMBINATOR, site.span, msg)
                    .with_note("annotate with `@idempotentWrite` or supply an `idempotencyKey`")
                    .with_repair(rep),
            ))
        }
    }
}

/// Strictly iterative `O(|AST|)` gate over all `retry`/`hedge`/`race` and `&&&`/`|||` sites.
#[must_use]
pub fn check_unit_eop_combinators(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    effects: &EffectTable,
    interner: &Interner,
) -> Vec<DiagDoc> {
    let mut diags = Vec::new();
    let mut gate = |kind, target, has_idempotency_key, span| {
        let (effects, sum, op_name) = resolve_eop_thunk(ast, target, resolved, effects, interner);
        let site = EopCombinatorSite {
            kind,
            effects,
            idempotency: &sum,
            has_idempotency_key,
            op_name,
            span,
        };
        if let Err(d) = check_eop_combinator_idempotency(&site) {
            diags.push(*d);
        }
    };
    let resolve_kind = |sym| interner.resolve(sym).and_then(EopCombinatorKind::from_name);
    for raw in 0..ast.expr_count() {
        let eid = ExprId(raw as u32);
        let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let (kind, recv, args) = match ast.expr(eid) {
            Some(Expr::ParBool { operands, .. }) => {
                operands
                    .iter()
                    .for_each(|&op| gate(EopCombinatorKind::PurePar, op, false, span));
                continue;
            }
            Some(Expr::Call { callee, args }) => match ast.expr(*callee) {
                Some(Expr::Name(s)) if resolve_kind(*s).is_some() => (
                    resolve_kind(*s).unwrap_or(EopCombinatorKind::Retry),
                    None,
                    args.as_slice(),
                ),
                _ => continue,
            },
            Some(Expr::MethodCall {
                receiver,
                method,
                args,
            }) => match resolve_kind(*method) {
                Some(k) => (k, Some(*receiver), args.as_slice()),
                None => continue,
            },
            _ => continue,
        };
        let hk = args.iter().any(|a| {
            a.label
                .and_then(|s| interner.resolve(s))
                .is_some_and(|l| l == "key" || l == "idempotencyKey")
        });
        for t in recv.into_iter().chain(
            args.iter()
                .filter(|a| a.label.is_none())
                .filter_map(|a| a.value),
        ) {
            gate(kind, t, hk, span);
        }
    }
    diags
}

fn resolve_eop_thunk<'a>(
    ast: &AstArena,
    root: ExprId,
    resolved: &ResolvedUnit,
    effects: &EffectTable,
    interner: &'a Interner,
) -> (ExternalEffects, IdempotentWriteSummary, &'a str) {
    let (mut cur, mut eff) = (root, effects.expr_effects(root));
    loop {
        let (res_id, label) = match ast.expr(cur) {
            Some(Expr::Annotated { expr: i, .. }) => {
                (eff, cur) = (eff | effects.expr_effects(*i), *i);
                continue;
            }
            Some(Expr::Lambda { body, .. }) => {
                (eff, cur) = (
                    eff | effects.lambda_effects(cur) | effects.expr_effects(*body),
                    *body,
                );
                continue;
            }
            Some(Expr::Block {
                stmts,
                tail: Some(t),
            }) if stmts.is_empty() => {
                (eff, cur) = (eff | effects.expr_effects(*t), *t);
                continue;
            }
            Some(Expr::Name(s)) => (Some(cur), interner.resolve(*s).unwrap_or("op")),
            Some(Expr::Call { callee, .. }) => (
                Some(*callee),
                ast.expr(*callee)
                    .and_then(|e| match e {
                        Expr::Name(s) => interner.resolve(*s),
                        _ => None,
                    })
                    .unwrap_or("call"),
            ),
            _ => (None, "expr"),
        };
        return match res_id.and_then(|id| resolved.expr_resolution(id)) {
            Some(Resolution::Single(d)) => (
                eff | effects.def_effects(*d),
                effects.def_idempotency_summary(*d).clone(),
                label,
            ),
            _ if eff.writes_external => {
                (eff, IdempotentWriteSummary::unknown_non_idempotent(), label)
            }
            _ => (eff, IdempotentWriteSummary::pure(), label),
        };
    }
}
