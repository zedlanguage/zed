//! Deterministic backoff equality-saturation scheduler (`R7-02a/ematch-rules`).
//!
//! Runs strictly ordered read-only e-matching -> guarded RHS instantiation ->
//! deferred `rebuild` waves with per-rule exponential match-cap backoff,
//! `@cryptosafe` secret/wipe protection, strict IEEE float isolation, exact
//! constant folding, and n-ary AC multiset reduction.

#![forbid(unsafe_code)]

use thiserror::Error;

use super::acyclicity::{RuleAdmissionError, check_weak_term_acyclicity};
use super::analysis::{ConstLattice, MergeReason};
use super::core::EGraph;
use super::ematch::{EGraphIndex, EmatchConfig, EmatchHit, EmatchProgram};
use super::ematch_vm::run_ematch_indexed_tracked;
use super::fold::{TaintState, apply_const_folds, apply_nary_ac_reductions, map_limit_stop};
use super::node::{EClassId, EGraphError, EUnaryOp};
use super::pat::{EPat, EPatNode, EmatchError};
use super::rules::{EGraphRewriteRule, ProofLawSet};

/// Configuration for [`BackoffScheduler`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SchedulerConfig {
    /// Maximum saturation iterations to execute before stopping.
    pub max_iterations: usize,
    /// Maximum total e-class merges applied across all iterations.
    pub max_total_merges: usize,
    /// Initial per-rule match cap per iteration before exponential backoff engages.
    pub default_match_limit: usize,
    /// Initial backoff ban length (in iterations) when a rule hits its match cap.
    pub default_ban_length: usize,
    /// Upper cap on exponential ban length.
    pub max_ban_length: usize,
    /// Maximum VM instruction steps allowed per rule invocation.
    pub max_vm_steps: usize,
    /// Active proof-grade law capability flags.
    pub active_flags: ProofLawSet,
    /// Enables exact `Int`/`Bool` constant folding via `ConstLattice`.
    pub enable_const_fold: bool,
    /// Enables n-ary (`arity >= 3`) AC multiset identity/annihilator/idempotent reduction.
    pub enable_ac_reduce: bool,
    /// When `true`, statically enforces [`check_weak_term_acyclicity`] before running.
    pub check_acyclicity: bool,
}

impl Default for SchedulerConfig {
    fn default() -> Self {
        Self {
            max_iterations: 30,
            max_total_merges: 100_000,
            default_match_limit: 1_000,
            default_ban_length: 5,
            max_ban_length: 64,
            max_vm_steps: 200_000,
            active_flags: ProofLawSet::EXACT_DEFAULT,
            enable_const_fold: true,
            enable_ac_reduce: true,
            check_acyclicity: false,
        }
    }
}

impl SchedulerConfig {
    /// Validates that every numeric limit field is strictly positive.
    pub fn validate(&self) -> Result<(), EmatchError> {
        for (val, field) in [
            (self.max_iterations, "max_iterations"),
            (self.max_total_merges, "max_total_merges"),
            (self.default_match_limit, "default_match_limit"),
            (self.default_ban_length, "default_ban_length"),
            (self.max_ban_length, "max_ban_length"),
            (self.max_vm_steps, "max_vm_steps"),
        ] {
            if val == 0 {
                return Err(EmatchError::InvalidLimit { field });
            }
        }
        Ok(())
    }
}

/// Deterministic termination reason reported by [`BackoffScheduler::saturate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SaturationStopReason {
    /// Reached full fixpoint (`0` new merges with zero banned rules remaining).
    Saturated,
    /// Reached `max_iterations`.
    IterLimit,
    /// Reached `max_total_merges`.
    MergeLimit,
    /// Hit `EGraphLimits::max_nodes` during RHS instantiation.
    NodeLimit,
    /// Hit `EGraphLimits::max_classes` during RHS instantiation.
    ClassLimit,
    /// Hit `EGraphLimits::max_rebuild_steps` during deferred congruence closure.
    RebuildLimit,
    /// Hit `EGraphLimits::max_ac_arity` during AC flattening.
    AcArityLimit,
    /// E-matching VM hit `SchedulerConfig::max_vm_steps` before reaching fixpoint.
    VmStepLimit,
}

/// Summary metrics emitted by [`BackoffScheduler::saturate`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct SaturationReport {
    /// Number of iterations executed.
    pub iterations: usize,
    /// Total non-trivial merges applied (rules + constant folds + AC reductions).
    pub total_merges: usize,
    /// Total explicit rule applications that merged two distinct classes.
    pub rule_merges: usize,
    /// Total candidate rule matches skipped due to `@cryptosafe`/flag/float guards.
    pub skipped_by_guard: usize,
    /// Total times any rule triggered exponential backoff.
    pub backoff_bans: usize,
    /// Final termination reason.
    pub stop_reason: Option<SaturationStopReason>,
}

/// Errors returned by [`BackoffScheduler::saturate`] on invalid configuration,
/// invalid rules, or failed weak term-acyclicity admission.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SaturationError {
    /// Invalid pattern, rule, or configuration bound.
    #[error("e-matcher error: {0}")]
    Ematch(#[from] EmatchError),
    /// Static weak term-acyclicity admission failed.
    #[error("rule admission failed: {0}")]
    Admission(#[from] RuleAdmissionError),
    /// Unexpected e-graph handle error.
    #[error("e-graph error: {0}")]
    EGraph(#[from] EGraphError),
}

struct CompiledRule<'a> {
    rule: &'a EGraphRewriteRule,
    program: EmatchProgram,
    retained_var_slots: Vec<usize>,
    dropped_var_slots: Vec<usize>,
    rhs_has_float: bool,
    rhs_has_wipe: bool,
    match_limit: usize,
    ban_length: usize,
    ban_remaining: usize,
}

/// Deterministic backoff-based equality-saturation scheduler.
#[derive(Clone, Copy, Debug, Default)]
pub struct BackoffScheduler {
    config: SchedulerConfig,
}

impl BackoffScheduler {
    /// Creates a validated [`BackoffScheduler`] from `config`.
    pub fn new(config: SchedulerConfig) -> Result<Self, EmatchError> {
        config.validate()?;
        Ok(Self { config })
    }

    /// Runs deterministic equality saturation on `eg` under `rules` until
    /// fixpoint or an explicit budget limit is reached.
    pub fn saturate(
        &self,
        eg: &mut EGraph,
        rules: &[EGraphRewriteRule],
    ) -> Result<SaturationReport, SaturationError> {
        if self.config.check_acyclicity {
            check_weak_term_acyclicity(rules)?;
        }
        let mut compiled = compile_rules(rules, self.config)?;
        let mut report = SaturationReport::default();

        if !eg.is_clean()
            && let Err(err) = eg.rebuild()
        {
            report.stop_reason = Some(map_limit_stop(err)?);
            return Ok(report);
        }

        for _ in 0..self.config.max_iterations {
            unban_if_all_banned(&mut compiled);
            report.iterations += 1;

            let index = EGraphIndex::build(eg);
            let mut taint = TaintState::build(eg);
            let (matched_batches, vm_step_limited) =
                self.match_iteration(&index, &mut compiled, &mut report);

            let iter_merges = self.apply_iteration(
                eg,
                &index,
                &mut taint,
                &compiled,
                &matched_batches,
                &mut report,
            )?;
            if report.stop_reason.is_some() {
                if let Err(err) = eg.rebuild() {
                    report.stop_reason = Some(map_limit_stop(err)?);
                }
                return Ok(report);
            }
            let rstats = match eg.rebuild() {
                Ok(stats) => stats,
                Err(err) => {
                    report.stop_reason = Some(map_limit_stop(err)?);
                    return Ok(report);
                }
            };
            if iter_merges == 0
                && rstats.congruence_merges == 0
                && !fast_forward_banned(&mut compiled)
            {
                report.stop_reason = Some(if vm_step_limited {
                    SaturationStopReason::VmStepLimit
                } else {
                    SaturationStopReason::Saturated
                });
                return Ok(report);
            }
        }
        report.stop_reason = Some(SaturationStopReason::IterLimit);
        Ok(report)
    }

    fn match_iteration(
        &self,
        index: &EGraphIndex,
        compiled: &mut [CompiledRule<'_>],
        report: &mut SaturationReport,
    ) -> (Vec<(usize, Vec<EmatchHit>)>, bool) {
        let mut matched_batches = Vec::new();
        let mut any_step_limited = false;
        for (idx, cr) in compiled.iter_mut().enumerate() {
            if cr.ban_remaining > 0 {
                cr.ban_remaining -= 1;
                continue;
            }
            let em_cfg = EmatchConfig {
                max_matches_per_rule: cr.match_limit,
                max_vm_steps: self.config.max_vm_steps,
            };
            let (hits, step_limited) =
                run_ematch_indexed_tracked(index, &cr.program, em_cfg).unwrap_or_default();
            any_step_limited |= step_limited;
            if hits.len() >= cr.match_limit {
                cr.ban_remaining = cr.ban_length;
                cr.match_limit = cr.match_limit.saturating_mul(2);
                cr.ban_length = cr
                    .ban_length
                    .saturating_mul(2)
                    .min(self.config.max_ban_length);
                report.backoff_bans += 1;
            }
            if !hits.is_empty() {
                matched_batches.push((idx, hits));
            }
        }
        (matched_batches, any_step_limited)
    }

    fn apply_iteration(
        &self,
        eg: &mut EGraph,
        index: &EGraphIndex,
        taint: &mut TaintState,
        compiled: &[CompiledRule<'_>],
        batches: &[(usize, Vec<EmatchHit>)],
        report: &mut SaturationReport,
    ) -> Result<usize, SaturationError> {
        let mut iter_merges = 0usize;
        for (r_idx, hits) in batches {
            let cr = &compiled[*r_idx];
            for hit in hits {
                if self.apply_rule_hit(eg, taint, cr, hit, report)? {
                    iter_merges += 1;
                }
                if report.stop_reason.is_some() {
                    return Ok(iter_merges);
                }
            }
        }
        if self.config.enable_const_fold {
            iter_merges += apply_const_folds(eg, index, taint, self.config, report)?;
            if report.stop_reason.is_some() {
                return Ok(iter_merges);
            }
        }
        if self.config.enable_ac_reduce {
            iter_merges += apply_nary_ac_reductions(eg, index, taint, self.config, report)?;
        }
        Ok(iter_merges)
    }

    fn apply_rule_hit(
        &self,
        eg: &mut EGraph,
        taint: &mut TaintState,
        cr: &CompiledRule<'_>,
        hit: &EmatchHit,
        report: &mut SaturationReport,
    ) -> Result<bool, SaturationError> {
        let root = EClassId(eg.uf_ref().find_immutable(hit.root.0));
        let (allowed, retained_wipe, retained_float) =
            check_rule_hit_guards(eg, taint, cr, root, &hit.subst, self.config.active_flags);
        if !allowed {
            report.skipped_by_guard += 1;
            return Ok(false);
        }
        let rhs_cid = match cr
            .rule
            .rhs
            .instantiate(eg, &hit.subst, cr.program.var_slots())
        {
            Ok(c) => c,
            Err(err) => {
                report.stop_reason = Some(map_limit_stop(err)?);
                return Ok(false);
            }
        };
        let rhs_data = &eg.classes_ref()[rhs_cid.0 as usize];
        let rhs_float = cr.rhs_has_float
            || retained_float
            || matches!(
                rhs_data.const_val,
                ConstLattice::F64(_) | ConstLattice::F32(_)
            );
        let rhs_wipe = cr.rhs_has_wipe || retained_wipe || rhs_data.has_wipe;
        let flip_seeds = taint.collect_merge_flip_seeds(eg, root, rhs_cid, rhs_float, rhs_wipe);
        let reason = MergeReason::Explicit {
            rule_id: cr.rule.id,
            safety: cr.rule.safety,
        };
        match eg.union(root, rhs_cid, reason) {
            Ok((merged, true)) => {
                taint.apply_merge_flip_seeds(eg, merged, flip_seeds);
                report.total_merges += 1;
                report.rule_merges += 1;
                if report.total_merges >= self.config.max_total_merges {
                    report.stop_reason = Some(SaturationStopReason::MergeLimit);
                }
                Ok(true)
            }
            Ok((_, false)) => Ok(false),
            Err(EGraphError::SecretInvariantViolation { .. }) => {
                report.skipped_by_guard += 1;
                Ok(false)
            }
            Err(other) => Err(SaturationError::EGraph(other)),
        }
    }
}

fn check_rule_hit_guards(
    eg: &EGraph,
    taint: &TaintState,
    cr: &CompiledRule<'_>,
    root: EClassId,
    subst: &[EClassId],
    active_flags: ProofLawSet,
) -> (bool, bool, bool) {
    let uf = eg.uf_ref();
    let (root_sec, bound_sec, any_wipe, any_float) = classify_hit(eg, taint, root, subst);
    let drops_wipe = cr
        .dropped_var_slots
        .iter()
        .any(|&slot| taint.is_wipe(EClassId(uf.find_immutable(subst[slot].0))));
    let retained_wipe = cr
        .retained_var_slots
        .iter()
        .any(|&slot| taint.is_wipe(EClassId(uf.find_immutable(subst[slot].0))));
    let retained_float = cr
        .retained_var_slots
        .iter()
        .any(|&slot| taint.is_float(EClassId(uf.find_immutable(subst[slot].0))));
    let elides_wipe = drops_wipe || (taint.is_wipe(root) && !(cr.rhs_has_wipe || retained_wipe));
    let allowed = !elides_wipe
        && cr
            .rule
            .is_permitted(active_flags, root_sec, bound_sec, any_wipe, any_float);
    (allowed, retained_wipe, retained_float)
}

fn compile_rules<'a>(
    rules: &'a [EGraphRewriteRule],
    config: SchedulerConfig,
) -> Result<Vec<CompiledRule<'a>>, EmatchError> {
    let mut order: Vec<(u32, usize)> = rules
        .iter()
        .enumerate()
        .map(|(idx, r)| (r.id, idx))
        .collect();
    order.sort_unstable();
    let mut out = Vec::with_capacity(rules.len());
    for (_, idx) in order {
        let rule = &rules[idx];
        rule.rhs.validate_rhs_vars(&rule.lhs)?;
        let program = EmatchProgram::compile_valid(&rule.lhs);
        let rhs_vars = rule.rhs.collect_vars();
        let mut retained_var_slots = Vec::new();
        let mut dropped_var_slots = Vec::new();
        for (slot, v) in program.vars().iter().enumerate() {
            if rhs_vars.binary_search(v).is_ok() {
                retained_var_slots.push(slot);
            } else {
                dropped_var_slots.push(slot);
            }
        }
        let (rhs_has_float, rhs_has_wipe) = scan_pat_taint_markers(&rule.rhs);
        out.push(CompiledRule {
            rule,
            program,
            retained_var_slots,
            dropped_var_slots,
            rhs_has_float,
            rhs_has_wipe,
            match_limit: config.default_match_limit,
            ban_length: config.default_ban_length,
            ban_remaining: 0,
        });
    }
    Ok(out)
}

fn scan_pat_taint_markers(pat: &EPat) -> (bool, bool) {
    let nodes = pat.nodes();
    let mut visited = vec![false; nodes.len()];
    let mut stack = vec![pat.root()];
    let (mut has_float, mut has_wipe) = (false, false);
    while let Some(pid) = stack.pop() {
        let idx = pid.0 as usize;
        if visited[idx] {
            continue;
        }
        visited[idx] = true;
        match &nodes[idx] {
            EPatNode::ConstF64(_) | EPatNode::ConstF32(_) => has_float = true,
            EPatNode::Unary(EUnaryOp::Wipe, a) => {
                has_wipe = true;
                stack.push(*a);
            }
            other => other.for_each_child(|c| stack.push(c)),
        }
    }
    (has_float, has_wipe)
}

fn unban_if_all_banned(compiled: &mut [CompiledRule<'_>]) {
    if !compiled.is_empty() && compiled.iter().all(|c| c.ban_remaining > 0) {
        let _ = fast_forward_banned(compiled);
    }
}

fn fast_forward_banned(compiled: &mut [CompiledRule<'_>]) -> bool {
    let min_ban = compiled
        .iter()
        .filter(|c| c.ban_remaining > 0)
        .map(|c| c.ban_remaining)
        .min();
    if let Some(delta) = min_ban {
        for cr in compiled {
            cr.ban_remaining = cr.ban_remaining.saturating_sub(delta);
        }
        return true;
    }
    false
}

fn classify_hit(
    eg: &EGraph,
    taint: &TaintState,
    root: EClassId,
    subst: &[EClassId],
) -> (bool, bool, bool, bool) {
    let uf = eg.uf_ref();
    let classes = eg.classes_ref();
    let r_data = &classes[root.0 as usize];
    let root_sec = r_data.secret;
    let mut bound_sec = false;
    let mut any_wipe = r_data.has_wipe || taint.is_wipe(root);
    let mut any_float = taint.is_float(root);
    for &raw_b in subst {
        let b = EClassId(uf.find_immutable(raw_b.0));
        bound_sec |= classes[b.0 as usize].secret;
        any_wipe |= classes[b.0 as usize].has_wipe || taint.is_wipe(b);
        any_float |= taint.is_float(b);
    }
    (root_sec, bound_sec, any_wipe, any_float)
}
