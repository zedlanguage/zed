//! Monotone taint lattice (`#clean < #untrusted` plus user-extensible finite
//! security labels), `@sanitizer` boundary verification and audit reporting,
//! SQL/command/markup/regex injection sink checking, Corpus `#20` verification,
//! dead-branch exclusion via [`crate::effects::EffectTable`], and quiescent
//! [`TaintSummary`] publication (`R6-01b/taint-facet`, `design/04-04 §6.1`,
//! `design/05-02 §2.5 & §2.10`).
//!
//! All passes are strictly iterative `O(|AST| + V + E)` with zero unbounded
//! recursion, zero global caches, and `O(1)` zero-allocation summary queries.

#![forbid(unsafe_code)]

mod analyze;
mod bind_helpers;
mod call_chains;
mod closure;
mod closure_env;
mod closure_env_map;
mod closure_env_prop;
mod closure_env_ret;
mod collect;
mod defaults;
mod dispatch_work;
mod env_arena;
mod eval;
mod eval_call;
mod field_flow;
mod flow_worklist;
mod hof;
mod hof_carry;
mod hof_dispatch;
mod lattice;
mod outer_calls;
mod param_flow;
mod param_mask;
mod path_map;
mod sink_demand;
mod sink_flow;
mod sink_nested;
mod sink_unresolved;
mod sink_val;
mod sinks;
mod struct_defaults;
mod transfer;

use zed_diag::DiagBag;
use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, DeclId, ExprId};

use crate::effects::{EffectTable, FactSummary};
use crate::env::TypedUnit;

pub use self::analyze::analyze_unit_taint;
pub(crate) use self::analyze::analyze_unit_taint_full;
pub use self::lattice::{
    MAX_TAINT_LABELS, TaintLabelId, TaintLattice, TaintLatticeError, TaintSet,
};
pub use self::sinks::{
    SanitizerAuditEntry, TaintConfig, TaintSinkKind, TaintSinkRule, TaintViolation,
    TaintViolationKind, check_taint_without_rejected,
};
pub(crate) use self::transfer::direct_external_source_taint;

/// Permanent diagnostic code emitted when tainted data reaches a clean-only sink.
pub const E_TAINT_SINK_VIOLATION: &str = "E_TAINT_SINK_VIOLATION";
/// Permanent diagnostic code emitted when a non-`@sanitizer` function lowers taint on return.
pub const E_TAINT_RETURN_VIOLATION: &str = "E_TAINT_RETURN_VIOLATION";
/// Permanent diagnostic code emitted when a tainted argument violates a parameter taint bound.
pub const E_TAINT_PARAM_VIOLATION: &str = "E_TAINT_PARAM_VIOLATION";
/// Permanent diagnostic code emitted when attempting `without taint(...)` (`design/04-04 §2.3.5`).
pub const E_TAINT_NOT_REMOVABLE: &str = "E_TAINT_NOT_REMOVABLE";
/// Permanent diagnostic code emitted for malformed `taint(...)` facet arguments.
pub const E_TAINT_INVALID_FACET: &str = "E_TAINT_INVALID_FACET";
/// Framed BLAKE3 tag for quiescent [`TaintSummary`] content digests (`design/05-02 §2.10`).
pub const TAINT_SUMMARY_HASH_TAG: &str = "zed.check.taint.summary.v1";

static CLEAN_TAINT_SUMMARY: TaintSummary = TaintSummary {
    value_taint: TaintSet::CLEAN,
    domain_taint: TaintSet::CLEAN,
    secret_taint: TaintSet::CLEAN,
    param_to_return_mask: 0,
    param_sink_mask: 0,
    is_sanitizer: false,
    in_cryptosafe: false,
    declared_return_taint: None,
    digest: Digest::ZERO,
};

/// Quiescent, dead-branch-excluded taint summary published per definition,
/// expression, or lambda (`design/04-04 §6.1`, `design/05-02 §2.1 & §2.10`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TaintSummary {
    /// Direct value taint produced along live paths (independent of caller arguments).
    pub value_taint: TaintSet,
    /// Collection/control domain taint from live `where`/`rekey`/`group` predicates.
    pub domain_taint: TaintSet,
    /// Secret labels preserved across `@sanitizer` inside `@cryptosafe` scopes (`§7.1`).
    pub secret_taint: TaintSet,
    /// Bitmask of callable parameter indices (`0..63`, bit 63 saturates `>= 63`) flowing to return.
    pub param_to_return_mask: u64,
    /// Bitmask of parameter indices (`0..63`, bit 63 saturates `>= 63`) reaching a clean-only sink.
    pub param_sink_mask: u64,
    /// `true` iff this definition is an auditable `@sanitizer` boundary.
    pub is_sanitizer: bool,
    /// `true` iff this node resides inside a `@cryptosafe` scope.
    pub in_cryptosafe: bool,
    /// Explicit declared return taint bound (`-> T with taint(...)`), if any.
    pub declared_return_taint: Option<TaintSet>,
    /// Interner-independent framed BLAKE3 digest for quiescent early cutoff.
    pub digest: Digest,
}

impl TaintSummary {
    /// Returns the clean bottom summary (`#clean`, no domain taint, no param flow).
    #[must_use]
    pub const fn clean() -> Self {
        CLEAN_TAINT_SUMMARY
    }

    /// Returns the joined effective taint (`value_taint | domain_taint`) in `O(1)`.
    #[must_use]
    pub const fn effective_taint(&self) -> TaintSet {
        self.value_taint.join(self.domain_taint)
    }

    /// Returns `true` in `O(1)` iff both value and domain taints are `#clean`.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.effective_taint().is_clean()
    }

    /// Returns `true` in `O(1)` iff `label` is present in the effective taint set.
    #[must_use]
    pub fn has_label(&self, lattice: &TaintLattice, label: TaintLabelId) -> bool {
        lattice.le(lattice.singleton(label), self.effective_taint())
    }

    /// Returns `true` in `O(1)` iff parameter `idx` flows to the callable's return.
    #[must_use]
    pub const fn param_flows_to_return(&self, idx: usize) -> bool {
        (self.param_to_return_mask & hof_carry::param_bit(idx)) != 0
    }

    /// Evaluates the call-site output taint when calling a function carrying `self`
    /// with argument taint sets `arg_taints` in `O(arg_taints.len())` (zero allocations).
    #[must_use]
    pub fn apply_to_args(&self, arg_taints: &[TaintSet]) -> TaintSet {
        if self.is_sanitizer {
            return self.declared_return_taint.unwrap_or(TaintSet::CLEAN);
        }
        let mut out = self.effective_taint();
        for (idx, &arg_t) in arg_taints.iter().enumerate() {
            if self.param_flows_to_return(idx) {
                out = out.join(arg_t);
            }
        }
        out
    }

    /// Merges the canonical maximal taint labels of `self` into an existing
    /// [`FactSummary`] for `zed-stage` specialization deduplication (`design/05-02 §2.10`).
    pub fn merge_into_fact_summary(
        &self,
        lattice: &TaintLattice,
        interner: &mut Interner,
        dst: &mut FactSummary,
    ) {
        let mut syms: Vec<SymId> = lattice
            .minimal_upper_names(self.effective_taint().join(self.secret_taint))
            .into_iter()
            .map(|name| interner.intern(name))
            .collect();
        syms.sort_unstable();
        syms.dedup();
        let mut delta = FactSummary::empty();
        delta.taints = syms;
        dst.join_in_place(&delta);
    }

    /// Lifts live taint symbols from a [`FactSummary`] into a [`TaintSummary`].
    #[must_use]
    pub fn from_fact_summary(
        facts: &FactSummary,
        lattice: &mut TaintLattice,
        interner: &Interner,
    ) -> Self {
        let mut set = TaintSet::CLEAN;
        for &sym in &facts.taints {
            if let Some(name) = interner.resolve(sym) {
                set = set.join(lattice.label_set_or_top(name));
            }
        }
        let mut out = Self {
            value_taint: set,
            domain_taint: TaintSet::CLEAN,
            secret_taint: TaintSet::CLEAN,
            param_to_return_mask: 0,
            param_sink_mask: 0,
            is_sanitizer: false,
            in_cryptosafe: false,
            declared_return_taint: None,
            digest: Digest::ZERO,
        };
        out.digest = compute_taint_summary_digest(&out, lattice);
        out
    }
}

/// Computes an interner-independent framed BLAKE3 digest for a [`TaintSummary`].
#[must_use]
pub fn compute_taint_summary_digest(summary: &TaintSummary, lattice: &TaintLattice) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(TAINT_SUMMARY_HASH_TAG);
    lattice.write_canonical_set(&mut h, summary.value_taint);
    lattice.write_canonical_set(&mut h, summary.domain_taint);
    lattice.write_canonical_set(&mut h, summary.secret_taint);
    h.write_u64(summary.param_to_return_mask);
    h.write_u64(summary.param_sink_mask);
    h.write_bool(summary.is_sanitizer);
    h.write_bool(summary.in_cryptosafe);
    h.write_option(summary.declared_return_taint.as_ref(), |h, &t| {
        lattice.write_canonical_set(h, t);
    });
    h.finish()
}

/// Dense unit-wide table of quiescent [`TaintSummary`] facts, auditable
/// `@sanitizer` trust points, and taint diagnostics (`O(1)` zero-allocation queries).
#[derive(Clone, Debug)]
pub struct TaintTable {
    /// Finite taint lattice populated with `#clean < #untrusted` plus unit labels.
    pub lattice: TaintLattice,
    /// Per-definition quiescent taint summaries (`DefId -> TaintSummary`).
    pub def_summaries: DenseMap<DefId, TaintSummary>,
    /// Per-expression quiescent taint summaries (`ExprId.0 -> TaintSummary`).
    pub expr_summaries: DenseMap<u32, TaintSummary>,
    /// Per-lambda invocation taint summaries (`ExprId.0 -> TaintSummary`).
    pub lambda_summaries: DenseMap<u32, TaintSummary>,
    /// Auditable trust-point inventory of every `@sanitizer` boundary (`§6.1(3)`).
    pub sanitizers: Vec<SanitizerAuditEntry>,
    /// Structured taint violations discovered along live paths.
    pub violations: Vec<TaintViolation>,
    /// Collected diagnostic bag ready for compiler reporting.
    pub diags: DiagBag,
}

impl TaintTable {
    /// Returns the quiescent [`TaintSummary`] for definition `def` in `O(1)` (`0 B`).
    #[must_use]
    pub fn def_summary(&self, def: DefId) -> &TaintSummary {
        self.def_summaries.get(def).unwrap_or(&CLEAN_TAINT_SUMMARY)
    }

    /// Returns the quiescent [`TaintSummary`] for expression `expr` in `O(1)` (`0 B`).
    #[must_use]
    pub fn expr_summary(&self, expr: ExprId) -> &TaintSummary {
        self.expr_summaries
            .get(expr.0)
            .unwrap_or(&CLEAN_TAINT_SUMMARY)
    }

    /// Returns the quiescent invocation [`TaintSummary`] for lambda `expr` in `O(1)` (`0 B`).
    #[must_use]
    pub fn lambda_summary(&self, expr: ExprId) -> &TaintSummary {
        self.lambda_summaries
            .get(expr.0)
            .unwrap_or(&CLEAN_TAINT_SUMMARY)
    }

    /// Returns `true` in `O(1)` (`0 B`) iff definition `def` is `#clean`.
    #[must_use]
    pub fn def_is_clean(&self, def: DefId) -> bool {
        self.def_summary(def).is_clean()
    }

    /// Returns `true` in `O(1)` (`0 B`) iff expression `expr` is `#clean`.
    #[must_use]
    pub fn expr_is_clean(&self, expr: ExprId) -> bool {
        self.expr_summary(expr).is_clean()
    }

    /// Returns `true` in `O(1)` (`0 B`) iff definition `def` carries `label`.
    #[must_use]
    pub fn def_has_label(&self, def: DefId, label: TaintLabelId) -> bool {
        self.def_summary(def).has_label(&self.lattice, label)
    }

    /// Returns `true` in `O(1)` (`0 B`) iff expression `expr` carries `label`.
    #[must_use]
    pub fn expr_has_label(&self, expr: ExprId, label: TaintLabelId) -> bool {
        self.expr_summary(expr).has_label(&self.lattice, label)
    }

    /// Returns the precomputed canonical BLAKE3 digest for `def` in `O(1)` (`0 B`).
    #[must_use]
    pub fn def_digest(&self, def: DefId) -> Digest {
        self.def_summary(def).digest
    }

    /// Returns `true` iff any error-severity taint violation was emitted.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diags.has_errors()
    }

    /// Returns total live sanitizer call sites counted across the audit table.
    #[must_use]
    pub fn total_sanitizer_calls(&self) -> usize {
        self.sanitizers.iter().map(|s| s.call_count).sum()
    }
}

/// Runs dead-branch-excluded `O(|AST| + V + E)` taint analysis over a unit with
/// explicit [`TaintConfig`].
#[must_use]
pub fn analyze_unit_taint_with_config(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    selected_calls: Option<&DenseMap<u32, DefId>>,
    effects: &EffectTable,
    interner: &Interner,
    config: &TaintConfig,
) -> TaintTable {
    analyze_unit_taint_full(
        ast,
        top_decls,
        resolved,
        (selected_calls, None),
        effects,
        interner,
        config,
    )
}

/// Convenience entry point running dead-branch-excluded taint analysis directly
/// on a checked [`TypedUnit`] using [`TaintConfig::standard`].
#[must_use]
pub fn check_typed_unit_taint(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> TaintTable {
    analyze::analyze_unit_taint_full(
        ast,
        top_decls,
        resolved,
        (
            Some(&typed.selected_calls),
            Some(&typed.indirect_call_arg_order),
        ),
        &typed.effects,
        interner,
        &TaintConfig::standard(),
    )
}

/// Publishes quiescent taint summaries for every definition in `table` into
/// `effects.def_facts` for downstream `CompileDag` specialization waves.
pub fn publish_taint_summaries_into_effects(
    table: &TaintTable,
    effects: &mut EffectTable,
    interner: &mut Interner,
) {
    let mut defs: Vec<DefId> = table.def_summaries.iter().map(|(d, _)| d).collect();
    defs.sort_by_key(|d| d.0);
    for def in defs {
        let sum = table.def_summary(def);
        if sum.is_clean() && sum.secret_taint.is_clean() {
            continue;
        }
        let mut merged = effects.def_fact_summary(def).clone();
        sum.merge_into_fact_summary(&table.lattice, interner, &mut merged);
        let _ = effects.def_facts.insert(def, merged);
    }
}

fn tv_to_summary(tv: &transfer::TaintVal, lattice: &TaintLattice) -> TaintSummary {
    let mut sum = TaintSummary {
        value_taint: tv.val,
        domain_taint: tv.domain,
        secret_taint: tv.secret,
        param_to_return_mask: tv.param_mask.to_u64_saturated(),
        param_sink_mask: 0,
        is_sanitizer: false,
        in_cryptosafe: false,
        declared_return_taint: None,
        digest: Digest::ZERO,
    };
    sum.digest = compute_taint_summary_digest(&sum, lattice);
    sum
}

fn push_unique_str(out: &mut Vec<String>, name: &str) {
    if !out.iter().any(|s| s == name) {
        out.push(name.to_owned());
    }
}

fn merge_strings(dst: &mut Vec<String>, src: &[String]) -> bool {
    let before = dst.len();
    for s in src {
        push_unique_str(dst, s);
    }
    dst.len() != before
}

fn push_unique_u32(out: &mut Vec<u32>, val: u32) {
    if !out.contains(&val) {
        out.push(val);
    }
}

fn merge_u32s(dst: &mut Vec<u32>, src: &[u32]) -> bool {
    let before = dst.len();
    for &v in src {
        push_unique_u32(dst, v);
    }
    dst.len() != before
}

use self::param_flow::{FnParamRetFlow, ParamFlowRef};
use self::path_map::add_excluded_path;

/// Lattice-mergeable item stored in taint flow vectors and [`IndexedPathMap`].
trait FlowItem: PartialEq + Clone {
    fn try_merge_into(&mut self, incoming: &Self) -> Option<bool> {
        if self == incoming { Some(false) } else { None }
    }
}

impl FlowItem for String {}
impl FlowItem for u32 {}
impl FlowItem for self::env_arena::ClosureBinding {}

impl FlowItem for ParamFlowRef {
    fn try_merge_into(&mut self, incoming: &Self) -> Option<bool> {
        let same = self.owner_nid == incoming.owner_nid
            && self.param_idx == incoming.param_idx
            && self.src_path == incoming.src_path;
        same.then(|| merge_excluded(&mut self.excluded_paths, &incoming.excluded_paths))
    }
}

impl FlowItem for FnParamRetFlow {
    fn try_merge_into(&mut self, incoming: &Self) -> Option<bool> {
        let same = self.dst_path == incoming.dst_path
            && self.param_idx == incoming.param_idx
            && self.src_path == incoming.src_path;
        same.then(|| merge_excluded(&mut self.excluded_paths, &incoming.excluded_paths))
    }
}

fn merge_excluded(dst: &mut Vec<Vec<SymId>>, other: &[Vec<SymId>]) -> bool {
    let next = intersect_excluded_paths(dst, other);
    if next != *dst {
        *dst = next;
        true
    } else {
        false
    }
}

fn intersect_excluded_paths(a: &[Vec<SymId>], b: &[Vec<SymId>]) -> Vec<Vec<SymId>> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for e1 in a {
        if b.iter().any(|e2| e1.starts_with(e2)) {
            add_excluded_path(&mut out, e1);
        }
    }
    for e2 in b {
        if a.iter().any(|e1| e2.starts_with(e1)) {
            add_excluded_path(&mut out, e2);
        }
    }
    out
}

fn merge_unique<T: FlowItem>(dst: &mut Vec<T>, src: &[T]) -> bool {
    let mut changed = false;
    for item in src {
        if let Some(c) = dst.iter_mut().find_map(|cur| cur.try_merge_into(item)) {
            changed |= c;
        } else {
            dst.push(item.clone());
            changed = true;
        }
    }
    changed
}
