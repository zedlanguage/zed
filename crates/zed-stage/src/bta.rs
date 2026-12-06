//! Multi-stage RVSDG binding-time reachability, `T::shape` introspective
//! generic triggers & finite-subterm guard, and finite-domain specialization
//! admission ("Jones's Trick") (`R7-01/bta-graph`, `design/05-02 §3.1–§3.7`,
//! `design/04-06 §8.1–§8.3`).
//!
//! All traversals are strictly iterative (explicit work-stacks, zero native
//! recursion) and run in `O(V + E)` time and memory under explicit
//! [`StageLimits`].

#![forbid(unsafe_code)]

mod digest;
mod hints;
mod reach;
mod reach_par;
mod reach_wire;
mod shape;
mod staged;
mod subterm;
mod trick;
pub(crate) mod trick_domain;

use thiserror::Error;
use zed_ds::Id;
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_types::TypeId;
use zed_zir::{FuncId, NodeId, ValueId, ZirModule, validate_module};

use crate::{BindingTime, SpecMask, StageError, StageLimits};

pub use self::shape::{
    HintFacetKind, HintFacetRead, ShapeReadKind, ShapeTrigger, ShapeTriggerTable,
    augment_spec_mask_with_shape_triggers, compute_shape_spec_key, scan_shape_triggers,
};
pub use self::staged::{analyze_staged_bta, extract_staged_bta_seeds};
pub use self::subterm::{
    SubtermCheckReport, SubtermCheckRequest, SubtermViolation, check_finite_subterm_instantiations,
    check_introspective_scc_subterms, collect_regular_subterms_iterative,
    collect_regular_subterms_readonly,
};
pub use self::trick::{
    FiniteDomainTrick, TrickConsumerKind, TrickOutput, TrickRefusal, TrickRefusalReason,
    admit_finite_domain_tricks,
};

/// Default explicit deterministic cardinality cap for Jones's Trick finite-domain
/// specialization admission (`design/05-02 §3.5`).
pub const DEFAULT_MAX_FINITE_DOMAIN_CARD: usize = 16;

/// Domain-separation tag for canonical [`BtaSummary`] BLAKE3 digests.
pub const DOM_BTA_SUMMARY: u8 = 0x79;

/// Discrete multi-stage binding-time depth (`0` = compile-time `Static`,
/// `1` = runtime `Dynamic`, `k > 1` = nested runtime `compile` / Futamura stages).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StageLevel(pub u16);

impl StageLevel {
    /// Stage 0: compile-time static evaluation (`mix` at build time).
    pub const COMPILE_TIME: Self = Self(0);
    /// Stage 1: standard runtime execution.
    pub const RUNTIME: Self = Self(1);

    /// Monotone join of two stage levels (`max`).
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        if self.0 >= other.0 { self } else { other }
    }
}

/// Settled per-value binding-time, stage-level, and security/hint isolation state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ValueBta {
    /// Coarse stage-0 classification (`Static` iff `!is_untrusted && !is_secret && stage == 0`).
    pub bt: BindingTime,
    /// Multi-stage level at which this value becomes known.
    pub stage: StageLevel,
    /// `true` iff this value carries or depends on `#untrusted` taint (forced `Dynamic`).
    pub is_untrusted: bool,
    /// `true` iff this value carries or depends on `@cryptosafe` secret taint (forced `Dynamic`).
    pub is_secret: bool,
    /// `true` iff this value derives from a compile-time-only hint facet (`::cost`, `::plan`, ...).
    pub is_hint: bool,
    /// `true` iff this value derives from an erased compile-time `Proof` witness.
    pub is_proof: bool,
}

impl ValueBta {
    /// Bottom element of the BTA lattice (`Static` at stage 0, clean of taints/hints/proofs).
    pub const STATIC: Self = Self {
        bt: BindingTime::Static,
        stage: StageLevel::COMPILE_TIME,
        is_untrusted: false,
        is_secret: false,
        is_hint: false,
        is_proof: false,
    };

    /// Standard runtime `Dynamic` state (stage 1, untainted, non-secret).
    pub const DYNAMIC: Self = Self {
        bt: BindingTime::Dynamic,
        stage: StageLevel::RUNTIME,
        is_untrusted: false,
        is_secret: false,
        is_hint: false,
        is_proof: false,
    };

    /// Creates a clean `ValueBta` at multi-stage level `stage`.
    #[must_use]
    pub const fn at_stage(stage: StageLevel) -> Self {
        let bt = if stage.0 == 0 {
            BindingTime::Static
        } else {
            BindingTime::Dynamic
        };
        Self {
            bt,
            stage,
            is_untrusted: false,
            is_secret: false,
            is_hint: false,
            is_proof: false,
        }
    }

    /// Enforces fail-closed invariants: `#untrusted` and `@cryptosafe` secrets
    /// are ALWAYS `Dynamic` (`stage >= 1`), and `stage > 0` implies `Dynamic`.
    #[must_use]
    pub const fn normalized(mut self) -> Self {
        if self.is_untrusted || self.is_secret {
            self.bt = BindingTime::Dynamic;
            if self.stage.0 == 0 {
                self.stage = StageLevel::RUNTIME;
            }
        } else if self.stage.0 > 0 {
            self.bt = BindingTime::Dynamic;
        } else if matches!(self.bt, BindingTime::Dynamic) && self.stage.0 == 0 {
            self.stage = StageLevel::RUNTIME;
        }
        self
    }

    /// Monotone join in the finite-height BTA lattice.
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        let bt = match (self.bt, other.bt) {
            (BindingTime::Static, BindingTime::Static) => BindingTime::Static,
            _ => BindingTime::Dynamic,
        };
        Self {
            bt,
            stage: self.stage.join(other.stage),
            is_untrusted: self.is_untrusted || other.is_untrusted,
            is_secret: self.is_secret || other.is_secret,
            is_hint: self.is_hint || other.is_hint,
            is_proof: self.is_proof || other.is_proof,
        }
        .normalized()
    }

    /// Returns `true` iff this value is statically known at multi-stage level `target`
    /// and is neither `#untrusted` nor `@cryptosafe` secret.
    #[must_use]
    pub const fn is_static_at(self, target: StageLevel) -> bool {
        !self.is_untrusted && !self.is_secret && self.stage.0 <= target.0
    }
}

impl Default for ValueBta {
    fn default() -> Self {
        Self::STATIC
    }
}

/// Settled per-node binding-time and purity classification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NodeBta {
    /// Coarse stage-0 binding time of the node.
    pub bt: BindingTime,
    /// Multi-stage level of the node.
    pub stage: StageLevel,
    /// `true` iff the node performs no unpinned port I/O or impure call.
    pub is_pure: bool,
    /// `true` iff any operand or output carries `#untrusted` taint.
    pub is_untrusted: bool,
    /// `true` iff any operand or output carries `@cryptosafe` secret taint.
    pub is_secret: bool,
    /// `true` iff this node reads or propagates a compile-time-only hint facet.
    pub is_hint: bool,
    /// `true` iff this node constructs or propagates an erased `Proof` witness.
    pub is_proof: bool,
}

impl Default for NodeBta {
    fn default() -> Self {
        Self {
            bt: BindingTime::Static,
            stage: StageLevel::COMPILE_TIME,
            is_pure: true,
            is_untrusted: false,
            is_secret: false,
            is_hint: false,
            is_proof: false,
        }
    }
}

/// Per-function BTA purity and taint summary computed in reverse call-graph SCC order.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FuncBtaSummary {
    /// `true` iff this function (and its transitive call cone) has no unpinned
    /// port I/O, impure call, or TRMC heap mutation.
    pub is_pure_static_callable: bool,
    /// `true` iff this function belongs to a recursive call-graph SCC.
    pub is_recursive: bool,
    /// `true` iff this function's body unconditionally introduces `#untrusted` taint.
    pub introduces_untrusted: bool,
    /// `true` iff this function is `@cryptosafe` or unconditionally introduces secret taint.
    pub introduces_secret: bool,
    /// `true` iff this function unconditionally produces a compile-time hint/proof value.
    pub introduces_hint: bool,
    /// Minimum stage level of internal seeded/constant operations in this function.
    pub min_stage: StageLevel,
}

/// Classification of a compile-time Hint Ceiling or Proof Erasure violation
/// (`design/05-02 §3.7`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HintEscapeKind {
    /// A compile-time hint/proof value flowed into a `Dynamic` computation or join.
    DynamicFlow,
    /// A compile-time hint/proof value was consumed by an unpinned runtime `PortCall`.
    RuntimePortEscape,
    /// An un-erased `Proof` witness escaped into an exported runtime function return.
    ExportedProofReturn,
}

/// Concrete witness for a Hint Ceiling / Proof Erasure rejection (`design/05-02 §3.7`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HintEscape {
    /// Violating value edge (when applicable).
    pub value: Option<ValueId>,
    /// Violating node (when applicable).
    pub node: Option<NodeId>,
    /// Enclosing function containing the escape.
    pub func: FuncId,
    /// Exact violation category.
    pub kind: HintEscapeKind,
    /// Source span of the escape site.
    pub span: Span,
}

/// Explicit, deterministic configuration for binding-time analysis and finite-domain
/// specialization admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BtaConfig {
    /// Explicit partial-evaluation work (`W`) and memory (`M`) resource bounds.
    pub limits: StageLimits,
    /// Explicit maximum finite-domain cardinality `|D|` admitted for Jones's Trick.
    pub max_finite_domain_cardinality: usize,
    /// Active staging boundary level (default `StageLevel::COMPILE_TIME = 0`).
    pub target_stage: StageLevel,
    /// Reject un-erased `Proof` witnesses returned from exported runtime functions.
    pub reject_exported_proof_return: bool,
}

impl Default for BtaConfig {
    fn default() -> Self {
        Self {
            limits: StageLimits::default(),
            max_finite_domain_cardinality: DEFAULT_MAX_FINITE_DOMAIN_CARD,
            target_stage: StageLevel::COMPILE_TIME,
            reject_exported_proof_return: true,
        }
    }
}

/// External semantic seeds supplied to [`analyze_bta`].
#[derive(Clone, Debug, Default)]
pub struct BtaSeeds {
    /// Content-pinned (`@hash`) read-only build-file ports admitted at compile time.
    pub pinned_ports: FastHashSet<SymId>,
    /// Function parameters seeded as `Static` (e.g. shape/type params or specialized args).
    pub static_params: FastHashMap<(FuncId, u32), StageLevel>,
    /// Already-settled `PeOutcome` value edges seeded at a static stage level.
    pub settled_values: FastHashMap<ValueId, StageLevel>,
    /// Value edges explicitly tainted `#untrusted` (fail-closed `Dynamic`).
    pub untrusted_values: FastHashSet<ValueId>,
    /// Function parameters tainted `#untrusted` (fail-closed `Dynamic`).
    pub untrusted_params: FastHashSet<(FuncId, u32)>,
    /// Value edges carrying `@cryptosafe` secret taint (fail-closed `Dynamic`).
    pub secret_values: FastHashSet<ValueId>,
    /// Function parameters carrying `@cryptosafe` secret taint (fail-closed `Dynamic`).
    pub secret_params: FastHashSet<(FuncId, u32)>,
    /// Functions marked `@cryptosafe` (secret-branching isolation enforced).
    pub cryptosafe_funcs: FastHashSet<FuncId>,
    /// Functions known to have external/impure effects outside ZIR `PortCall`s.
    pub impure_funcs: FastHashSet<FuncId>,
    /// Values produced by compile-time-only hint reads (`::cost`, `::depth`, `::plan`, `::zir`, `::residual`).
    pub hint_values: FastHashSet<ValueId>,
    /// Nodes representing compile-time-only hint reads.
    pub hint_nodes: FastHashSet<NodeId>,
    /// Values carrying erased `Proof` witnesses.
    pub proof_values: FastHashSet<ValueId>,
    /// Nodes producing erased `Proof` witnesses.
    pub proof_nodes: FastHashSet<NodeId>,
    /// Explicit multi-stage boundary lifts (e.g. runtime `compile` stage transition).
    pub stage_lifts: FastHashMap<NodeId, StageLevel>,
    /// Optional per-function `SpecMask` mapping for static-benefiting `Apply` parameter detection.
    pub spec_masks: FastHashMap<FuncId, SpecMask>,
    /// Optional `FuncId -> DefId` map binding `shape_triggers` to owning ZIR functions in canonical digests.
    pub func_defs: FastHashMap<FuncId, DefId>,
    /// Optional pre-scanned `T::shape` / `T::fields` / `T::members` / `T::values` trigger table.
    pub shape_triggers: ShapeTriggerTable,
}

/// Errors produced by binding-time analysis, Hint Ceiling enforcement, or
/// finite-subterm introspective generic verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BtaError {
    /// Underlying ZIR validation or `StageLimits(W, M)` error.
    #[error(transparent)]
    Stage(#[from] StageError),
    /// One or more compile-time-only hint facets or `Proof` witnesses escaped to `Dynamic`/runtime (`design/05-02 §3.7`).
    #[error("compile-time hint/proof ceiling violated at {} site(s)", escapes.len())]
    HintEscapesToDynamic {
        /// Deterministically ordered escape witnesses.
        escapes: Vec<HintEscape>,
    },
    /// Recursive introspective generic call instantiated at a non-subterm growing type (`design/04-06 §8.3.3`).
    #[error(
        "introspective generic `{func_name}` recursively instantiated at non-subterm `{offending_display}` while checking `{root_display}`"
    )]
    NonSubtermRecursiveInstantiation {
        /// Introspective generic function name.
        func_name: String,
        /// Root instantiated type `T`.
        root_ty: TypeId,
        /// Offending recursive type argument (e.g. `(T, T)`).
        offending_ty: TypeId,
        /// Canonical display string of `root_ty`.
        root_display: String,
        /// Canonical display string of `offending_ty`.
        offending_display: String,
        /// Source span of the offending recursive call site.
        call_span: Span,
    },
}

/// Complete, content-addressed output of RVSDG binding-time reachability,
/// `T::shape` trigger discovery, and Jones's Trick finite-domain admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BtaSummary {
    /// Per-value binding-time and taint/hint classification indexed by `ValueId::index()`.
    pub values: Vec<ValueBta>,
    /// Per-node binding-time and purity classification indexed by `NodeId::index()`.
    pub nodes: Vec<NodeBta>,
    /// Per-function purity and taint summary indexed by `FuncId::index()`.
    pub funcs: Vec<FuncBtaSummary>,
    /// `Gamma` nodes whose scrutinee is a `Static` compile-time hint requiring
    /// static `GuardSelect` resolution during staging (`design/05-02 §3.7(1)`).
    pub static_hint_guards: Vec<NodeId>,
    /// `T::shape` / `T::fields` / `T::members` / `T::values` triggers and AST hint reads.
    pub shape_triggers: ShapeTriggerTable,
    /// Admitted Jones's Trick finite-domain specializations within `StageLimits(W, M)`.
    pub admitted_tricks: Vec<FiniteDomainTrick>,
    /// Refused finite-domain candidates with deterministic refusal reasons.
    pub refused_tricks: Vec<TrickRefusal>,
    /// Dense `O(1)` lookup table from `NodeId::index()` to index into `admitted_tricks`.
    node_to_trick: Vec<Option<u32>>,
    /// Total abstract work units charged to admitted finite-domain specializations.
    pub trick_work_used: u64,
    /// Total abstract memory bytes charged to admitted finite-domain specializations.
    pub trick_bytes_used: usize,
    /// Canonical α- and interning-order-invariant BLAKE3 digest for `mix-eval` caching.
    pub digest: Digest,
}

impl BtaSummary {
    /// Returns the settled [`ValueBta`] for `value` in `O(1)` with zero allocations.
    #[inline]
    #[must_use]
    pub fn value_bta(&self, value: ValueId) -> Option<ValueBta> {
        self.values.get(value.index()).copied()
    }

    /// Returns the settled [`NodeBta`] for `node` in `O(1)` with zero allocations.
    #[inline]
    #[must_use]
    pub fn node_bta(&self, node: NodeId) -> Option<NodeBta> {
        self.nodes.get(node.index()).copied()
    }

    /// Returns the settled [`FuncBtaSummary`] for `func` in `O(1)` with zero allocations.
    #[inline]
    #[must_use]
    pub fn func_summary(&self, func: FuncId) -> Option<FuncBtaSummary> {
        self.funcs.get(func.index()).copied()
    }

    /// Returns `true` iff `value` is classified [`BindingTime::Static`] at stage 0 (`O(1)`).
    #[inline]
    #[must_use]
    pub fn is_static(&self, value: ValueId) -> bool {
        self.value_bta(value)
            .is_some_and(|v| v.is_static_at(StageLevel::COMPILE_TIME))
    }

    /// Returns `true` iff `value` is statically known at multi-stage level `stage` (`O(1)`).
    #[inline]
    #[must_use]
    pub fn is_static_at(&self, value: ValueId, stage: StageLevel) -> bool {
        self.value_bta(value).is_some_and(|v| v.is_static_at(stage))
    }

    /// Looks up an admitted Jones's Trick entry for consumer `node` in `O(1)` with zero allocations.
    #[inline]
    #[must_use]
    pub fn trick_for_consumer(&self, node: NodeId) -> Option<&FiniteDomainTrick> {
        let idx = self.node_to_trick.get(node.index()).copied().flatten()?;
        self.admitted_tricks.get(idx as usize)
    }

    /// Returns `true` iff definition `def` carries any `T::shape` / `T::fields` /
    /// `T::members` / `T::values` trigger (`O(1)`).
    #[inline]
    #[must_use]
    pub fn has_shape_triggers(&self, def: DefId) -> bool {
        self.shape_triggers.has_triggers(def)
    }

    /// Returns the canonical α-invariant BLAKE3 digest of this summary (`O(1)`).
    #[inline]
    #[must_use]
    pub const fn digest(&self) -> Digest {
        self.digest
    }
}

/// Runs strictly iterative `O(V + E)` RVSDG binding-time reachability, Hint Ceiling /
/// Proof Erasure validation, and Jones's Trick admission over `module`.
pub fn analyze_bta(
    module: &ZirModule,
    seeds: &BtaSeeds,
    interner: &Interner,
    config: BtaConfig,
) -> Result<BtaSummary, BtaError> {
    validate_module(module).map_err(StageError::InvalidZir)?;
    let reach_out = reach::solve_binding_times(module, seeds, config)?;
    let trick_out = trick::admit_finite_domain_tricks(
        module,
        &reach_out.values,
        seeds,
        interner,
        config,
        reach_out.work_used,
        reach_out.mem_used,
    );

    let mut node_to_trick = vec![None; module.nodes.len()];
    for (idx, tr) in trick_out.admitted.iter().enumerate() {
        let nid = tr.consumer.node();
        if let Some(slot) = node_to_trick.get_mut(nid.index())
            && slot.is_none()
            && let Ok(i32_idx) = u32::try_from(idx)
        {
            *slot = Some(i32_idx);
        }
    }
    let digest = digest::compute_bta_summary_digest(
        module,
        &reach_out.values,
        &reach_out.nodes,
        &reach_out.funcs,
        &reach_out.static_hint_guards,
        &seeds.shape_triggers,
        &seeds.func_defs,
        &trick_out.admitted,
        interner,
        config,
    );
    Ok(BtaSummary {
        values: reach_out.values,
        nodes: reach_out.nodes,
        funcs: reach_out.funcs,
        static_hint_guards: reach_out.static_hint_guards,
        shape_triggers: seeds.shape_triggers.clone(),
        admitted_tricks: trick_out.admitted,
        refused_tricks: trick_out.refused,
        node_to_trick,
        trick_work_used: trick_out.work_used,
        trick_bytes_used: trick_out.bytes_used,
        digest,
    })
}
