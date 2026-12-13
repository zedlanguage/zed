//! Call-site polyvariant specialization (`R6-00b/callsite-spec`) over
//! [`CompileDag`] (`design/05-02 §2.6, §2.10`).
//!
//! Provides:
//! - Strictly iterative `O(|AST| + V + E)` backward [`SpecMask`] relevance
//!   projection (`mask`).
//! - Call-site `PeSpecialize` nodes in [`CompileDag`] with Level-1 `(DefId,
//!   SpecKey)` pre-specialization memoization and transitive live-call
//!   propagation skipping statically pruned arms (`eval`, `engine`).
//! - Active-stack recursive knot-tying, loop-invariant-preserving parameter
//!   widening, explicit [`StageLimits`] `(W, M)` metering, and deterministic
//!   clone cap `K_spec` falling back soundly to [`SpecId::Base`].
//! - Zero-overhead dynamic-call invariant (`spec_nodes_spawned == 0` when
//!   `SpecMask` is empty or all relevant call arguments are `Dynamic`).

#![forbid(unsafe_code)]

mod const_eval;
mod crypto;
mod engine;
mod eval;
mod eval_call;
mod eval_ctrl;
mod eval_facts;
mod loop_guard;
mod mask;
mod mask_flow;
mod solve;

use zed_check::TypedUnit;
use zed_check::effects::{DeadBranchEntry, DeadBranchReason, ExternalEffects, FactSummary};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, DeclId, ExprId};
use zed_zir::ConstVal;

use crate::StageLimits;
use crate::ast_walk::push_expr_children;
use crate::dag::{CompileDag, CompileNodeId, CycleWitness};
use crate::eval_cache::hash_const_val;
use crate::eval_r1::PureFnTable;

/// Default deterministic per-function specialization clone cap `K_spec`.
pub const DEFAULT_K_SPEC: usize = 16;

/// Default recursive varying-argument unfolding depth `D_spec` before widening.
pub const DEFAULT_D_SPEC: usize = 0;

/// Domain tag separating `SpecKey` hashes from expression/call value hashes.
const DOM_SPEC_KEY_TAG: u8 = 0x5B;

/// Identifier for either the canonical unspecialized base function or a
/// call-site specialized clone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SpecId {
    /// Unspecialized canonical function (sound over-approximation fallback).
    Base(DefId),
    /// Specialized clone indexed into [`SpecializedUnit::specs`].
    Clone(u32),
}

/// Static argument summary attached to a single call-site argument position
/// (`design/05-02 §2.10(1)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecArg {
    /// Exact compile-time constant (literal or settled `PeEval` outcome).
    Const(ConstVal),
    /// Refined static domain, type, or facet digest strictly sharper than signature.
    Refined(Digest),
    /// Statically known callable/closure target for higher-order specialization.
    Closure(DefId),
    /// No specialization information beyond the declared parameter signature.
    Dynamic,
}

impl SpecArg {
    /// Returns `true` when this argument carries no static specialization info.
    #[must_use]
    pub const fn is_dynamic(&self) -> bool {
        matches!(self, Self::Dynamic)
    }
}

/// Level-1 pre-specialization memoization key `(DefId, H(pi_f(args)))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SpecKey {
    /// Target function definition.
    pub def: DefId,
    /// Domain-separated BLAKE3 digest of `SpecMask`-projected arguments.
    pub args_hash: Digest,
}

/// Backward-demanded specialization relevance mask `SpecMask(f)` for a single
/// function (`design/05-02 §2.10(1)`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpecMask {
    /// Sorted deduplicated relevant parameter indices (`0..arity`).
    pub params: Vec<usize>,
    /// Compact inline bitset for parameter indices `< 64` enabling `O(1)` checks.
    low_bits: u64,
    /// Total declared parameter count of the function.
    pub arity: usize,
}

impl SpecMask {
    /// Builds a canonical sorted [`SpecMask`] from raw relevant parameter indices.
    #[must_use]
    pub fn from_indices(arity: usize, mut params: Vec<usize>) -> Self {
        params.retain(|&i| i < arity);
        params.sort_unstable();
        params.dedup();
        let mut low_bits = 0u64;
        for &idx in &params {
            if idx < 64 {
                low_bits |= 1u64 << idx;
            }
        }
        Self {
            params,
            low_bits,
            arity,
        }
    }

    /// Returns `true` when no parameter of this function can influence control
    /// flow, compile-time queries, or transitive callee specialization.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.params.is_empty()
    }

    /// Returns `true` iff parameter `idx` belongs to `SpecMask(f)` in `O(1)` for `idx < 64`.
    #[must_use]
    pub fn is_relevant(&self, idx: usize) -> bool {
        if idx < 64 {
            (self.low_bits & (1u64 << idx)) != 0
        } else {
            self.params.binary_search(&idx).is_ok()
        }
    }

    /// Projects raw call-site arguments onto `SpecMask(f)`, replacing irrelevant
    /// positions with [`SpecArg::Dynamic`].
    #[must_use]
    pub fn project(&self, args: &[SpecArg]) -> Vec<SpecArg> {
        let mut out = vec![SpecArg::Dynamic; self.arity];
        for &idx in &self.params {
            if let Some(arg) = args.get(idx) {
                out[idx] = arg.clone();
            }
        }
        out
    }
}

/// Deterministic configuration governing call-site specialization budgets and caps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecConfig {
    /// Explicit partial-evaluation work and memory limits `StageLimits(W, M)`.
    pub limits: StageLimits,
    /// Per-function specialization clone cap `K_spec`.
    pub k_spec: usize,
    /// Maximum varying-argument recursive unfolding depth `D_spec` before widening.
    pub d_spec: usize,
}

impl Default for SpecConfig {
    fn default() -> Self {
        Self {
            limits: StageLimits::default(),
            k_spec: DEFAULT_K_SPEC,
            d_spec: DEFAULT_D_SPEC,
        }
    }
}

/// Reason why a specialization request fell back soundly to [`SpecId::Base`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecFallbackReason {
    /// Per-function clone cap `K_spec` was reached.
    CloneCapReached,
    /// Configured `StageLimits::work_limit` (`W`) was exceeded.
    WorkLimitExceeded,
    /// Configured `StageLimits::mem_limit_bytes` (`M`) was exceeded.
    MemoryLimitExceeded,
    /// Recursive widening widened every relevant parameter to [`SpecArg::Dynamic`].
    WidenedToBase,
}

/// Per-specialization dead-branch table storing pruned AST subtrees and their
/// [`DeadBranchReason`]s.
#[derive(Clone, Debug, Default)]
pub struct SpecDeadBranches {
    roots: FastHashMap<ExprId, DeadBranchEntry>,
    dead_exprs: FastHashMap<ExprId, DeadBranchReason>,
}

impl SpecDeadBranches {
    /// Creates an empty dead-branch table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub(crate) fn mark_dead_subtree(
        &mut self,
        ast: &AstArena,
        root: ExprId,
        reason: DeadBranchReason,
        guard_expr: Option<ExprId>,
    ) {
        self.roots.entry(root).or_insert(DeadBranchEntry {
            branch: root,
            reason,
            guard_expr,
        });
        let mut stack = vec![root];
        while let Some(eid) = stack.pop() {
            if self.dead_exprs.insert(eid, reason).is_some() {
                continue;
            }
            push_expr_children(ast, eid, &mut stack);
        }
    }

    /// Returns `true` when `expr` lies inside any statically pruned branch.
    #[must_use]
    pub fn is_branch_dead(&self, expr: ExprId) -> bool {
        self.dead_exprs.contains_key(&expr)
    }

    /// Returns the recorded [`DeadBranchReason`] for `expr`, if pruned.
    #[must_use]
    pub fn dead_reason(&self, expr: ExprId) -> Option<DeadBranchReason> {
        self.dead_exprs.get(&expr).copied()
    }

    /// Returns the number of distinct pruned branch roots.
    #[must_use]
    pub fn len(&self) -> usize {
        self.roots.len()
    }

    /// Returns `true` when zero branches were pruned.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.roots.is_empty()
    }

    /// Returns the root [`DeadBranchEntry`] map.
    #[must_use]
    pub fn entries(&self) -> &FastHashMap<ExprId, DeadBranchEntry> {
        &self.roots
    }
}

/// Settled result for one specialized clone [`SpecId::Clone`].
#[derive(Clone, Debug)]
pub struct SpecOutcome {
    /// Clone identifier (`SpecId::Clone(idx)`).
    pub id: SpecId,
    /// Target function definition.
    pub def: DefId,
    /// Level-1 memoization key.
    pub key: SpecKey,
    /// Corresponding `CompileNodeKind::PeSpecialize` node in [`CompileDag`].
    pub dag_node: CompileNodeId,
    /// `SpecMask`-projected static/dynamic parameter arguments.
    pub projected_args: Vec<SpecArg>,
    /// Branches proved unreachable inside this specialization (respecting `@cryptosafe`).
    pub dead_branches: SpecDeadBranches,
    /// Live (non-pruned) call sites inside this specialization and their target [`SpecId`]s.
    pub live_callees: Vec<(ExprId, SpecId)>,
    /// External effects (`readsExternal`/`writesExternal`) over live paths only.
    pub effects: ExternalEffects,
    /// Unified taints, capability grants, and facets over live paths only.
    pub facts: FactSummary,
    /// Parameter indices widened from varying recursive static values to `Dynamic`.
    pub widened_params: Vec<usize>,
    /// Whether a recursive self/mutual call tied its knot directly to this clone.
    pub knot_tied: bool,
}

/// Full specialization state produced for a compilation unit.
#[derive(Clone, Debug, Default)]
pub struct SpecializedUnit {
    /// Computed `SpecMask(f)` for every user-defined callable in the unit.
    pub masks: FastHashMap<DefId, SpecMask>,
    /// All spawned specialized clones indexed by `SpecId::Clone(i)`.
    pub specs: Vec<SpecOutcome>,
    /// Level-1 `(DefId, SpecKey)` -> [`SpecId`] `O(1)` lookup table.
    pub key_to_spec: FastHashMap<SpecKey, SpecId>,
    /// Resolved target [`SpecId`] per `(enclosing_spec, call_expr)`.
    pub callsite_targets: FastHashMap<(Option<SpecId>, ExprId), SpecId>,
    /// Specialized unit-level effects per top-level function (incorporating
    /// specialized callees for static call sites).
    pub def_effects: FastHashMap<DefId, ExternalEffects>,
    /// Specialized unit-level facts per top-level function.
    pub def_facts: FastHashMap<DefId, FactSummary>,
    /// Number of `PeSpecialize` nodes spawned (`0` on purely dynamic / empty-mask units).
    pub spec_nodes_spawned: usize,
    /// Sound fallbacks triggered by `K_spec`, `StageLimits(W, M)`, or total widening.
    pub fallbacks: Vec<(DefId, SpecFallbackReason)>,
    /// Refused Wait-SCC cycle witnesses observed on self-referential fact guards.
    pub self_ref_cycles: Vec<CycleWitness>,
}

impl SpecializedUnit {
    /// Zero-allocation `O(1)` Level-1 `(DefId, SpecKey)` lookup.
    #[must_use]
    pub fn lookup_spec(&self, key: SpecKey) -> Option<SpecId> {
        self.key_to_spec.get(&key).copied()
    }

    /// Returns the [`SpecOutcome`] for a [`SpecId::Clone`], or `None` for [`SpecId::Base`].
    #[must_use]
    pub fn spec_outcome(&self, id: SpecId) -> Option<&SpecOutcome> {
        match id {
            SpecId::Clone(i) => self.specs.get(i as usize),
            SpecId::Base(_) => None,
        }
    }

    /// Returns the computed [`SpecMask`] for `def`, if any.
    #[must_use]
    pub fn spec_mask(&self, def: DefId) -> Option<&SpecMask> {
        self.masks.get(&def)
    }

    /// Returns the resolved target [`SpecId`] for `(caller, call_expr)`.
    #[must_use]
    pub fn callsite_target(&self, caller: Option<SpecId>, call_expr: ExprId) -> Option<SpecId> {
        self.callsite_targets.get(&(caller, call_expr)).copied()
    }

    /// Returns specialized external effects for `id` (or base effects for [`SpecId::Base`]).
    #[must_use]
    pub fn spec_effects(&self, id: SpecId) -> ExternalEffects {
        match id {
            SpecId::Clone(i) => self
                .specs
                .get(i as usize)
                .map_or(ExternalEffects::PURE, |s| s.effects),
            SpecId::Base(d) => self
                .def_effects
                .get(&d)
                .copied()
                .unwrap_or(ExternalEffects::PURE),
        }
    }

    /// Returns specialized unified facts for `id`, if available.
    #[must_use]
    pub fn spec_facts(&self, id: SpecId) -> Option<&FactSummary> {
        match id {
            SpecId::Clone(i) => self.specs.get(i as usize).map(|s| &s.facts),
            SpecId::Base(d) => self.def_facts.get(&d),
        }
    }

    /// Returns specialized external effects for top-level function `def`.
    #[must_use]
    pub fn fn_effects(&self, def: DefId) -> ExternalEffects {
        self.def_effects
            .get(&def)
            .copied()
            .unwrap_or(ExternalEffects::PURE)
    }

    /// Returns specialized unified facts for top-level function `def`.
    #[must_use]
    pub fn fn_facts(&self, def: DefId) -> Option<&FactSummary> {
        self.def_facts.get(&def)
    }
}

/// Computes the canonical Level-1 BLAKE3 [`SpecKey`] for `(def, projected_args)`.
#[must_use]
pub fn compute_spec_key(def: DefId, projected_args: &[SpecArg], interner: &Interner) -> SpecKey {
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(DOM_SPEC_KEY_TAG);
    h.write_u32(def.0);
    h.write_u64(projected_args.len() as u64);
    for arg in projected_args {
        match arg {
            SpecArg::Dynamic => h.write_tag(0),
            SpecArg::Const(val) => {
                h.write_tag(1);
                hash_const_val(&mut h, val, Some(interner));
            }
            SpecArg::Refined(d) => {
                h.write_tag(2);
                h.write_bytes(d.as_bytes());
            }
            SpecArg::Closure(g) => {
                h.write_tag(3);
                h.write_u32(g.0);
            }
        }
    }
    SpecKey {
        def,
        args_hash: h.finish(),
    }
}

/// Computes backward `SpecMask(f)` relevance projections for every callable in
/// `top_decls` in strictly iterative `O(|AST| + V + E)` time.
#[must_use]
pub fn compute_spec_masks(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> FastHashMap<DefId, SpecMask> {
    mask::compute_spec_masks(ast, top_decls, resolved, interner)
}

/// Runs call-site polyvariant specialization over a checked compilation unit
/// using [`SpecConfig::default`], appending any spawned `PeSpecialize` nodes to
/// `dag`.
#[expect(
    clippy::too_many_arguments,
    reason = "unit specialization threads AST, decls, resolved unit, typed unit, known consts, pure table, interner, and DAG"
)]
#[must_use]
pub fn specialize_unit(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    known_consts: &FastHashMap<DefId, ConstVal>,
    pure_fns: &PureFnTable,
    interner: &Interner,
    dag: &mut CompileDag,
) -> SpecializedUnit {
    specialize_unit_with_config(
        ast,
        top_decls,
        resolved,
        typed,
        known_consts,
        pure_fns,
        interner,
        dag,
        None,
        SpecConfig::default(),
    )
}

/// Runs call-site polyvariant specialization with explicit [`SpecConfig`]
/// (`StageLimits`, `K_spec`, `D_spec`) and optional pre-built function `Sig`
/// nodes for `PePrecondition` wiring in `dag`.
#[expect(
    clippy::too_many_arguments,
    reason = "configured specialization threads unit tables, interner, DAG, optional sig nodes, and SpecConfig"
)]
#[must_use]
pub fn specialize_unit_with_config(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    known_consts: &FastHashMap<DefId, ConstVal>,
    pure_fns: &PureFnTable,
    interner: &Interner,
    dag: &mut CompileDag,
    fn_sig_nodes: Option<&FastHashMap<DefId, CompileNodeId>>,
    config: SpecConfig,
) -> SpecializedUnit {
    engine::run_specialize_unit(
        ast,
        top_decls,
        resolved,
        typed,
        known_consts,
        pure_fns,
        interner,
        dag,
        fn_sig_nodes,
        config,
    )
}
