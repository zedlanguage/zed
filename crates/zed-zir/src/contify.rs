//! Dominator-based direct-style tail-lambda contification for RVSDG [`ZirModule`].
//!
//! Identifies non-escaping local [`crate::NodeKind::Lambda`] values whose call sites are
//! all saturated tail calls returning to a single continuation, then lowers them
//! into structured direct-style [`crate::NodeKind::Gamma`] / [`crate::NodeKind::Theta`] regions
//! while eliminating closure allocations and indirect call frames.
//!
//! References:
//! - M. Fluet and S. Weeks, "Contification Using Dominators", ICFP 2001,
//!   doi:10.1145/507635.507639.
//! - A. Kennedy, "Compiling with Continuations, Continued", ICFP 2007,
//!   doi:10.1145/1291151.1291179.
//!
//! Uses Layer-0 [`zed_ds::Dominators`] (Cooper-Harvey-Kennedy) for both lexical
//! region dominance and the Fluet-Weeks continuation graph, and
//! [`zed_ds::tarjan_scc`] for self- and mutually-tail-recursive lambda cycles.

use std::hash::{Hash, Hasher};

use zed_ds::{DenseMap, Id};
use zed_hash::FastHashSet;

use crate::contify_dom::plan_contification;
use crate::contify_flow::{FlowAnalysis, analyze_flow};
use crate::contify_rewrite::rewrite_module;
use crate::error::ZirError;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{FuncId, NodeId, RegionId, ValueId, ZirModule};
use crate::validate::validate_module;

/// Reason a local [`crate::NodeKind::Lambda`] was kept as a heap closure rather than contified.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContifySkipReason {
    /// Lambda has zero observed call sites in the module.
    Uncalled,
    /// Lambda value escapes (returned, stored, passed to unknown/direct callee,
    /// merged across distinct lambdas, or captured by a non-contified lambda).
    Escapes,
    /// At least one call site is in a non-tail position (or inside an `ElseBody`/`ThetaBody`).
    NonTailCall,
    /// At least one call site has an argument or result arity mismatch.
    UnsaturatedCall,
    /// Calls return to multiple distinct continuations (dominator anchor is `Root`).
    MultipleContinuations,
    /// Captured values or enclosing host region fail lexical dominance at placement.
    ScopeConflict,
    /// Lambdas in the same recursive/dispatch group have incompatible result arities.
    ResultArityMismatch,
}

/// Contification decision for one local [`crate::NodeKind::Lambda`] node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContifyDecision {
    /// Non-recursive lambda with one saturated tail call, inlined directly at its call site.
    SingleCall {
        /// Unique saturated tail `Apply` call site.
        call_site: NodeId,
    },
    /// Non-recursive lambda lowered as a shared direct-style `Gamma` join block.
    JoinPoint {
        /// Region hosting the lowered join dispatch.
        host_region: RegionId,
    },
    /// Self- or mutually-tail-recursive lambda lowered into a structured `Theta` loop.
    LoopScc {
        /// Region hosting the synthesized `Theta` loop.
        host_region: RegionId,
        /// Dense SCC identifier within the plan.
        scc_id: u32,
        /// Zero-based dispatch state index within the loop group.
        state_index: u32,
    },
    /// Lambda retained as a closure allocation.
    Kept(ContifySkipReason),
}

impl ContifyDecision {
    /// Returns `true` when this lambda will be eliminated by contification.
    #[must_use]
    pub const fn is_contified(self) -> bool {
        !matches!(self, Self::Kept(_))
    }
}

/// Structured metrics emitted by [`contify_module`] and [`contify_module_in_place`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ContifyStats {
    /// Total local `NodeKind::Lambda` nodes inspected across the module.
    pub lambdas_inspected: usize,
    /// Total local `Lambda` nodes eliminated via contification.
    pub lambdas_contified: usize,
    /// Non-recursive contified lambdas inlined at a single tail call site.
    pub single_call_inlined: usize,
    /// Non-recursive contified lambdas lowered as shared `Gamma` join blocks.
    pub join_points_lowered: usize,
    /// Recursive contified lambdas lowered into structured `Theta` loop headers.
    pub recursive_lambdas_lowered: usize,
    /// Number of `NodeKind::Theta` loops synthesized for recursive or cross-calling groups.
    pub theta_loops_created: usize,
    /// Number of indirect tail `Apply` call sites eliminated.
    pub tail_calls_eliminated: usize,
    /// Number of local `Lambda` nodes retained as heap closures.
    pub lambdas_kept: usize,
}

/// Inspection plan returned by [`analyze_contification`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContifyPlan {
    /// Per-lambda decision list in deterministic [`NodeId`] discovery order.
    pub(crate) entries: Vec<(NodeId, ContifyDecision)>,
    /// Dense lookup from [`NodeId`] to index in `entries` (`u32::MAX` for non-lambdas).
    pub(crate) by_node: DenseMap<NodeId, u32>,
    /// Number of Tarjan SCCs formed over the contified lambda tail-call graph.
    pub(crate) scc_count: usize,
    /// Pre-computed summary counts matching what [`contify_module`] will apply.
    pub(crate) stats: ContifyStats,
}

impl ContifyPlan {
    /// Returns all `(lambda_node, decision)` pairs in deterministic [`NodeId`] order.
    #[must_use]
    pub fn decisions(&self) -> &[(NodeId, ContifyDecision)] {
        &self.entries
    }

    /// Returns the [`ContifyDecision`] for `node`, or `None` if `node` is not a `Lambda`.
    #[must_use]
    pub fn decision(&self, node: NodeId) -> Option<ContifyDecision> {
        let idx = self.by_node.get(node).copied()?;
        self.entries.get(idx as usize).map(|&(_, d)| d)
    }

    /// Returns the total number of local `Lambda` nodes inspected.
    #[must_use]
    pub const fn lambda_count(&self) -> usize {
        self.stats.lambdas_inspected
    }

    /// Returns the number of local `Lambda` nodes scheduled for contification.
    #[must_use]
    pub const fn contifiable_count(&self) -> usize {
        self.stats.lambdas_contified
    }

    /// Returns the number of Tarjan SCCs over the contified tail-call graph.
    #[must_use]
    pub const fn scc_count(&self) -> usize {
        self.scc_count
    }

    /// Returns the projected [`ContifyStats`] for this plan.
    #[must_use]
    pub const fn stats(&self) -> ContifyStats {
        self.stats
    }
}

/// Enclosing callable scope for a region in the module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CallableId {
    /// Top-level function (`FuncId`).
    Func(FuncId),
    /// Local lambda index in `FlowAnalysis::lambdas`.
    Lambda(u32),
}

/// Discovery metadata for one local `NodeKind::Lambda`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LambdaInfo {
    pub(crate) idx: u32,
    pub(crate) node: NodeId,
    pub(crate) owner_region: RegionId,
    pub(crate) body: RegionId,
    pub(crate) output_val: ValueId,
    pub(crate) param_count: u32,
    pub(crate) result_count: u32,
}

/// Saturated tail `Apply(Indirect)` call site targeting a resolved local `Lambda`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TailCallSite {
    pub(crate) apply_node: NodeId,
    pub(crate) region: RegionId,
    pub(crate) caller: CallableId,
    pub(crate) target: u32,
}

/// Lowering strategy for a group of contified lambdas hosted at the same region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HostGroupKind {
    /// Acyclic join-point dispatch lowered as a single `Gamma` (or direct fall-through).
    GammaJoin,
    /// Cyclic or cross-calling state machine lowered as a single `Theta` loop.
    ThetaLoop,
}

/// Lowering descriptor for one group of multi-call or recursive lambdas hosted at `host_region`.
#[derive(Clone, Debug)]
pub(crate) struct HostGroup {
    pub(crate) host_region: RegionId,
    pub(crate) kind: HostGroupKind,
    /// Member lambda indices in deterministic order (`state_index == position`).
    pub(crate) members: Vec<u32>,
    /// Shared real-argument slot facts (excluding eliminated const-lambda params).
    pub(crate) slot_facts: Vec<EdgeFact>,
    /// When `kind == ThetaLoop` and all external calls enter at one single `Apply`,
    /// records `(apply_node, entry_member_state)`.
    pub(crate) single_entry: Option<(NodeId, u32)>,
    /// Whether any tail path in `host_region` returns directly without calling this group.
    pub(crate) has_direct_exit: bool,
}

/// Internal planned contification output shared between analysis and rewriter.
pub(crate) struct PlannedContify {
    pub(crate) plan: ContifyPlan,
    pub(crate) flow: FlowAnalysis,
    /// For each lambda `idx`, indices of non-eliminated formal parameters (`0..param_count`).
    pub(crate) real_param_slots: Vec<Vec<usize>>,
    /// For each lambda `idx`, `Some((group_id, state_index))` if lowered in a `HostGroup`.
    pub(crate) member_group: Vec<Option<(u32, u32)>>,
    /// For each `RegionId`, group id if that region hosts a multi-call/loop group.
    pub(crate) region_host_group: DenseMap<RegionId, u32>,
    /// Lowering groups indexed by `group_id`.
    pub(crate) groups: Vec<HostGroup>,
}

/// Analyzes `module` with Fluet-Weeks dominator contification and returns a [`ContifyPlan`]
/// without mutating `module`.
pub fn analyze_contification(module: &ZirModule) -> Result<ContifyPlan, ZirError> {
    Ok(run_analysis(module)?.plan)
}

/// Contifies eligible tail-called local lambdas in `module`, returning a freshly
/// compacted, validated [`ZirModule`] alongside [`ContifyStats`].
///
/// When zero lambdas are contifiable, returns an unmodified copy of `module` so
/// α-invariant hashes and snapshots remain byte-for-byte identical.
pub fn contify_module(module: &ZirModule) -> Result<(ZirModule, ContifyStats), ZirError> {
    let planned = run_analysis(module)?;
    if planned.plan.stats.lambdas_contified == 0 {
        return Ok((module.clone(), planned.plan.stats));
    }
    let rewritten = rewrite_and_validate(module, &planned)?;
    Ok((rewritten, planned.plan.stats))
}

/// Contifies eligible tail-called local lambdas inside `module` in place.
///
/// Avoids copying `module` when zero lambdas are contifiable.
pub fn contify_module_in_place(module: &mut ZirModule) -> Result<ContifyStats, ZirError> {
    let planned = run_analysis(module)?;
    if planned.plan.stats.lambdas_contified == 0 {
        return Ok(planned.plan.stats);
    }
    *module = rewrite_and_validate(module, &planned)?;
    Ok(planned.plan.stats)
}

fn run_analysis(module: &ZirModule) -> Result<PlannedContify, ZirError> {
    validate_module(module)?;
    let flow = analyze_flow(module)?;
    plan_contification(module, flow)
}

fn rewrite_and_validate(
    module: &ZirModule,
    planned: &PlannedContify,
) -> Result<ZirModule, ZirError> {
    let rewritten = rewrite_module(module, planned)?;
    validate_module(&rewritten)?;
    Ok(rewritten)
}

/// Joins two [`ZirType`] values into a single unified carrier type in `O(|a| + |b|)`.
///
/// Identical scalar types remain unboxed; heterogeneous or heap-with-unit types
/// flatten cleanly into a deterministic deduplicated [`ZirType::Union`] (or
/// [`ZirType::Unknown`]).
#[must_use]
pub fn join_zir_types(a: &ZirType, b: &ZirType) -> ZirType {
    if matches!(a, ZirType::Unknown) || matches!(b, ZirType::Unknown) {
        return ZirType::Unknown;
    }
    let cap = union_hint_len(a).saturating_add(union_hint_len(b));
    let mut members = Vec::with_capacity(cap);
    let mut seen: FastHashSet<ZirTypeRef<'_>> =
        FastHashSet::with_capacity_and_hasher(cap, Default::default());
    push_union_members(a, &mut seen, &mut members);
    push_union_members(b, &mut seen, &mut members);
    if members.len() == 1 {
        members.swap_remove(0)
    } else {
        ZirType::Union(members)
    }
}

/// Widens `ty` to carry a `Unit` sentinel alongside heap/mixed values while keeping
/// unboxed scalar types (`Unit`, `Bool`, `Int`, `F64`, `F32`) unboxed.
pub(crate) fn widen_with_sentinel(ty: &ZirType) -> ZirType {
    match ty {
        ZirType::Unit | ZirType::Bool | ZirType::Int | ZirType::F64 | ZirType::F32 => ty.clone(),
        _ => join_zir_types(&ZirType::Unit, ty),
    }
}

fn union_hint_len(ty: &ZirType) -> usize {
    match ty {
        ZirType::Union(items) => items.len(),
        _ => 1,
    }
}

fn push_union_members<'a>(
    ty: &'a ZirType,
    seen: &mut FastHashSet<ZirTypeRef<'a>>,
    out: &mut Vec<ZirType>,
) {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        if let ZirType::Union(items) = cur {
            for item in items.iter().rev() {
                stack.push(item);
            }
        } else if seen.insert(ZirTypeRef(cur)) {
            out.push(cur.clone());
        }
    }
}

/// Borrowed structural hash wrapper over [`ZirType`] using an explicit iterative
/// stack for `O(1)` amortized union-member deduplication without native recursion.
#[derive(Clone, Copy)]
struct ZirTypeRef<'a>(&'a ZirType);

impl PartialEq for ZirTypeRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for ZirTypeRef<'_> {}

impl Hash for ZirTypeRef<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut stack = vec![self.0];
        while let Some(cur) = stack.pop() {
            match cur {
                ZirType::Unknown => 0u8.hash(state),
                ZirType::Unit => 1u8.hash(state),
                ZirType::Bool => 2u8.hash(state),
                ZirType::Int => 3u8.hash(state),
                ZirType::Rat => 4u8.hash(state),
                ZirType::F64 => 5u8.hash(state),
                ZirType::F32 => 6u8.hash(state),
                ZirType::Str => 7u8.hash(state),
                ZirType::Bytes => 8u8.hash(state),
                ZirType::Atom(sym) => {
                    9u8.hash(state);
                    sym.hash(state);
                }
                ZirType::State(sym) => {
                    10u8.hash(state);
                    sym.hash(state);
                }
                ZirType::Tuple(items) => {
                    11u8.hash(state);
                    items.len().hash(state);
                    stack.extend(items.iter().rev());
                }
                ZirType::Record(fields) => {
                    12u8.hash(state);
                    fields.len().hash(state);
                    for (name, fty) in fields.iter().rev() {
                        name.hash(state);
                        stack.push(fty);
                    }
                }
                ZirType::Array(elem) => {
                    13u8.hash(state);
                    stack.push(elem);
                }
                ZirType::Map(k, v) => {
                    14u8.hash(state);
                    stack.push(v);
                    stack.push(k);
                }
                ZirType::Set(elem) => {
                    15u8.hash(state);
                    stack.push(elem);
                }
                ZirType::Range(elem) => {
                    16u8.hash(state);
                    stack.push(elem);
                }
                ZirType::Function { params, results } => {
                    17u8.hash(state);
                    params.len().hash(state);
                    results.len().hash(state);
                    stack.extend(results.iter().rev());
                    stack.extend(params.iter().rev());
                }
                ZirType::Union(items) => {
                    18u8.hash(state);
                    items.len().hash(state);
                    stack.extend(items.iter().rev());
                }
            }
        }
    }
}

/// Helper converting an arena index to `u32`, reusing [`crate::ir::checked_u32`].
pub(crate) fn idx_u32(idx: usize, what: &'static str) -> Result<u32, ZirError> {
    crate::ir::checked_u32(idx, what)
}

/// Returns `Some(lambda_idx)` when `node` is a `NodeKind::Lambda` tracked in `by_node`.
pub(crate) fn lookup_lambda(by_node: &DenseMap<NodeId, u32>, node: NodeId) -> Option<u32> {
    by_node.get(node).copied()
}

/// Returns the `RegionId` index helper cleanly.
#[inline]
pub(crate) fn rid_idx(r: RegionId) -> usize {
    r.index()
}

/// Checks whether a candidate multi-call/loop host group can safely lower
/// `State`-bearing slots/results without synthesizing sentinels or widening.
/// Returns `(has_conflict, carries_pure_state_slot)`.
pub(crate) fn check_group_state_slots(
    module: &ZirModule,
    lambdas: &[LambdaInfo],
    real_slots: &[Vec<usize>],
    host_region: RegionId,
    members: &[u32],
    calls: &[TailCallSite],
    needs_sentinels: bool,
) -> (bool, bool) {
    use crate::contify_lower::{group_results_risky, record_slot_ty};

    if needs_sentinels && group_results_risky(module, lambdas, host_region, members, calls) {
        return (true, false);
    }
    let max_slots = members
        .iter()
        .map(|&m| real_slots[m as usize].len())
        .max()
        .unwrap_or(0);
    let mut carries_state = false;
    for slot in 0..max_slots {
        let (mut first_ty, mut all_present, mut flags) = (None, true, (false, false, true));
        for &m in members {
            let Some(&orig_p) = real_slots[m as usize].get(slot) else {
                all_present = false;
                continue;
            };
            let ty = module
                .regions
                .get(lambdas[m as usize].body)
                .and_then(|r| r.params.get(orig_p))
                .and_then(|&v| module.edge_fact(v))
                .map_or(&ZirType::Unknown, |f| &f.ty);
            record_slot_ty(ty, &mut first_ty, &mut flags);
        }
        for call in calls {
            let Some(&orig_p) = real_slots[call.target as usize].get(slot) else {
                continue;
            };
            let ty = module
                .node_inputs(call.apply_node)
                .and_then(|ins| ins.get(1 + orig_p))
                .and_then(|&v| module.edge_fact(v))
                .map_or(&ZirType::Unknown, |f| &f.ty);
            record_slot_ty(ty, &mut first_ty, &mut flags);
        }
        let (any_state, any_unk, all_eq) = flags;
        if any_unk || (any_state && (needs_sentinels || !all_present || !all_eq)) {
            return (true, false);
        }
        carries_state |= any_state;
    }
    (false, carries_state)
}
