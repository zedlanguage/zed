//! Polynomial `O(P · (V + E))` outcome-conditioned argument restitution analysis
//! (`design/05-compilation-and-runtime/01-zir-and-memory.md` §2.4.1).
//!
//! Solves independent two-point per-parameter rows (`Present < Spent`) over
//! `(region, return_discriminant)` — strictly forbidding `2^P` parameter-subset
//! enumeration — to compute per-return-atom untouched-parameter summaries for
//! built-in fallible primitives (`ArraySet`, `ArrayPop`) and user functions.

use std::collections::{BTreeMap, BTreeSet};

use zed_ds::{BitSet, DenseMap, NodeId as DsNodeId};
use zed_intern::SymId;

use crate::error::ZirError;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, ValueId, ZirModule};
use crate::rc_borrow::{BorrowPlan, value_needs_rc};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_outcomes_atoms::{
    AtomSet, CallGraphSccs, SccWorklist, build_call_graph_sccs, compute_region_atom_sets,
};
pub(crate) use crate::rc_outcomes_join::{extract_prim_untouched, zir_type_is_non_atom};
pub use crate::rc_outcomes_map::{CalleeRestituteMap, compute_callee_restitute_map};
pub(crate) use crate::rc_outcomes_map::{
    GammaTagGuard, compute_callee_restitute_map_with_calls, detect_gamma_tag_guard,
};
use crate::rc_outcomes_row::{RowEvalCtx, eval_param_row_region};
use crate::rc_plan::OwnershipMode;

/// Published per-function outcome-conditioned untouched-parameter summary (§2.4.1).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuncOutcomeSummary {
    /// Explicit failure/tag atoms that this function may return.
    pub possible_atoms: BTreeSet<SymId>,
    /// `true` when this function may return an atom tag not statically enumerated.
    pub may_return_unknown_atom: bool,
    /// Per-return-atom set of untouched formal parameter indices (`p < param_count`).
    pub untouched_by_tag: BTreeMap<SymId, BitSet>,
}

impl FuncOutcomeSummary {
    /// Returns `true` when parameter `param_idx` is statically proven untouched
    /// along every path in this function that returns failure atom `tag`.
    #[must_use]
    pub fn is_param_untouched(&self, param_idx: usize, tag: SymId) -> bool {
        self.untouched_by_tag
            .get(&tag)
            .is_some_and(|bits| bits.contains(param_idx))
    }

    /// Returns all failure atom tags for which `param_idx` is proven untouched.
    #[must_use]
    pub fn untouched_tags_for_param(&self, param_idx: usize) -> Vec<SymId> {
        self.untouched_by_tag
            .iter()
            .filter_map(|(&tag, bits)| bits.contains(param_idx).then_some(tag))
            .collect()
    }
}

/// Complete module-wide outcome-conditioned argument restitution summaries (§2.4.1).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModuleOutcomes {
    /// Published per-function outcome summaries indexed by [`FuncId`].
    pub funcs: DenseMap<FuncId, FuncOutcomeSummary>,
}

impl ModuleOutcomes {
    /// Returns the published [`FuncOutcomeSummary`] for top-level function `fid`.
    #[must_use]
    pub fn func_summary(&self, fid: FuncId) -> Option<&FuncOutcomeSummary> {
        self.funcs.get(fid)
    }

    /// Returns `true` when operand `slot` of call/primitive `nid` is proven
    /// untouched on every path where `nid` returns failure atom `tag`.
    #[must_use]
    pub fn is_node_slot_untouched(
        &self,
        module: &ZirModule,
        nid: NodeId,
        slot: usize,
        tag: SymId,
    ) -> bool {
        let Some(node) = module.nodes.get(nid) else {
            return false;
        };
        match node.kind {
            NodeKind::Prim(_) => {
                extract_prim_untouched(module, nid).is_some_and(|(prim_tag, mask)| {
                    prim_tag == tag && slot < 64 && (mask & (1u64 << slot)) != 0
                })
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => {
                module.linalg_tag_of(fid).is_none()
                    && self
                        .func_summary(fid)
                        .is_some_and(|s| s.is_param_untouched(slot, tag))
            }
            _ => false,
        }
    }

    /// Returns all failure atom tags on which operand `slot` of `nid` is proven untouched.
    #[must_use]
    pub fn node_untouched_tags(&self, module: &ZirModule, nid: NodeId, slot: usize) -> Vec<SymId> {
        let Some(node) = module.nodes.get(nid) else {
            return Vec::new();
        };
        match node.kind {
            NodeKind::Prim(_) => {
                if let Some((prim_tag, mask)) = extract_prim_untouched(module, nid)
                    && slot < 64
                    && (mask & (1u64 << slot)) != 0
                {
                    vec![prim_tag]
                } else {
                    Vec::new()
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => {
                if module.linalg_tag_of(fid).is_some() {
                    Vec::new()
                } else {
                    self.func_summary(fid)
                        .map_or_else(Vec::new, |s| s.untouched_tags_for_param(slot))
                }
            }
            _ => Vec::new(),
        }
    }

    /// Returns `(possible_atoms, may_return_unknown_atom)` for node `nid`.
    #[must_use]
    pub fn node_possible_atoms(&self, module: &ZirModule, nid: NodeId) -> (BTreeSet<SymId>, bool) {
        let Some(node) = module.nodes.get(nid) else {
            return (BTreeSet::new(), true);
        };
        match node.kind {
            NodeKind::Prim(_) => {
                if let Some((prim_tag, _)) = extract_prim_untouched(module, nid) {
                    let mut set = BTreeSet::new();
                    set.insert(prim_tag);
                    return (set, false);
                }
                let out_non_atom = module
                    .node_outputs(nid)
                    .and_then(|o| o.first())
                    .and_then(|&v| module.edge_fact(v))
                    .is_some_and(|f| zir_type_is_non_atom(&f.ty));
                (BTreeSet::new(), !out_non_atom)
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => match self.func_summary(fid) {
                Some(s) => (s.possible_atoms.clone(), s.may_return_unknown_atom),
                None => (BTreeSet::new(), true),
            },
            _ => (BTreeSet::new(), true),
        }
    }
}

/// Metadata recording an active restitution call/primitive site in [`crate::ModuleRcPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RestitutedCallSite {
    /// Bitmask of input operand slots participating in restitution (`slot < 64`).
    pub slot_mask: u64,
    /// Failure atom tags on which the restituted slot(s) are left untouched.
    pub tags: Vec<SymId>,
    /// Unhandled failure atoms on an `ElseHandle` without a `default_arm` that must
    /// drop the restituted `(value, tag)` pair on the unmatched-atom fallthrough.
    pub unhandled_drops: Vec<(ValueId, SymId)>,
}

/// Metadata recording a residual-shell refill executed at entry of an `ElseHandler`
/// when a dismantled field was restituted inside `ElseBody` (§2.4.2 + §2.4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ShellRefill {
    /// Residual aggregate shell (`Record` or `Tuple`) receiving the refilled field.
    pub agg: ValueId,
    /// Restituted value produced by `DismantleTake` in `ElseBody`.
    pub value: ValueId,
    /// Record field symbol (`Some(sym)`) or `None` for positional `Tuple`.
    pub field_name: Option<SymId>,
    /// Canonical field index (`Tuple` index or sorted `Record` field slot).
    pub field_index: u32,
    /// Ownership-slot bitmask refilled into `agg`.
    pub slot_mask: u64,
}

struct OutcomeCtx<'a> {
    module: &'a ZirModule,
    liveness: &'a ModuleLiveness,
    borrows: &'a BorrowPlan,
    region_atoms: &'a DenseMap<crate::RegionId, AtomSet>,
    call_sccs: &'a CallGraphSccs,
}

/// Computes module-wide outcome-conditioned untouched-parameter summaries in
/// strict `O(P · (V + E))` time using independent per-parameter 2-point rows.
pub fn analyze_outcomes(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
) -> Result<ModuleOutcomes, ZirError> {
    let call_sccs = build_call_graph_sccs(module);
    let region_atoms = compute_region_atom_sets(module, liveness, &call_sccs);
    let mut funcs: DenseMap<FuncId, FuncOutcomeSummary> =
        DenseMap::with_capacity(module.funcs.len());
    for (fid, func) in module.funcs.iter_enumerated() {
        let ra = region_atoms
            .get(func.body)
            .cloned()
            .unwrap_or_else(AtomSet::unknown);
        funcs.insert(
            fid,
            FuncOutcomeSummary {
                possible_atoms: ra.atoms,
                may_return_unknown_atom: ra.unknown,
                untouched_by_tag: BTreeMap::new(),
            },
        );
    }

    let ctx = OutcomeCtx {
        module,
        liveness,
        borrows,
        region_atoms: &region_atoms,
        call_sccs: &call_sccs,
    };
    let mut worklist = SccWorklist::with_capacity(module.funcs.len());
    for (scc_idx, comp) in call_sccs.scc.components.iter().enumerate() {
        let scc_id = u32::try_from(scc_idx).unwrap_or(u32::MAX);
        solve_scc_outcomes(&ctx, scc_id, comp, &mut worklist, &mut funcs);
    }
    Ok(ModuleOutcomes { funcs })
}

fn solve_scc_outcomes(
    ctx: &OutcomeCtx<'_>,
    scc_id: u32,
    comp: &[DsNodeId],
    worklist: &mut SccWorklist,
    funcs: &mut DenseMap<FuncId, FuncOutcomeSummary>,
) {
    if !ctx.call_sccs.is_component_recursive(comp) {
        for &u in comp {
            let fid = FuncId(u.0);
            let next_map = compute_func_untouched(ctx, funcs, fid);
            if let Some(summary) = funcs.get_mut(fid) {
                summary.untouched_by_tag = next_map;
            }
        }
        return;
    }

    seed_recursive_scc(ctx.module, ctx.borrows, comp, funcs);
    for &u in comp {
        worklist.push(FuncId(u.0));
    }
    // Monotone greatest-fixed-point worklist: each update only clears `(tag, param)`
    // bits from the finite initial seed, guaranteeing termination without an iteration cap.
    while let Some(fid) = worklist.pop() {
        let next_map = compute_func_untouched(ctx, funcs, fid);
        if let Some(summary) = funcs.get_mut(fid)
            && intersect_untouched(&mut summary.untouched_by_tag, &next_map)
        {
            ctx.call_sccs
                .enqueue_intra_scc_callers(fid, scc_id, worklist);
        }
    }
}

fn intersect_untouched(
    cur: &mut BTreeMap<SymId, BitSet>,
    next_map: &BTreeMap<SymId, BitSet>,
) -> bool {
    let mut changed = false;
    cur.retain(|tag, cur_bits| {
        let Some(next_bits) = next_map.get(tag) else {
            changed = true;
            return false;
        };
        if cur_bits.intersect_with(next_bits) {
            changed = true;
        }
        !cur_bits.is_empty()
    });
    changed
}

fn seed_recursive_scc(
    module: &ZirModule,
    borrows: &BorrowPlan,
    comp: &[DsNodeId],
    funcs: &mut DenseMap<FuncId, FuncOutcomeSummary>,
) {
    for &u in comp {
        let fid = FuncId(u.0);
        let p_count = module
            .funcs
            .get(fid)
            .and_then(|f| module.regions.get(f.body))
            .map_or(0, |r| r.params.len());
        if let Some(summary) = funcs.get_mut(fid) {
            let mut all_owned = BitSet::with_capacity(p_count);
            for p in 0..p_count {
                if is_owned_rc_param(module, borrows, fid, p) {
                    all_owned.insert(p);
                }
            }
            if !all_owned.is_empty() {
                let tags: Vec<SymId> = summary.possible_atoms.iter().copied().collect();
                for tag in tags {
                    summary.untouched_by_tag.insert(tag, all_owned.clone());
                }
            }
        }
    }
}

pub(crate) fn is_owned_rc_param(
    module: &ZirModule,
    borrows: &BorrowPlan,
    fid: FuncId,
    param_idx: usize,
) -> bool {
    let Some(func) = module.funcs.get(fid) else {
        return false;
    };
    let Some(&pvid) = module
        .regions
        .get(func.body)
        .and_then(|r| r.params.get(param_idx))
    else {
        return false;
    };
    value_needs_rc(module, pvid)
        && borrows.func_params(fid).get(param_idx).copied() == Some(OwnershipMode::Owned)
}

fn compute_func_untouched(
    ctx: &OutcomeCtx<'_>,
    funcs: &DenseMap<FuncId, FuncOutcomeSummary>,
    fid: FuncId,
) -> BTreeMap<SymId, BitSet> {
    if ctx.module.linalg_tag_of(fid).is_some() {
        return BTreeMap::new();
    }
    let Some(func) = ctx.module.funcs.get(fid) else {
        return BTreeMap::new();
    };
    let Some(body_reg) = ctx.module.regions.get(func.body) else {
        return BTreeMap::new();
    };
    if body_reg.results.len() != 1
        || ctx
            .region_atoms
            .get(func.body)
            .is_none_or(|a| a.atoms.is_empty())
    {
        return BTreeMap::new();
    }

    let p_count = body_reg.params.len();
    let mut by_tag: BTreeMap<SymId, BitSet> = BTreeMap::new();
    let row_ctx = RowEvalCtx {
        module: ctx.module,
        liveness: ctx.liveness,
        borrows: ctx.borrows,
        region_atoms: ctx.region_atoms,
        funcs,
    };
    for (p_idx, &pvid) in body_reg.params.iter().enumerate() {
        if !is_owned_rc_param(ctx.module, ctx.borrows, fid, p_idx) {
            continue;
        }
        for tag in eval_param_row_region(&row_ctx, func.body, pvid) {
            by_tag
                .entry(tag)
                .or_insert_with(|| BitSet::with_capacity(p_count))
                .insert(p_idx);
        }
    }
    by_tag
}
