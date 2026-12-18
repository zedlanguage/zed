//! Zero-frame self-tail-call, direct mutual `return_call`, and indirect closure
//! `return_call_indirect` analysis plus dominator tail-lambda contification
//! wiring (`R2-04` `tail-codegen`).
//!
//! 1. `prepare_module_for_codegen` verifies the incoming [`ModuleRcPlan`] and,
//!    whenever local `NodeKind::Lambda` nodes are contifiable, runs
//!    [`zed_zir::contify_module_in_place`], re-plans Perceus RC, applies
//!    refined alias facts, and re-verifies RC balance before SSA lowering.
//! 2. [`analyze_func_tail_calls`] iteratively identifies self-recursive loop
//!    tail calls, cross-function `return_call` targets, and indirect closure
//!    `return_call_indirect` calls in tail position (including inside `Gamma`
//!    branches, collapsed `br_table` switch chains, and `ElseHandle` handler
//!    arms, while strictly excluding `ElseHandle.body` and non-drop exit
//!    continuations) in strict `O(|nodes_in_func|)` time.

#![forbid(unsafe_code)]

#[path = "tail_borrow.rs"]
pub(crate) mod tail_borrow;
#[path = "tree_shake_cg.rs"]
pub(crate) mod tree_shake_cg;
#[path = "trmc_validate.rs"]
mod trmc_validate;

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, FuncId, ModuleRcPlan, NodeId, NodeKind, RcOp, RegionId, RegionRcPlan, ValueId,
    ZirModule, verify_rc_balance,
};

use crate::CodegenError;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower_fuel::FuelSccPlan;

use self::tail_borrow::{
    TailBorrowPlan, can_direct_tail_call, can_indirect_tail_call, collect_borrowed_rc_params,
};

pub(crate) use self::tree_shake_cg::{
    PreparedModule, prepare_module_with_overrides, region_has_non_tail_calls,
    region_has_non_tail_calls_with_leaves,
};

/// Verifies `rc_plan` against `zir`, defensively prunes unreachable functions
/// when `allow_shake` is `true`, runs dominator tail-lambda contification when
/// eligible lambdas exist, and verifies Perceus RC balance before SSA lowering.
pub(crate) fn prepare_module_for_codegen<'a>(
    zir: &'a ZirModule,
    rc_plan: &'a ModuleRcPlan,
) -> Result<PreparedModule<'a>, CodegenError> {
    prepare_module_for_codegen_opts(zir, rc_plan, true)
}

pub(crate) fn prepare_module_for_codegen_opts<'a>(
    zir: &'a ZirModule,
    rc_plan: &'a ModuleRcPlan,
    allow_shake: bool,
) -> Result<PreparedModule<'a>, CodegenError> {
    verify_rc_balance(zir, rc_plan)?;
    trmc_validate::validate_trmc_hole_ops(zir)?;
    tree_shake_cg::run_prepare_module(zir, rc_plan, allow_shake)
}

/// Per-function plan identifying safe self-recursive loop tail calls, direct
/// cross-function `return_call` sites, indirect closure `return_call_indirect`
/// sites, and their enclosing tail-position control-flow nodes.
#[derive(Clone, Debug, Default)]
pub struct FuncTailPlan {
    tail_nodes: FastHashMap<RegionId, NodeId>,
    self_tail_applies: FastHashSet<NodeId>,
    direct_tail_applies: FastHashSet<NodeId>,
    indirect_tail_applies: FastHashSet<NodeId>,
    borrowed_rc_params: Vec<(usize, ValueId)>,
}

impl FuncTailPlan {
    /// Returns `true` when this function contains no lowered tail calls of any kind.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.self_tail_applies.is_empty()
            && self.direct_tail_applies.is_empty()
            && self.indirect_tail_applies.is_empty()
    }

    /// Returns `true` when this function contains at least one self-tail-call
    /// lowered to a zero-frame SSA loop back-edge.
    #[must_use]
    pub fn has_self_tail(&self) -> bool {
        !self.self_tail_applies.is_empty()
    }

    /// Returns all self-recursive tail `Apply` node IDs.
    #[must_use]
    pub fn self_tail_apply_ids(&self) -> Vec<NodeId> {
        self.self_tail_applies.iter().copied().collect()
    }

    /// Returns the number of self-recursive tail `Apply` sites scheduled for loop lowering.
    #[must_use]
    pub fn tail_call_count(&self) -> usize {
        self.self_tail_applies.len()
    }

    /// Returns the number of cross-function direct tail `Apply` sites lowered to `return_call`.
    #[must_use]
    pub fn direct_tail_count(&self) -> usize {
        self.direct_tail_applies.len()
    }

    /// Returns the number of indirect closure tail `Apply` sites lowered to `return_call_indirect`.
    #[must_use]
    pub fn indirect_tail_count(&self) -> usize {
        self.indirect_tail_applies.len()
    }

    /// Returns the tail-position node in `rid` (only if it reaches a lowered tail call).
    #[must_use]
    pub fn tail_node_of(&self, rid: RegionId) -> Option<NodeId> {
        self.tail_nodes.get(&rid).copied()
    }

    /// Returns `true` if `nid` is a self-recursive `Apply` lowered to a loop back-edge.
    #[must_use]
    pub fn is_self_tail_apply(&self, nid: NodeId) -> bool {
        self.self_tail_applies.contains(&nid)
    }

    /// Returns `true` if `nid` is a cross-function direct `Apply` lowered to `return_call`.
    #[must_use]
    pub fn is_direct_tail_apply(&self, nid: NodeId) -> bool {
        self.direct_tail_applies.contains(&nid)
    }

    /// Returns `true` if `nid` is an indirect closure `Apply` lowered to `return_call_indirect`.
    #[must_use]
    pub fn is_indirect_tail_apply(&self, nid: NodeId) -> bool {
        self.indirect_tail_applies.contains(&nid)
    }

    /// Returns `true` if `nid` is lowered as a self-tail loop, direct `return_call`,
    /// or indirect `return_call_indirect`.
    #[must_use]
    pub fn is_any_tail_apply(&self, nid: NodeId) -> bool {
        self.is_self_tail_apply(nid)
            || self.is_direct_tail_apply(nid)
            || self.is_indirect_tail_apply(nid)
    }

    /// Returns `(param_index, param_vid)` pairs for RC-tracked `Borrowed` formal parameters
    /// that require loop-carried or mask-transferred ownership flags across tail steps.
    pub(crate) fn borrowed_rc_params(&self) -> &[(usize, ValueId)] {
        &self.borrowed_rc_params
    }
}

struct TailAnalyzer<'a> {
    zir: &'a ZirModule,
    rc: &'a ModuleRcPlan,
    opt: Option<&'a ModuleOptPlan>,
    borrow: Option<&'a TailBorrowPlan>,
    fuel_scc: Option<&'a FuelSccPlan>,
    caller_fid: Option<FuncId>,
    body_param_len: usize,
    caller_results: &'a [ValueId],
    borrowed_rc_params: Vec<(usize, ValueId)>,
    candidate_nodes: FastHashMap<RegionId, NodeId>,
    self_tail_applies: FastHashSet<NodeId>,
    direct_tail_applies: FastHashSet<NodeId>,
    indirect_tail_applies: FastHashSet<NodeId>,
    tail_edges: Vec<(RegionId, RegionId)>,
    has_tail_region: FastHashSet<RegionId>,
}

/// Analyzes top-level function `fid` (`body_rid`) iteratively in `O(|nodes_in_func|)`
/// time to identify safe self-tail, direct `return_call`, and indirect
/// `return_call_indirect` sites.
#[must_use]
pub fn analyze_func_tail_calls(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    fid: FuncId,
    body_rid: RegionId,
) -> FuncTailPlan {
    let borrow = TailBorrowPlan::build(zir, rc);
    analyze_func_tail_calls_with_plan(zir, rc, opt, &borrow, None, fid, body_rid)
}

pub(crate) fn analyze_func_tail_calls_with_plan(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    borrow: &TailBorrowPlan,
    fuel_scc: Option<&FuelSccPlan>,
    fid: FuncId,
    body_rid: RegionId,
) -> FuncTailPlan {
    analyze_tail_calls_inner(
        zir,
        rc,
        Some(opt),
        Some(borrow),
        fuel_scc,
        Some(fid),
        body_rid,
    )
}

pub(crate) fn analyze_func_tail_calls_unopt(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    borrow: &TailBorrowPlan,
    fid: FuncId,
    body_rid: RegionId,
) -> FuncTailPlan {
    analyze_tail_calls_inner(zir, rc, None, Some(borrow), None, Some(fid), body_rid)
}

/// Self-tail-only `O(|nodes_in_func|)` analyzer used by backends (e.g. Wasm)
/// that lower only intra-function loop back-edges without cross-function `return_call`.
pub(crate) fn analyze_func_self_tail_calls_unopt(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    fid: FuncId,
    body_rid: RegionId,
) -> FuncTailPlan {
    analyze_tail_calls_inner(zir, rc, None, None, None, Some(fid), body_rid)
}

pub(crate) fn analyze_lambda_tail_calls(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    borrow: &TailBorrowPlan,
    body_rid: RegionId,
) -> FuncTailPlan {
    analyze_tail_calls_inner(zir, rc, Some(opt), Some(borrow), None, None, body_rid)
}

fn analyze_tail_calls_inner(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: Option<&ModuleOptPlan>,
    borrow: Option<&TailBorrowPlan>,
    fuel_scc: Option<&FuelSccPlan>,
    caller_fid: Option<FuncId>,
    body_rid: RegionId,
) -> FuncTailPlan {
    if caller_fid.is_some_and(|fid| zir.is_memoized_func(fid)) {
        return FuncTailPlan::default();
    }
    let Some(body_reg) = zir.regions.get(body_rid) else {
        return FuncTailPlan::default();
    };
    if rc.region(body_rid).is_none() {
        return FuncTailPlan::default();
    }
    let borrowed_rc_params = if caller_fid.is_some() {
        collect_borrowed_rc_params(zir, rc, body_rid)
    } else {
        Vec::new()
    };
    let mut st = TailAnalyzer {
        zir,
        rc,
        opt,
        borrow,
        fuel_scc,
        caller_fid,
        body_param_len: body_reg.params.len(),
        caller_results: &body_reg.results,
        borrowed_rc_params,
        candidate_nodes: FastHashMap::default(),
        self_tail_applies: FastHashSet::default(),
        direct_tail_applies: FastHashSet::default(),
        indirect_tail_applies: FastHashSet::default(),
        tail_edges: Vec::new(),
        has_tail_region: FastHashSet::default(),
    };
    st.walk_tail_regions(body_rid);
    st.build_pruned_plan()
}

impl TailAnalyzer<'_> {
    fn walk_tail_regions(&mut self, body_rid: RegionId) {
        let mut work = vec![body_rid];
        let mut visited = FastHashSet::default();
        while let Some(rid) = work.pop() {
            if !visited.insert(rid) {
                continue;
            }
            let Some(nid) = self.valid_tail_node(rid) else {
                continue;
            };
            let Some(node) = self.zir.nodes.get(nid) else {
                continue;
            };
            let inputs = self.zir.node_inputs(nid).unwrap_or(&[]);
            let outputs = self.zir.node_outputs(nid).unwrap_or(&[]);
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(target_fid),
                } => self.classify_direct_apply(rid, nid, target_fid, inputs, outputs),
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                } => self.classify_indirect_apply(rid, nid, inputs, outputs),
                NodeKind::Gamma { branches } => {
                    self.candidate_nodes.insert(rid, nid);
                    self.push_gamma_branches(rid, nid, branches, &mut work);
                }
                NodeKind::ElseHandle {
                    arms, default_arm, ..
                } => {
                    self.candidate_nodes.insert(rid, nid);
                    self.push_else_handlers(rid, arms, default_arm, &mut work);
                }
                _ => {}
            }
        }
    }

    fn classify_direct_apply(
        &mut self,
        rid: RegionId,
        nid: NodeId,
        target_fid: FuncId,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) {
        if Some(target_fid) == self.caller_fid
            && inputs.len() == self.body_param_len
            && outputs.len() == self.caller_results.len()
        {
            self.candidate_nodes.insert(rid, nid);
            self.self_tail_applies.insert(nid);
            self.has_tail_region.insert(rid);
        } else if let Some(borrow) = self.borrow
            && can_direct_tail_call(
                self.zir,
                self.rc,
                self.opt,
                borrow,
                self.fuel_scc,
                self.caller_fid,
                self.caller_results,
                nid,
                target_fid,
                inputs,
                outputs,
            )
        {
            self.candidate_nodes.insert(rid, nid);
            self.direct_tail_applies.insert(nid);
            self.has_tail_region.insert(rid);
        }
    }

    fn classify_indirect_apply(
        &mut self,
        rid: RegionId,
        nid: NodeId,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) {
        if self.borrow.is_some()
            && can_indirect_tail_call(
                self.opt,
                self.fuel_scc,
                self.caller_fid,
                self.caller_results,
                inputs,
                outputs,
            )
        {
            self.candidate_nodes.insert(rid, nid);
            self.indirect_tail_applies.insert(nid);
            self.has_tail_region.insert(rid);
        }
    }

    fn valid_tail_node(&self, rid: RegionId) -> Option<NodeId> {
        let reg = self.zir.regions.get(rid)?;
        let rplan = self.rc.region(rid)?;
        let nid = find_last_live_node(rplan, self.opt)?;
        let outputs = self.zir.node_outputs(nid).unwrap_or(&[]);
        if outputs != reg.results.as_slice() {
            return None;
        }
        let post_ops = self.rc.node(nid).map_or(&[][..], |n| &n.post);
        if !ops_are_pure_non_output_drops(post_ops, outputs)
            || !ops_are_pure_non_output_drops(&rplan.exit_ops, outputs)
        {
            return None;
        }
        Some(nid)
    }

    fn push_gamma_branches(
        &mut self,
        parent: RegionId,
        nid: NodeId,
        branches: zed_zir::IdSpan,
        work: &mut Vec<RegionId>,
    ) {
        let br_ids = self.zir.gamma_branches(branches).unwrap_or(&[]);
        let chosen = self
            .opt
            .and_then(|o| o.node(nid).static_gamma_branch)
            .and_then(|c| br_ids.get(c));
        let targets: &[RegionId] = chosen.map_or(br_ids, std::slice::from_ref);
        for &br in targets {
            self.tail_edges.push((parent, br));
            work.push(br);
        }
    }

    fn push_else_handlers(
        &mut self,
        parent: RegionId,
        arms: zed_zir::IdSpan,
        default_arm: Option<RegionId>,
        work: &mut Vec<RegionId>,
    ) {
        for arm in self.zir.else_arms(arms).unwrap_or(&[]) {
            self.tail_edges.push((parent, arm.handler));
            work.push(arm.handler);
        }
        if let Some(def_rid) = default_arm {
            self.tail_edges.push((parent, def_rid));
            work.push(def_rid);
        }
    }

    fn build_pruned_plan(mut self) -> FuncTailPlan {
        if self.self_tail_applies.is_empty()
            && self.direct_tail_applies.is_empty()
            && self.indirect_tail_applies.is_empty()
        {
            return FuncTailPlan::default();
        }
        for &(parent, child) in self.tail_edges.iter().rev() {
            if self.has_tail_region.contains(&child) {
                self.has_tail_region.insert(parent);
            }
        }
        let mut tail_nodes = FastHashMap::default();
        for (rid, nid) in self.candidate_nodes {
            if self.has_tail_region.contains(&rid) {
                tail_nodes.insert(rid, nid);
            }
        }
        FuncTailPlan {
            tail_nodes,
            self_tail_applies: self.self_tail_applies,
            direct_tail_applies: self.direct_tail_applies,
            indirect_tail_applies: self.indirect_tail_applies,
            borrowed_rc_params: self.borrowed_rc_params,
        }
    }
}

fn find_last_live_node(rplan: &RegionRcPlan, opt: Option<&ModuleOptPlan>) -> Option<NodeId> {
    rplan
        .node_order
        .iter()
        .rev()
        .copied()
        .find(|&nid| opt.is_none_or(|o| !o.node(nid).is_dead))
}

fn ops_are_pure_non_output_drops(ops: &[RcOp], outputs: &[ValueId]) -> bool {
    ops.iter().all(|&op| match op {
        RcOp::Drop(v) | RcOp::DropResidual { agg: v, .. } => !outputs.contains(&v),
        _ => false,
    })
}

pub(crate) fn value_needs_rc(zir: &ZirModule, vid: ValueId) -> bool {
    zir.edge_fact(vid).is_none_or(|f| f.needs_rc())
}
