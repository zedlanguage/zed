//! Zero-frame self-tail-call analysis and dominator tail-lambda contification
//! wiring (`R2-04` `tail-codegen`).
//!
//! 1. `prepare_module_for_codegen` verifies the incoming [`ModuleRcPlan`] and,
//!    whenever local `NodeKind::Lambda` nodes are contifiable, runs
//!    [`zed_zir::contify_module_in_place`], re-plans Perceus RC, applies
//!    refined alias facts, and re-verifies RC balance before SSA lowering.
//! 2. [`analyze_func_tail_calls`] iteratively identifies top-level self-recursive
//!    `Apply` calls in tail position (including inside `Gamma` branches, collapsed
//!    `br_table` switch chains, and `ElseHandle` handler arms, while strictly
//!    excluding `ElseHandle.body` and non-drop exit continuations) in strict
//!    `O(|nodes_in_func|)` time.

#[path = "trmc_validate.rs"]
mod trmc_validate;

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, ContifyDecision, ContifyPlan, ContifyStats, FuncId, ModuleRcPlan, NodeId,
    NodeKind, OwnershipMode, RcOp, RegionId, RegionRcPlan, ValueId, ZirModule,
    analyze_contification, apply_alias_facts, contify_module_in_place, plan_module_rc,
    verify_rc_balance,
};

use crate::CodegenError;
use crate::proof_opts::ModuleOptPlan;

/// Contified and RC-verified [`ZirModule`] + [`ModuleRcPlan`] ready for codegen.
pub(crate) enum PreparedModule<'a> {
    /// Original module and RC plan borrowed without copying (zero contifiable lambdas).
    Borrowed {
        zir: &'a ZirModule,
        rc: &'a ModuleRcPlan,
        contify_stats: ContifyStats,
    },
    /// Freshly contified module with recomputed, verified Perceus RC plan.
    Owned {
        owned: Box<(ZirModule, ModuleRcPlan)>,
        contify_stats: ContifyStats,
        per_func_contified: Vec<usize>,
    },
}

impl PreparedModule<'_> {
    #[inline]
    pub(crate) fn zir(&self) -> &ZirModule {
        match self {
            Self::Borrowed { zir, .. } => zir,
            Self::Owned { owned, .. } => &owned.0,
        }
    }

    #[inline]
    pub(crate) fn rc(&self) -> &ModuleRcPlan {
        match self {
            Self::Borrowed { rc, .. } => rc,
            Self::Owned { owned, .. } => &owned.1,
        }
    }

    #[inline]
    pub(crate) const fn contify_stats(&self) -> ContifyStats {
        match self {
            Self::Borrowed { contify_stats, .. } | Self::Owned { contify_stats, .. } => {
                *contify_stats
            }
        }
    }

    #[inline]
    pub(crate) fn contified_for_func(&self, fid: FuncId) -> usize {
        match self {
            Self::Borrowed { .. } => 0,
            Self::Owned {
                per_func_contified, ..
            } => per_func_contified.get(fid.0 as usize).copied().unwrap_or(0),
        }
    }
}

fn count_contified_per_func(zir: &ZirModule, plan: &ContifyPlan) -> Vec<usize> {
    let mut counts = vec![0usize; zir.funcs.len()];
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        let mut stack = vec![fdef.body];
        let mut count = 0usize;
        while let Some(rid) = stack.pop() {
            let Some(reg) = zir.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                if plan
                    .decision(nid)
                    .is_some_and(ContifyDecision::is_contified)
                {
                    count += 1;
                }
                if let Some(node) = zir.nodes.get(nid) {
                    match node.kind {
                        NodeKind::Gamma { branches }
                        | NodeKind::ParBool { branches, .. }
                        | NodeKind::ParFork { branches, .. }
                        | NodeKind::DagSchedule {
                            chunks: branches, ..
                        } => {
                            stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
                        }
                        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                            stack.push(body);
                        }
                        NodeKind::ElseHandle {
                            body,
                            arms,
                            default_arm,
                        } => {
                            stack.push(body);
                            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                                stack.push(arm.handler);
                            }
                            stack.extend(default_arm);
                        }
                        _ => {}
                    }
                }
            }
        }
        counts[fid.0 as usize] = count;
    }
    counts
}

/// Verifies `rc_plan` against `zir`, runs dominator tail-lambda contification
/// when eligible lambdas exist, and re-runs Perceus RC planning, alias
/// refinement, and RC balance verification before SSA lowering.
pub(crate) fn prepare_module_for_codegen<'a>(
    zir: &'a ZirModule,
    rc_plan: &'a ModuleRcPlan,
) -> Result<PreparedModule<'a>, CodegenError> {
    verify_rc_balance(zir, rc_plan)?;
    trmc_validate::validate_trmc_hole_ops(zir)?;
    let has_lambda = zir
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Lambda { .. }));
    if !has_lambda {
        return Ok(PreparedModule::Borrowed {
            zir,
            rc: rc_plan,
            contify_stats: ContifyStats::default(),
        });
    }
    let plan = analyze_contification(zir)?;
    if plan.contifiable_count() == 0 {
        return Ok(PreparedModule::Borrowed {
            zir,
            rc: rc_plan,
            contify_stats: plan.stats(),
        });
    }
    let per_func_contified = count_contified_per_func(zir, &plan);
    let mut owned = zir.clone();
    let contify_stats = contify_module_in_place(&mut owned)?;
    let new_rc = plan_module_rc(&owned)?;
    apply_alias_facts(&mut owned, &new_rc);
    verify_rc_balance(&owned, &new_rc)?;
    Ok(PreparedModule::Owned {
        owned: Box::new((owned, new_rc)),
        contify_stats,
        per_func_contified,
    })
}

/// Per-function plan identifying safe self-recursive tail calls and their
/// enclosing tail-position control-flow nodes.
#[derive(Clone, Debug, Default)]
pub struct FuncTailPlan {
    tail_nodes: FastHashMap<RegionId, NodeId>,
    self_tail_applies: FastHashSet<NodeId>,
    borrowed_rc_params: Vec<(usize, ValueId)>,
}

impl FuncTailPlan {
    /// Returns `true` when this function contains no lowered self-tail-calls.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.self_tail_applies.is_empty()
    }

    /// Returns the number of self-recursive tail `Apply` sites scheduled for loop lowering.
    #[must_use]
    pub fn tail_call_count(&self) -> usize {
        self.self_tail_applies.len()
    }

    /// Returns the tail-position node in `rid` (only if it reaches a self-tail-call).
    #[must_use]
    pub fn tail_node_of(&self, rid: RegionId) -> Option<NodeId> {
        self.tail_nodes.get(&rid).copied()
    }

    /// Returns `true` if `nid` is a self-recursive `Apply` lowered to a loop back-edge.
    #[must_use]
    pub fn is_self_tail_apply(&self, nid: NodeId) -> bool {
        self.self_tail_applies.contains(&nid)
    }

    /// Returns `(param_index, param_vid)` pairs for RC-tracked `Borrowed` formal parameters
    /// that require loop-carried ownership flags across tail iterations.
    pub(crate) fn borrowed_rc_params(&self) -> &[(usize, ValueId)] {
        &self.borrowed_rc_params
    }
}

struct TailAnalyzer<'a> {
    zir: &'a ZirModule,
    rc: &'a ModuleRcPlan,
    opt: Option<&'a ModuleOptPlan>,
    fid: FuncId,
    body_param_len: usize,
    body_result_len: usize,
    borrowed_rc_params: Vec<(usize, ValueId)>,
    candidate_nodes: FastHashMap<RegionId, NodeId>,
    self_tail_applies: FastHashSet<NodeId>,
    tail_edges: Vec<(RegionId, RegionId)>,
    has_tail_region: FastHashSet<RegionId>,
}

/// Analyzes top-level function `fid` (`body_rid`) iteratively in `O(|nodes_in_func|)`
/// time to identify safe zero-frame self-recursive tail calls.
#[must_use]
pub fn analyze_func_tail_calls(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    fid: FuncId,
    body_rid: RegionId,
) -> FuncTailPlan {
    analyze_func_tail_calls_inner(zir, rc, Some(opt), fid, body_rid)
}

pub(crate) fn analyze_func_tail_calls_unopt(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    fid: FuncId,
    body_rid: RegionId,
) -> FuncTailPlan {
    analyze_func_tail_calls_inner(zir, rc, None, fid, body_rid)
}

fn analyze_func_tail_calls_inner(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: Option<&ModuleOptPlan>,
    fid: FuncId,
    body_rid: RegionId,
) -> FuncTailPlan {
    let (Some(body_reg), Some(body_rplan)) = (zir.regions.get(body_rid), rc.region(body_rid))
    else {
        return FuncTailPlan::default();
    };
    let mut borrowed_rc_params = Vec::new();
    for (idx, (&pvid, &mode)) in body_reg
        .params
        .iter()
        .zip(body_rplan.param_modes.iter())
        .enumerate()
    {
        if mode == OwnershipMode::Borrowed && value_needs_rc(zir, pvid) {
            borrowed_rc_params.push((idx, pvid));
        }
    }
    let mut st = TailAnalyzer {
        zir,
        rc,
        opt,
        fid,
        body_param_len: body_reg.params.len(),
        body_result_len: body_reg.results.len(),
        borrowed_rc_params,
        candidate_nodes: FastHashMap::default(),
        self_tail_applies: FastHashSet::default(),
        tail_edges: Vec::new(),
        has_tail_region: FastHashSet::default(),
    };
    st.walk_tail_regions(body_rid);
    st.build_pruned_plan()
}

impl TailAnalyzer<'_> {
    fn walk_tail_regions(&mut self, body_rid: RegionId) {
        let mut work = vec![body_rid];
        while let Some(rid) = work.pop() {
            let Some(nid) = self.valid_tail_node(rid) else {
                continue;
            };
            if let Some(node) = self.zir.nodes.get(nid) {
                let inputs = self.zir.node_inputs(nid).unwrap_or(&[]);
                let outputs = self.zir.node_outputs(nid).unwrap_or(&[]);
                match node.kind {
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(target_fid),
                    } if target_fid == self.fid
                        && inputs.len() == self.body_param_len
                        && outputs.len() == self.body_result_len =>
                    {
                        self.candidate_nodes.insert(rid, nid);
                        self.self_tail_applies.insert(nid);
                        self.has_tail_region.insert(rid);
                    }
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
        if self.self_tail_applies.is_empty() {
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

/// Returns `true` when `root` can execute at least one call that is NOT a
/// zero-frame self-tail-call in `tail_plan`.
pub(crate) fn region_has_non_tail_calls(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    root: RegionId,
    tail_plan: &FuncTailPlan,
) -> bool {
    region_has_non_tail_calls_inner(zir, Some(opt), root, tail_plan)
}

pub(crate) fn region_has_non_tail_calls_unopt(
    zir: &ZirModule,
    root: RegionId,
    tail_plan: &FuncTailPlan,
) -> bool {
    region_has_non_tail_calls_inner(zir, None, root, tail_plan)
}

fn region_has_non_tail_calls_inner(
    zir: &ZirModule,
    opt: Option<&ModuleOptPlan>,
    root: RegionId,
    tail_plan: &FuncTailPlan,
) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let nopt = opt.map(|o| o.node(nid)).unwrap_or_default();
            if nopt.is_dead || tail_plan.is_self_tail_apply(nid) {
                continue;
            }
            if let Some(node) = zir.nodes.get(nid) {
                match node.kind {
                    NodeKind::Apply { .. } => return true,
                    NodeKind::Gamma { branches } => {
                        let Some(brs) = zir.gamma_branches(branches) else {
                            return true;
                        };
                        let chosen = nopt.static_gamma_branch.and_then(|c| brs.get(c));
                        stack.extend_from_slice(chosen.map_or(brs, std::slice::from_ref));
                    }
                    NodeKind::ParBool { branches, .. }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::DagSchedule {
                        chunks: branches, ..
                    } => {
                        let Some(brs) = zir.gamma_branches(branches) else {
                            return true;
                        };
                        stack.extend_from_slice(brs);
                    }
                    NodeKind::Theta { body } => stack.push(body),
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push(body);
                        let Some(list) = zir.else_arms(arms) else {
                            return true;
                        };
                        for arm in list {
                            stack.push(arm.handler);
                        }
                        if let Some(def) = default_arm {
                            stack.push(def);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    false
}
