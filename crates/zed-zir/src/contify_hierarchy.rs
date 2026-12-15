//! Region containment hierarchy, Cooper-Harvey-Kennedy region dominators,
//! `O(log R)` binary-lifting LCA, lambda discovery, and tail-node classification.

use zed_ds::{BitSet, DenseMap, DiGraphBuilder, Dominators, Id, NodeId as DsNodeId};

use crate::contify::{CallableId, ContifySkipReason, LambdaInfo, TailCallSite, idx_u32, rid_idx};
use crate::contify_flow::ValFlow;
use crate::error::ZirError;
use crate::ir::{
    ApplyTarget, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind, ValueId, ValueOrigin,
    ZirModule,
};
use crate::rc_liveness::ModuleLiveness;
use crate::validate::for_each_child_region;

/// Region containment hierarchy, dominator tree, and `O(log R)` binary-lifting LCA table.
pub(crate) struct RegionHierarchy {
    pub(crate) parent_region: Vec<Option<RegionId>>,
    pub(crate) depth: Vec<u32>,
    pub(crate) enclosing_callable: Vec<Option<CallableId>>,
    pub(crate) is_tail_region: Vec<bool>,
    pub(crate) tail_node: Vec<Option<NodeId>>,
    pub(crate) dom: Dominators,
    up_table: Vec<Vec<u32>>,
}

impl RegionHierarchy {
    /// Computes the lowest common ancestor of `a` and `b` in `O(log R)` time.
    pub(crate) fn lca(&self, mut a: RegionId, mut b: RegionId) -> Option<RegionId> {
        if self.dominates(a, b) {
            return Some(a);
        }
        if self.dominates(b, a) {
            return Some(b);
        }
        if self.depth[rid_idx(a)] < self.depth[rid_idx(b)] {
            std::mem::swap(&mut a, &mut b);
        }
        let diff = self.depth[rid_idx(a)] - self.depth[rid_idx(b)];
        a = self.lift(a, diff);
        for k in (0..self.up_table.len()).rev() {
            let pa = self.up_table[k][rid_idx(a)];
            let pb = self.up_table[k][rid_idx(b)];
            if pa != pb && pa != u32::MAX && pb != u32::MAX {
                a = RegionId(pa);
                b = RegionId(pb);
            }
        }
        self.parent_region[rid_idx(a)]
    }

    fn lift(&self, mut r: RegionId, mut rem: u32) -> RegionId {
        let mut bit = 0usize;
        while rem > 0 {
            if (rem & 1) != 0 {
                let next = self.up_table[bit][rid_idx(r)];
                if next != u32::MAX {
                    r = RegionId(next);
                }
            }
            rem >>= 1;
            bit += 1;
        }
        r
    }

    /// Returns `true` when `ancestor` dominates `descendant` in the region tree.
    pub(crate) fn dominates(&self, ancestor: RegionId, descendant: RegionId) -> bool {
        self.dom
            .dominates(DsNodeId(ancestor.0), DsNodeId(descendant.0))
    }
}

/// Discovers all local `NodeKind::Lambda` nodes in deterministic [`NodeId`] order.
pub(crate) fn discover_lambdas(
    module: &ZirModule,
) -> Result<(Vec<LambdaInfo>, DenseMap<NodeId, u32>), ZirError> {
    let mut lambdas = Vec::new();
    let mut by_node = DenseMap::with_capacity(module.nodes.len());
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } = node.kind
        {
            let idx = idx_u32(lambdas.len(), "lambdas")?;
            let output_val = module
                .node_outputs(nid)
                .and_then(|o| o.first().copied())
                .ok_or(ZirError::OutputArityMismatch {
                    region: node.region,
                    node: nid,
                    expected: 1,
                    got: 0,
                })?;
            by_node.insert(nid, idx);
            lambdas.push(LambdaInfo {
                idx,
                node: nid,
                owner_region: node.region,
                body,
                output_val,
                param_count,
                result_count,
            });
        }
    }
    Ok((lambdas, by_node))
}

/// Builds the region containment tree, CHK dominators, tail flags, and LCA table.
pub(crate) fn build_region_hierarchy(
    module: &ZirModule,
    lambda_by_node: &DenseMap<NodeId, u32>,
    liveness: &ModuleLiveness,
) -> Result<RegionHierarchy, ZirError> {
    let r_count = module.regions.len();
    let root_ds = DsNodeId(idx_u32(r_count, "regions")?);
    let mut gb = DiGraphBuilder::with_nodes(r_count + 1);
    let mut parent_region = vec![None; r_count];
    let mut enclosing_callable = vec![None; r_count];
    let mut is_tail_region = vec![false; r_count];
    let mut tail_node = vec![None; r_count];

    let mut used_by_non_return = BitSet::with_capacity(module.values.len());
    for (nid, node) in module.nodes.iter_enumerated() {
        if !matches!(node.kind, NodeKind::Return) {
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                used_by_non_return.insert(inp.index());
            }
        }
    }
    for_each_dynamic_patch_val(module, |v| {
        used_by_non_return.insert(v.index());
    });
    for (rid, region) in module.regions.iter_enumerated() {
        let order = liveness
            .region(rid)
            .map_or(region.nodes.as_slice(), |r| r.node_order.as_slice());
        tail_node[rid_idx(rid)] = find_tail_node(module, rid, region, order, &used_by_non_return);
    }

    let mut roots: Vec<(RegionId, Option<CallableId>, bool)> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        gb.add_edge(root_ds, DsNodeId(func.body.0));
        roots.push((func.body, Some(CallableId::Func(fid)), true));
    }

    for (rid, region) in module.regions.iter_enumerated() {
        for &nid in &region.nodes {
            if let Some(node) = module.nodes.get(nid) {
                let _ = for_each_child_region(module, node.kind, |child, _| {
                    parent_region[rid_idx(child)] = Some(rid);
                    gb.add_edge(DsNodeId(rid.0), DsNodeId(child.0));
                    Ok(())
                });
            }
        }
    }

    let Ok(dom) = Dominators::compute(&gb.build(), root_ds) else {
        return Err(ZirError::CapacityOverflow {
            what: "region dominators",
        });
    };
    let depth = propagate_hierarchy_attrs(
        module,
        lambda_by_node,
        &roots,
        &tail_node,
        &mut enclosing_callable,
        &mut is_tail_region,
    );
    let up_table = build_binary_lifting(&parent_region, r_count);

    Ok(RegionHierarchy {
        parent_region,
        depth,
        enclosing_callable,
        is_tail_region,
        tail_node,
        dom,
        up_table,
    })
}

fn propagate_hierarchy_attrs(
    module: &ZirModule,
    lambda_by_node: &DenseMap<NodeId, u32>,
    roots: &[(RegionId, Option<CallableId>, bool)],
    tail_node: &[Option<NodeId>],
    enclosing_callable: &mut [Option<CallableId>],
    is_tail_region: &mut [bool],
) -> Vec<u32> {
    let mut depth = vec![0u32; module.regions.len()];
    let mut stack: Vec<(RegionId, Option<CallableId>, bool, u32)> =
        roots.iter().map(|&(r, c, t)| (r, c, t, 0u32)).collect();
    while let Some((rid, callable, tail_here, d)) = stack.pop() {
        let idx = rid_idx(rid);
        enclosing_callable[idx] = callable;
        is_tail_region[idx] = tail_here;
        depth[idx] = d;
        let Some(region) = module.regions.get(rid) else {
            continue;
        };
        let r_tail = tail_node[idx];
        for &nid in &region.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            let is_t = r_tail == Some(nid);
            let lam_idx = lambda_by_node.get(nid).copied();
            let _ = for_each_child_region(module, node.kind, |child, kind| {
                let (child_call, child_tail) = match kind {
                    RegionKind::Lambda => (lam_idx.map(CallableId::Lambda), true),
                    RegionKind::GammaBranch | RegionKind::ElseHandler => {
                        (callable, tail_here && is_t)
                    }
                    RegionKind::ElseBody
                    | RegionKind::ThetaBody
                    | RegionKind::ParBoolBranch
                    | RegionKind::ParForkBranch
                    | RegionKind::DagChunk
                    | RegionKind::Function => (callable, false),
                };
                stack.push((child, child_call, child_tail, d.saturating_add(1)));
                Ok(())
            });
        }
    }
    depth
}

fn build_binary_lifting(parent_region: &[Option<RegionId>], r_count: usize) -> Vec<Vec<u32>> {
    let levels = (usize::BITS - r_count.max(1).leading_zeros()) as usize + 1;
    let mut up = vec![vec![u32::MAX; r_count]; levels];
    for (i, p) in parent_region.iter().enumerate() {
        if let Some(pid) = p {
            up[0][i] = pid.0;
        }
    }
    for k in 1..levels {
        for i in 0..r_count {
            let mid = up[k - 1][i];
            if mid != u32::MAX {
                up[k][i] = up[k - 1][mid as usize];
            }
        }
    }
    up
}

/// Identifies the unique tail node of `region` in topological `node_order` in `O(|nodes|)`.
pub(crate) fn find_tail_node(
    module: &ZirModule,
    rid: RegionId,
    region: &Region,
    node_order: &[NodeId],
    used_by_non_return: &BitSet,
) -> Option<NodeId> {
    let candidate = if let Some(&first_res) = region.results.first() {
        let def = module.values.get(first_res)?;
        let ValueOrigin::NodeOutput { node, index: 0 } = def.origin else {
            return None;
        };
        if def.region != rid {
            return None;
        }
        node
    } else {
        node_order
            .iter()
            .rev()
            .copied()
            .find(|&n| !matches!(module.nodes.get(n).map(|x| x.kind), Some(NodeKind::Return)))?
    };

    let outs = module.node_outputs(candidate)?;
    if outs != region.results.as_slice() {
        return None;
    }
    let pos = node_order.iter().position(|&n| n == candidate)?;
    for &later in &node_order[pos + 1..] {
        let kind = module.nodes.get(later)?.kind;
        if !matches!(kind, NodeKind::Return) && !node_is_pure_total_leaf(kind) {
            return None;
        }
    }
    if outs.iter().any(|v| used_by_non_return.contains(v.index())) {
        return None;
    }
    Some(candidate)
}

const fn node_is_pure_total_leaf(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Lambda { .. } => true,
        NodeKind::Prim(op) => prim_is_pure_total(op),
        NodeKind::Apply { .. }
        | NodeKind::Gamma { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::Theta { .. }
        | NodeKind::ElseHandle { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Return => false,
    }
}

const fn prim_is_pure_total(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::And
            | PrimOp::Or
            | PrimOp::Not
            | PrimOp::Xor
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::TupleMake
            | PrimOp::TupleGet(_)
            | PrimOp::ArrayMake
            | PrimOp::ArrayLen
            | PrimOp::ArrayPush
            | PrimOp::ArrayConcat
            | PrimOp::AtomWrap(_)
            | PrimOp::AtomTag
            | PrimOp::AtomIs(_)
            | PrimOp::IsAnyAtom
            | PrimOp::RecordMake
            | PrimOp::MapMake
            | PrimOp::MapSet
            | PrimOp::MapRemove
            | PrimOp::MapLen
            | PrimOp::MapContains
            | PrimOp::MapKeys
            | PrimOp::MapValues
            | PrimOp::MapImage
            | PrimOp::SetMake
            | PrimOp::SetInsert
            | PrimOp::SetRemove
            | PrimOp::SetContains
            | PrimOp::SetLen
            | PrimOp::SetUnion
            | PrimOp::SetInter
            | PrimOp::SetDiff
            | PrimOp::BytesMake
            | PrimOp::BytesLen
            | PrimOp::BytesConcat
            | PrimOp::StrLen
            | PrimOp::StrByteLen
            | PrimOp::StrBytes
            | PrimOp::StrSlice
            | PrimOp::RangeMake { .. }
            | PrimOp::RangeMakeOpen
            | PrimOp::RangeContains
    )
}

pub(crate) fn for_each_dynamic_patch_val(module: &ZirModule, mut f: impl FnMut(ValueId)) {
    for plan in &module.patch_plans {
        if let Some(spec) = &plan.dynamic_delta {
            visit_dynamic_patch_vals(spec, &mut f);
        }
    }
    for plan in &module.splice_plans {
        if let Some(spec) = &plan.inner.dynamic_delta {
            visit_dynamic_patch_vals(spec, &mut f);
        }
    }
}

fn visit_dynamic_patch_vals(
    spec: &crate::patch_dynamic::DynamicPatchSpec,
    f: &mut impl FnMut(ValueId),
) {
    f(spec.delta_src);
    if let Some(v) = spec.base_version_edge {
        f(v);
    }
    if let Some(v) = spec.post_version_edge {
        f(v);
    }
}

/// Classifies all indirect `Apply` calls to resolved local lambdas as saturated
/// tail calls or disqualifying skip reasons.
pub(crate) fn classify_calls(
    module: &ZirModule,
    hierarchy: &RegionHierarchy,
    lambdas: &[LambdaInfo],
    val_flow: &[ValFlow],
    escaped: &[bool],
) -> (Vec<Option<ContifySkipReason>>, Vec<TailCallSite>) {
    if !module.ddg_ranks.is_empty() {
        return (
            vec![Some(ContifySkipReason::ScopeConflict); lambdas.len()],
            Vec::new(),
        );
    }
    let mut skip_reason = vec![None; lambdas.len()];
    for (i, &esc) in escaped.iter().enumerate() {
        if esc {
            skip_reason[i] = Some(ContifySkipReason::Escapes);
        }
    }
    let mut tail_calls = Vec::new();
    let mut call_counts = vec![0usize; lambdas.len()];

    for (rid, region) in module.regions.iter_enumerated() {
        let r_idx = rid_idx(rid);
        let region_is_tail = hierarchy.is_tail_region[r_idx];
        let region_tail_node = hierarchy.tail_node[r_idx];
        let caller = hierarchy.enclosing_callable[r_idx];

        for &nid in &region.nodes {
            if !matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Apply {
                    target: ApplyTarget::Indirect
                })
            ) {
                continue;
            }
            let inputs = module.node_inputs(nid).unwrap_or(&[]);
            let outputs = module.node_outputs(nid).unwrap_or(&[]);
            let Some(ValFlow::Lambda(t_idx)) = inputs.first().map(|&v| val_flow[v.index()]) else {
                continue;
            };
            let target = &lambdas[t_idx as usize];
            call_counts[t_idx as usize] += 1;

            let saturated = inputs.len().saturating_sub(1) == target.param_count as usize
                && outputs.len() == target.result_count as usize;
            if !saturated {
                skip_reason[t_idx as usize] = Some(ContifySkipReason::UnsaturatedCall);
                continue;
            }
            let Some(caller_id) = caller else {
                skip_reason[t_idx as usize] = Some(ContifySkipReason::NonTailCall);
                continue;
            };
            if !(region_is_tail && region_tail_node == Some(nid)) {
                skip_reason[t_idx as usize].get_or_insert(ContifySkipReason::NonTailCall);
                continue;
            }
            tail_calls.push(TailCallSite {
                apply_node: nid,
                region: rid,
                caller: caller_id,
                target: t_idx,
            });
        }
    }

    for (i, &cnt) in call_counts.iter().enumerate() {
        if cnt == 0 && skip_reason[i].is_none() {
            skip_reason[i] = Some(ContifySkipReason::Uncalled);
        }
    }
    (skip_reason, tail_calls)
}
