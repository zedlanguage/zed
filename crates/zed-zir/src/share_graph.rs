//! Structural region-tree, multi-level lambda nesting, and call-graph SCC
//! metadata shared by [`crate::share_analyze`] and [`crate::share_verify`].

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};

use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::share::ShareRoots;

/// Sentinel slot recorded for uncaptured outer-region references crossing a boundary.
pub(crate) const OUTER_REF_SLOT: u32 = u32::MAX;

/// Dense top-down record for one [`NodeKind::Lambda`] in the module's region forest.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LambdaInfo {
    /// Node defining this closure.
    pub(crate) node: NodeId,
    /// Closure output value (`node_outputs(node)[0]`), if present.
    pub(crate) val: Option<ValueId>,
    /// Immediately enclosing lambda index (`None` if top-level).
    pub(crate) parent: Option<u32>,
    /// 1-based lambda nesting depth (`parent.depth + 1`, or `1` if top-level).
    pub(crate) depth: u32,
}

/// Precomputed `O(V + E)` structural metadata over regions, nested lambdas,
/// functions, and call SCCs.
pub(crate) struct RegionShareMeta {
    pub(crate) nearest_par_boundary: Vec<Option<RegionId>>,
    pub(crate) parent_par_boundary: Vec<Option<RegionId>>,
    pub(crate) par_boundary_owner: Vec<Option<(RegionId, NodeId)>>,
    pub(crate) region_lambda: Vec<Option<u32>>,
    pub(crate) lambda_depth: Vec<u32>,
    pub(crate) lambdas: Vec<LambdaInfo>,
    pub(crate) enclosing_else: Vec<Option<NodeId>>,
    pub(crate) region_parallel: Vec<bool>,
    pub(crate) func_is_parallel_entry: Vec<bool>,
    pub(crate) func_parallel: Vec<bool>,
    pub(crate) func_scc: Vec<u32>,
    pub(crate) call_scc_order: Vec<Vec<FuncId>>,
}

impl RegionShareMeta {
    /// Returns `(lam_idx, delta)` when referencing `val` inside `use_region` crosses
    /// `delta >= 1` enclosing lambdas relative to `val`'s defining region.
    #[inline]
    pub(crate) fn crossed_lambda_span(
        &self,
        module: &ZirModule,
        use_region: RegionId,
        val: ValueId,
    ) -> Option<(u32, u32)> {
        let lam_idx = self
            .region_lambda
            .get(use_region.index())
            .copied()
            .flatten()?;
        let def = module.values.get(val)?;
        let d_use = self.lambda_depth[use_region.index()];
        let d_def = self
            .lambda_depth
            .get(def.region.index())
            .copied()
            .unwrap_or(0);
        (d_use > d_def).then(|| (lam_idx, d_use - d_def))
    }

    /// Computes in one `O(L)` top-down pass the deepest shared enclosing lambda
    /// `(depth, node, val)` for every lambda index `0..L`.
    pub(crate) fn compute_deepest_shared_lambdas(
        &self,
        is_shared: impl Fn(ValueId) -> bool,
    ) -> Vec<Option<(u32, NodeId, ValueId)>> {
        let mut deepest: Vec<Option<(u32, NodeId, ValueId)>> = vec![None; self.lambdas.len()];
        for (idx, info) in self.lambdas.iter().enumerate() {
            let parent_best = info
                .parent
                .and_then(|p| deepest.get(p as usize).copied().flatten());
            deepest[idx] = match info.val {
                Some(lv) if is_shared(lv) => Some((info.depth, info.node, lv)),
                _ => parent_best,
            };
        }
        deepest
    }

    /// Returns `(lam_nid, lam_val)` of the deepest `MaybeShared` enclosing lambda
    /// crossed when referencing `val` inside `use_region`, in `O(1)` time.
    #[inline]
    pub(crate) fn deepest_shared_crossed_lambda(
        &self,
        module: &ZirModule,
        deepest_shared: &[Option<(u32, NodeId, ValueId)>],
        use_region: RegionId,
        val: ValueId,
    ) -> Option<(NodeId, ValueId)> {
        let lam_idx = self
            .region_lambda
            .get(use_region.index())
            .copied()
            .flatten()?;
        let (shared_depth, lam_nid, lam_val) =
            deepest_shared.get(lam_idx as usize).copied().flatten()?;
        let def = module.values.get(val)?;
        let d_def = self
            .lambda_depth
            .get(def.region.index())
            .copied()
            .unwrap_or(0);
        (shared_depth > d_def).then_some((lam_nid, lam_val))
    }
}

#[derive(Clone, Copy)]
struct ChildRegionEdge {
    child: RegionId,
    lam_owner: Option<NodeId>,
    else_owner: Option<NodeId>,
    par_bool_owner: Option<NodeId>,
    is_par_edge: bool,
}

struct RegionForest {
    children: Vec<Vec<ChildRegionEdge>>,
    has_parent: Vec<bool>,
    is_par_boundary: Vec<bool>,
    func_is_parallel_entry: Vec<bool>,
    region_owner_func: Vec<Option<FuncId>>,
}

/// Computes region nesting, nested lambda chains, parallel scope boundaries,
/// enclosing else-handles, and bottom-up Tarjan call-graph SCCs in `O(V + E)` time.
pub(crate) fn build_region_share_meta(module: &ZirModule, roots: &ShareRoots) -> RegionShareMeta {
    let forest = collect_region_forest(module, roots);
    let walk = walk_region_forest(module, &forest);
    let (func_parallel, func_scc, call_scc_order) = compute_call_graph_sccs(
        module,
        roots,
        &walk.region_parallel,
        &walk.region_func,
        &forest.func_is_parallel_entry,
    );
    RegionShareMeta {
        nearest_par_boundary: walk.nearest_par_boundary,
        parent_par_boundary: walk.parent_par_boundary,
        par_boundary_owner: walk.par_boundary_owner,
        region_lambda: walk.region_lambda,
        lambda_depth: walk.lambda_depth,
        lambdas: walk.lambdas,
        enclosing_else: walk.enclosing_else,
        region_parallel: walk.region_parallel,
        func_is_parallel_entry: forest.func_is_parallel_entry,
        func_parallel,
        func_scc,
        call_scc_order,
    }
}

fn collect_region_forest(module: &ZirModule, roots: &ShareRoots) -> RegionForest {
    let r_count = module.regions.len();
    let f_count = module.funcs.len();
    let mut children: Vec<Vec<ChildRegionEdge>> = vec![Vec::new(); r_count];
    let mut has_parent = vec![false; r_count];
    let mut is_par_boundary = vec![false; r_count];
    for &r in &roots.parallel_regions {
        if r.index() < r_count {
            is_par_boundary[r.index()] = true;
        }
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        let p_idx = node.region.index();
        if p_idx < r_count {
            collect_node_child_regions(
                module,
                nid,
                node.kind,
                roots.parallel_nodes.contains(&nid),
                &mut children[p_idx],
                &mut has_parent,
                &mut is_par_boundary,
            );
        }
    }
    let mut func_is_parallel_entry = vec![false; f_count];
    let mut region_owner_func: Vec<Option<FuncId>> = vec![None; r_count];
    for (fid, func) in module.funcs.iter_enumerated() {
        if func.body.index() < r_count {
            region_owner_func[func.body.index()] = Some(fid);
        }
        if roots.parallel_funcs.contains(&fid) || (roots.exported_may_run_parallel && func.exported)
        {
            func_is_parallel_entry[fid.index()] = true;
            if func.body.index() < r_count {
                is_par_boundary[func.body.index()] = true;
            }
        }
    }
    RegionForest {
        children,
        has_parent,
        is_par_boundary,
        func_is_parallel_entry,
        region_owner_func,
    }
}

fn collect_node_child_regions(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    par_node: bool,
    out: &mut Vec<ChildRegionEdge>,
    has_parent: &mut [bool],
    is_par_boundary: &mut [bool],
) {
    let mut add = |child: RegionId,
                   lam_owner: Option<NodeId>,
                   else_owner: Option<NodeId>,
                   par_bool_owner: Option<NodeId>,
                   is_par_edge: bool| {
        if child.index() < has_parent.len() {
            has_parent[child.index()] = true;
            if is_par_edge {
                is_par_boundary[child.index()] = true;
            }
            out.push(ChildRegionEdge {
                child,
                lam_owner,
                else_owner,
                par_bool_owner,
                is_par_edge,
            });
        }
    };
    match kind {
        NodeKind::Lambda { body, .. } => add(body, Some(nid), None, None, par_node),
        NodeKind::Gamma { branches } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                add(br, None, None, None, par_node);
            }
        }
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } => {
            let par_edge = !full_scan || par_node;
            for &br in module.par_bool_branches(branches).unwrap_or(&[]) {
                add(br, None, None, par_edge.then_some(nid), par_edge);
            }
        }
        NodeKind::ParFork {
            fork_mode,
            branches,
            ..
        }
        | NodeKind::DagSchedule {
            fork_mode,
            chunks: branches,
            ..
        } => {
            let par_edge = fork_mode.is_parallel() || par_node;
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                add(br, None, None, par_edge.then_some(nid), par_edge);
            }
        }
        NodeKind::Theta { body } => add(body, None, None, None, par_node),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let has_handlers =
                !module.else_arms(arms).unwrap_or(&[]).is_empty() || default_arm.is_some();
            add(body, None, has_handlers.then_some(nid), None, par_node);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                add(arm.handler, None, None, None, par_node);
            }
            if let Some(def) = default_arm {
                add(def, None, None, None, par_node);
            }
        }
        _ => {}
    }
}

struct WalkResult {
    nearest_par_boundary: Vec<Option<RegionId>>,
    parent_par_boundary: Vec<Option<RegionId>>,
    par_boundary_owner: Vec<Option<(RegionId, NodeId)>>,
    region_lambda: Vec<Option<u32>>,
    lambda_depth: Vec<u32>,
    lambdas: Vec<LambdaInfo>,
    enclosing_else: Vec<Option<NodeId>>,
    region_parallel: Vec<bool>,
    region_func: Vec<Option<FuncId>>,
}

fn walk_region_forest(module: &ZirModule, forest: &RegionForest) -> WalkResult {
    let r_count = module.regions.len();
    let mut nearest_par_boundary: Vec<Option<RegionId>> = vec![None; r_count];
    let mut parent_par_boundary: Vec<Option<RegionId>> = vec![None; r_count];
    let mut par_boundary_owner: Vec<Option<(RegionId, NodeId)>> = vec![None; r_count];
    let mut region_lambda: Vec<Option<u32>> = vec![None; r_count];
    let mut lambda_depth = vec![0u32; r_count];
    let mut lambdas: Vec<LambdaInfo> = Vec::new();
    let mut enclosing_else: Vec<Option<NodeId>> = vec![None; r_count];
    let mut region_parallel = vec![false; r_count];
    let mut region_func: Vec<Option<FuncId>> = vec![None; r_count];
    let mut stack: Vec<RegionId> = Vec::with_capacity(r_count);

    for r_idx in 0..r_count {
        if !forest.has_parent[r_idx] {
            let rid = RegionId(u32::try_from(r_idx).unwrap_or(u32::MAX));
            if forest.is_par_boundary[r_idx] {
                nearest_par_boundary[r_idx] = Some(rid);
                region_parallel[r_idx] = true;
            }
            region_func[r_idx] = forest.region_owner_func[r_idx];
            stack.push(rid);
        }
    }
    while let Some(rid) = stack.pop() {
        let p_idx = rid.index();
        for &edge in &forest.children[p_idx] {
            let c_idx = edge.child.index();
            if c_idx >= r_count {
                continue;
            }
            let boundary = if forest.is_par_boundary[c_idx] || edge.is_par_edge {
                parent_par_boundary[c_idx] = nearest_par_boundary[p_idx];
                if let Some(pb_nid) = edge.par_bool_owner {
                    par_boundary_owner[c_idx] = Some((rid, pb_nid));
                }
                Some(edge.child)
            } else {
                nearest_par_boundary[p_idx]
            };
            nearest_par_boundary[c_idx] = boundary;
            region_parallel[c_idx] = region_parallel[p_idx] || boundary.is_some();
            if let Some(lam_nid) = edge.lam_owner {
                let id = u32::try_from(lambdas.len()).unwrap_or(u32::MAX);
                let depth = lambda_depth[p_idx] + 1;
                let val = module
                    .node_outputs(lam_nid)
                    .and_then(|o| o.first())
                    .copied();
                lambdas.push(LambdaInfo {
                    node: lam_nid,
                    val,
                    parent: region_lambda[p_idx],
                    depth,
                });
                region_lambda[c_idx] = Some(id);
                lambda_depth[c_idx] = depth;
            } else {
                region_lambda[c_idx] = region_lambda[p_idx];
                lambda_depth[c_idx] = lambda_depth[p_idx];
            }
            enclosing_else[c_idx] = edge.else_owner.or(enclosing_else[p_idx]);
            region_func[c_idx] = region_func[p_idx];
            stack.push(edge.child);
        }
    }
    WalkResult {
        nearest_par_boundary,
        parent_par_boundary,
        par_boundary_owner,
        region_lambda,
        lambda_depth,
        lambdas,
        enclosing_else,
        region_parallel,
        region_func,
    }
}

fn compute_call_graph_sccs(
    module: &ZirModule,
    roots: &ShareRoots,
    region_parallel: &[bool],
    region_func: &[Option<FuncId>],
    func_is_parallel_entry: &[bool],
) -> (Vec<bool>, Vec<u32>, Vec<Vec<FuncId>>) {
    let f_count = module.funcs.len();
    let r_count = module.regions.len();
    let mut cg_builder = DiGraphBuilder::with_nodes(f_count);
    let mut func_parallel = func_is_parallel_entry.to_vec();

    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } = node.kind
        {
            let r_idx = node.region.index();
            if r_idx < r_count
                && let Some(caller) = region_func[r_idx]
            {
                cg_builder.add_edge(DsNodeId(caller.0), DsNodeId(callee.0));
            }
            if r_idx < r_count
                && (region_parallel[r_idx] || roots.parallel_nodes.contains(&nid))
                && callee.index() < f_count
            {
                func_parallel[callee.index()] = true;
            }
        }
    }
    let call_graph = cg_builder.build();
    let scc = tarjan_scc(&call_graph);
    let call_scc_order: Vec<Vec<FuncId>> = scc
        .components
        .iter()
        .map(|comp| comp.iter().map(|n| FuncId(n.0)).collect())
        .collect();

    let mut f_stack: Vec<usize> = func_parallel
        .iter()
        .enumerate()
        .filter_map(|(i, &p)| p.then_some(i))
        .collect();
    while let Some(u) = f_stack.pop() {
        for &v in call_graph.successors(DsNodeId(u32::try_from(u).unwrap_or(u32::MAX))) {
            if !func_parallel[v.index()] {
                func_parallel[v.index()] = true;
                f_stack.push(v.index());
            }
        }
    }
    (func_parallel, scc.component_of, call_scc_order)
}

/// Returns `true` when referencing `val` inside `use_region` crosses into a parallel
/// boundary distinct from `val`'s defining boundary.
#[inline]
pub(crate) fn crosses_parallel_boundary(
    module: &ZirModule,
    meta: &RegionShareMeta,
    use_region: RegionId,
    val: ValueId,
) -> bool {
    let Some(use_par) = meta
        .nearest_par_boundary
        .get(use_region.index())
        .copied()
        .flatten()
    else {
        return false;
    };
    let Some(def) = module.values.get(val) else {
        return false;
    };
    meta.nearest_par_boundary
        .get(def.region.index())
        .copied()
        .flatten()
        != Some(use_par)
}
