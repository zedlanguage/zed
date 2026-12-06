//! Strictly iterative `O((V + E) log V)` Knuth–Dijkstra superior-function
//! acyclic e-graph extraction (`R7-02a/cost-extract`, `[KnuthDijkstra]`).

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_hash::FastHashSet;

use super::super::core::EGraph;
use super::super::fold::TaintState;
use super::super::node::{EAcOp, EBinOp, EClassId, ENode, EUnaryOp};
use super::model::{
    CostModel, ExtractConfig, ExtractError, ExtractedDag, ExtractedId, ExtractedNode,
    cmp_enode_canonical, verify_extracted_dag_acyclic,
};

pub(crate) const UNSET_IDX: usize = usize::MAX;
const UNSET_U32: u32 = u32::MAX;

/// Canonical, deterministically sorted snapshot of admissible e-nodes for extraction.
pub(crate) struct ExtractSnapshot {
    pub(crate) root_dense: usize,
    pub(crate) root_is_secret: bool,
    pub(crate) live_classes: Vec<EClassId>,
    pub(crate) class_to_dense: Vec<u32>,
    pub(crate) class_node_ranges: Vec<(usize, usize)>,
    pub(crate) node_class: Vec<usize>,
    pub(crate) node_enode: Vec<ENode>,
    pub(crate) node_op_cost: Vec<u64>,
    pub(crate) node_unique_children: Vec<Vec<usize>>,
    pub(crate) waiters: Vec<Vec<usize>>,
}

/// Settled Knuth–Dijkstra optimal per-class selection and tree costs.
pub(crate) struct KnuthSolution {
    pub(crate) settled: Vec<bool>,
    pub(crate) best_cost: Vec<u64>,
    pub(crate) best_node: Vec<usize>,
}

/// Extracts a minimum-tree-cost strictly acyclic [`ExtractedDag`] for `root`
/// in `O((V + E) log V)` time using superior-function Knuth–Dijkstra.
pub fn extract_acyclic<M: CostModel>(
    eg: &EGraph,
    root: EClassId,
    model: &M,
    config: ExtractConfig,
) -> Result<ExtractedDag, ExtractError> {
    let snap = build_snapshot(eg, root, model, config)?;
    let sol = run_knuth_dijkstra(&snap, model);
    if !sol.settled[snap.root_dense] {
        return Err(ExtractError::NoAcyclicRepresentative {
            root: snap.live_classes[snap.root_dense],
        });
    }
    materialize_dag(&snap, &sol.best_node, model, config)
}

pub(crate) fn build_snapshot<M: CostModel>(
    eg: &EGraph,
    root: EClassId,
    model: &M,
    config: ExtractConfig,
) -> Result<ExtractSnapshot, ExtractError> {
    config.validate()?;
    if !eg.is_clean() {
        return Err(ExtractError::DirtyEGraph);
    }
    let total = eg.total_classes();
    if (root.0 as usize) >= total {
        return Err(ExtractError::InvalidRootClass {
            id: root,
            class_count: total,
        });
    }
    let uf = eg.uf_ref();
    let classes = eg.classes_ref();
    let canon_root = EClassId(uf.find_immutable(root.0));
    if classes[canon_root.0 as usize].nodes.is_empty() {
        return Err(ExtractError::EmptyClass { class: canon_root });
    }
    let taint = TaintState::build(eg);

    let mut live_classes = Vec::with_capacity(eg.num_classes());
    let mut class_to_dense = vec![UNSET_U32; total];
    for (raw, slot) in class_to_dense.iter_mut().enumerate() {
        let raw_u32 = u32::try_from(raw).unwrap_or(u32::MAX);
        if uf.find_immutable(raw_u32) == raw_u32 {
            let dense = u32::try_from(live_classes.len()).unwrap_or(u32::MAX);
            *slot = dense;
            live_classes.push(EClassId(raw_u32));
        }
    }
    let num_live = live_classes.len();
    let root_dense = class_to_dense[canon_root.0 as usize] as usize;
    let root_is_secret = classes[canon_root.0 as usize].secret;

    let mut class_node_ranges = Vec::with_capacity(num_live);
    let mut node_class = Vec::new();
    let mut node_enode = Vec::new();
    let mut node_op_cost = Vec::new();
    let mut node_unique_children = Vec::new();
    let mut waiters = vec![Vec::new(); num_live];
    let mut dedup: FastHashSet<ENode> = FastHashSet::default();

    for (c_idx, &cid) in live_classes.iter().enumerate() {
        let start = node_enode.len();
        let canon_list = collect_admissible_nodes(eg, cid, &taint, &mut dedup);
        for node in canon_list {
            let n_idx = node_enode.len();
            let uniq_children = unique_dense_children(&node, &class_to_dense);
            for &ch_d in &uniq_children {
                waiters[ch_d].push(n_idx);
            }
            node_class.push(c_idx);
            node_op_cost.push(model.op_cost(&node));
            node_enode.push(node);
            node_unique_children.push(uniq_children);
        }
        class_node_ranges.push((start, node_enode.len()));
    }

    Ok(ExtractSnapshot {
        root_dense,
        root_is_secret,
        live_classes,
        class_to_dense,
        class_node_ranges,
        node_class,
        node_enode,
        node_op_cost,
        node_unique_children,
        waiters,
    })
}

fn collect_admissible_nodes(
    eg: &EGraph,
    cid: EClassId,
    taint: &TaintState,
    dedup: &mut FastHashSet<ENode>,
) -> Vec<ENode> {
    let uf = eg.uf_ref();
    let data = &eg.classes_ref()[cid.0 as usize];
    let raw_nodes = &eg.raw_nodes;
    let class_wipe = taint.is_wipe(cid);
    let class_float = taint.is_float(cid);
    let class_float_valued = class_float
        && data.nodes.iter().any(|&nid| {
            let mut canon = raw_nodes[nid.0 as usize].clone();
            canon.canonicalize_with(|ch| EClassId(uf.find_immutable(ch.0)));
            is_float_valued_node(&canon, taint)
        });
    dedup.clear();
    let mut canon_list = Vec::with_capacity(data.nodes.len());
    for &nid in &data.nodes {
        let mut canon = raw_nodes[nid.0 as usize].clone();
        canon.canonicalize_with(|ch| EClassId(uf.find_immutable(ch.0)));
        if is_admissible_node(&canon, class_wipe, class_float, class_float_valued, taint)
            && dedup.insert(canon.clone())
        {
            canon_list.push(canon);
        }
    }
    canon_list.sort_by(cmp_enode_canonical);
    canon_list
}

fn is_float_valued_node(node: &ENode, taint: &TaintState) -> bool {
    match node {
        ENode::ConstF64(_) | ENode::ConstF32(_) => true,
        ENode::Unary(
            EUnaryOp::Neg
            | EUnaryOp::Abs
            | EUnaryOp::Exp
            | EUnaryOp::Log
            | EUnaryOp::Sin
            | EUnaryOp::Cos,
            a,
        ) => taint.is_float(*a),
        ENode::Binary(EBinOp::Sub | EBinOp::Div | EBinOp::Mod | EBinOp::Pow, a, b) => {
            taint.is_float(*a) || taint.is_float(*b)
        }
        ENode::AcMulti(EAcOp::Add | EAcOp::Mul | EAcOp::Min | EAcOp::Max, args) => {
            args.iter().any(|&c| taint.is_float(c))
        }
        ENode::CtSelect {
            then_val, else_val, ..
        } => taint.is_float(*then_val) || taint.is_float(*else_val),
        _ => false,
    }
}

fn unique_dense_children(node: &ENode, class_to_dense: &[u32]) -> Vec<usize> {
    let mut uniq = Vec::new();
    node.for_each_child(|ch| uniq.push(class_to_dense[ch.0 as usize] as usize));
    uniq.sort_unstable();
    uniq.dedup();
    uniq
}

fn is_admissible_node(
    node: &ENode,
    class_is_wipe: bool,
    class_is_float: bool,
    class_is_float_valued: bool,
    taint: &TaintState,
) -> bool {
    if class_is_wipe {
        let mut child_wipe = false;
        node.for_each_child(|ch| {
            if taint.is_wipe(ch) {
                child_wipe = true;
            }
        });
        if !node.is_wipe() && !child_wipe {
            return false;
        }
    }
    if class_is_float && matches!(node, ENode::ConstInt(_) | ENode::ConstRat(_)) {
        return false;
    }
    !(class_is_float_valued && matches!(node, ENode::ConstBool(_)))
}

pub(crate) fn run_knuth_dijkstra<M: CostModel>(snap: &ExtractSnapshot, model: &M) -> KnuthSolution {
    let num_live = snap.live_classes.len();
    let num_nodes = snap.node_enode.len();
    let mut settled = vec![false; num_live];
    let mut best_cost = vec![u64::MAX; num_live];
    let mut best_node = vec![UNSET_IDX; num_live];
    let mut remaining: Vec<usize> = snap.node_unique_children.iter().map(Vec::len).collect();
    let mut heap: BinaryHeap<Reverse<(u64, usize)>> = BinaryHeap::new();
    let mut child_costs: Vec<u64> = Vec::new();

    for n_idx in 0..num_nodes {
        if remaining[n_idx] == 0 {
            let c = snap.node_class[n_idx];
            let cost = model.node_cost(&snap.node_enode[n_idx], &[]);
            if cost < best_cost[c] || (cost == best_cost[c] && n_idx < best_node[c]) {
                best_cost[c] = cost;
                best_node[c] = n_idx;
                heap.push(Reverse((cost, n_idx)));
            }
        }
    }

    while let Some(Reverse((cost, n_idx))) = heap.pop() {
        let c = snap.node_class[n_idx];
        if settled[c] || cost != best_cost[c] || n_idx != best_node[c] {
            continue;
        }
        settled[c] = true;
        for &parent_n in &snap.waiters[c] {
            remaining[parent_n] -= 1;
            if remaining[parent_n] == 0 {
                let pc = snap.node_class[parent_n];
                if settled[pc] {
                    continue;
                }
                child_costs.clear();
                snap.node_enode[parent_n].for_each_child(|ch| {
                    let ch_d = snap.class_to_dense[ch.0 as usize] as usize;
                    child_costs.push(best_cost[ch_d]);
                });
                let p_cost = model.node_cost(&snap.node_enode[parent_n], &child_costs);
                if p_cost < best_cost[pc] || (p_cost == best_cost[pc] && parent_n < best_node[pc]) {
                    best_cost[pc] = p_cost;
                    best_node[pc] = parent_n;
                    heap.push(Reverse((p_cost, parent_n)));
                }
            }
        }
    }

    KnuthSolution {
        settled,
        best_cost,
        best_node,
    }
}

pub(crate) fn materialize_dag<M: CostModel>(
    snap: &ExtractSnapshot,
    selected_node: &[usize],
    model: &M,
    config: ExtractConfig,
) -> Result<ExtractedDag, ExtractError> {
    let num_live = snap.live_classes.len();
    let mut class_to_ext: Vec<Option<ExtractedId>> = vec![None; num_live];
    let mut ext_tree_cost: Vec<u64> = Vec::new();
    let mut nodes: Vec<ExtractedNode> = Vec::new();
    let mut source_classes: Vec<EClassId> = Vec::new();
    let mut total_dag_cost = 0u64;
    let mut contains_wipe = false;
    let mut stack: Vec<(usize, bool)> = vec![(snap.root_dense, false)];
    let mut children = Vec::new();
    let mut child_costs = Vec::new();

    while let Some((c_idx, ready)) = stack.pop() {
        if class_to_ext[c_idx].is_some() {
            continue;
        }
        let n_idx = selected_node[c_idx];
        if !ready {
            stack.push((c_idx, true));
            children.clear();
            snap.node_enode[n_idx].for_each_child(|ch| {
                children.push(snap.class_to_dense[ch.0 as usize] as usize);
            });
            for &ch_d in children.iter().rev() {
                if class_to_ext[ch_d].is_none() {
                    stack.push((ch_d, false));
                }
            }
            continue;
        }
        if nodes.len() >= config.max_nodes {
            return Err(ExtractError::NodeLimitExceeded {
                limit: config.max_nodes,
            });
        }
        let ext_node = map_enode(&snap.node_enode[n_idx], &snap.class_to_dense, &class_to_ext);
        child_costs.clear();
        ext_node.for_each_child(|cid| child_costs.push(ext_tree_cost[cid.0 as usize]));
        let t_cost = model.node_cost(&snap.node_enode[n_idx], &child_costs);
        contains_wipe |= ext_node.is_wipe();
        total_dag_cost = total_dag_cost.saturating_add(snap.node_op_cost[n_idx]);
        let ext_id = ExtractedId(u32::try_from(nodes.len()).unwrap_or(u32::MAX));
        nodes.push(ext_node);
        ext_tree_cost.push(t_cost);
        source_classes.push(snap.live_classes[c_idx]);
        class_to_ext[c_idx] = Some(ext_id);
    }

    let root = class_to_ext[snap.root_dense].unwrap_or(ExtractedId(0));
    let total_tree_cost = ext_tree_cost[root.0 as usize];
    let dag = ExtractedDag {
        nodes,
        source_classes,
        root,
        total_tree_cost,
        total_dag_cost,
        root_is_secret: snap.root_is_secret,
        contains_wipe,
    };
    verify_extracted_dag_acyclic(&dag)?;
    Ok(dag)
}

fn map_enode(
    node: &ENode,
    class_to_dense: &[u32],
    class_to_ext: &[Option<ExtractedId>],
) -> ExtractedNode {
    let resolve = |ch: EClassId| -> ExtractedId {
        let d = class_to_dense[ch.0 as usize] as usize;
        class_to_ext[d].unwrap_or(ExtractedId(0))
    };
    match node {
        ENode::Var(v) => ExtractedNode::Var(*v),
        ENode::ConstInt(n) => ExtractedNode::ConstInt(n.clone()),
        ENode::ConstRat(r) => ExtractedNode::ConstRat(r.clone()),
        ENode::ConstF64(f) => ExtractedNode::ConstF64(*f),
        ENode::ConstF32(f) => ExtractedNode::ConstF32(*f),
        ENode::ConstBool(b) => ExtractedNode::ConstBool(*b),
        ENode::Unary(op, a) => ExtractedNode::Unary(*op, resolve(*a)),
        ENode::Binary(op, a, b) => ExtractedNode::Binary(*op, resolve(*a), resolve(*b)),
        ENode::AcMulti(op, args) => {
            ExtractedNode::AcMulti(*op, args.iter().map(|&c| resolve(c)).collect())
        }
        ENode::CtSelect {
            cond,
            then_val,
            else_val,
        } => ExtractedNode::CtSelect {
            cond: resolve(*cond),
            then_val: resolve(*then_val),
            else_val: resolve(*else_val),
        },
        ENode::Op { tag, args } => ExtractedNode::Op {
            tag: *tag,
            args: args.iter().map(|&c| resolve(c)).collect(),
        },
    }
}
