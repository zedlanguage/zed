//! Framed BLAKE3 content-addressed canonical hashing for e-graphs
//! (`R7-02a/egraph-core`, domain tag `"zed.opt.egraph.v1"`).
//!
//! Digests never include raw [`EClassId`] or [`super::node::ENodeId`] arena indices, ensuring
//! exact alpha-invariance and insertion/merge-order invariance. Strictly iterative
//! Tarjan SCC condensation visits strongly connected components in reverse
//! topological order (children before parents): trivial acyclic SCCs receive an
//! exact single-pass Merkle digest, while each cyclic SCC runs bounded synchronous
//! Weisfeiler-Lehman refinement using already-finalized child SCC digests so
//! acyclic ancestors at any depth above a cycle remain collision-free.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Hasher};
use zed_num::Int;

use super::analysis::{ConstLattice, EClassData};
use super::core::EGraph;
use super::node::{EClassId, EGraphError, ENode};

/// Framed BLAKE3 domain separation tag for canonical e-graph digests.
pub const EGRAPH_HASH_DOMAIN: &str = "zed.opt.egraph.v1";

const TAG_NODE: u8 = 0x10;
const TAG_CLASS: u8 = 0x20;
const TAG_CYCLIC_SEED: u8 = 0x21;
const TAG_GRAPH: u8 = 0x30;
const UNASSIGNED: u32 = u32::MAX;
const CYCLIC_WL_ROUNDS: usize = 3;

/// Insertion-order-invariant canonical BLAKE3 digests for an [`EGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalDigests {
    root_to_dense: Vec<u32>,
    class_digests: Vec<Digest>,
    graph_digest: Digest,
}

impl CanonicalDigests {
    /// Returns the canonical BLAKE3 digest of `id`'s live equivalence class,
    /// failing closed with [`EGraphError::InvalidClassId`] if `id` is out of
    /// bounds or does not correspond to a class present when this snapshot was built.
    pub fn class_digest(&self, egraph: &EGraph, id: EClassId) -> Result<Digest, EGraphError> {
        let root = egraph.find_immutable(id)?;
        let Some(&dense) = self.root_to_dense.get(root.0 as usize) else {
            return Err(EGraphError::InvalidClassId {
                id,
                class_count: self.root_to_dense.len(),
            });
        };
        self.class_digests
            .get(dense as usize)
            .copied()
            .ok_or(EGraphError::InvalidClassId {
                id,
                class_count: self.root_to_dense.len(),
            })
    }

    /// Returns the whole-graph canonical BLAKE3 digest.
    #[must_use]
    pub const fn graph_digest(&self) -> Digest {
        self.graph_digest
    }

    /// Returns the number of live canonical e-classes hashed.
    #[must_use]
    pub fn live_class_count(&self) -> usize {
        self.class_digests.len()
    }
}

struct ChildGraph {
    root_to_dense: Vec<u32>,
    dense_roots: Vec<EClassId>,
    has_self_loop: Vec<bool>,
    child_head: Vec<u32>,
    child_to: Vec<u32>,
    child_next: Vec<u32>,
}

struct TarjanFrame {
    node: usize,
    edge: u32,
}

struct TarjanState {
    index: Vec<u32>,
    lowlink: Vec<u32>,
    on_stack: Vec<bool>,
    tarjan_stack: Vec<usize>,
    call_stack: Vec<TarjanFrame>,
    scc_buf: Vec<usize>,
    next_index: u32,
}

/// Computes canonical framed BLAKE3 digests for all live e-classes and the
/// whole e-graph strictly iteratively in `O((V + E) log V)` time via Tarjan
/// SCC condensation.
#[must_use]
pub fn compute_canonical_digests(egraph: &EGraph) -> CanonicalDigests {
    let graph = build_child_graph(egraph);
    let k = graph.dense_roots.len();
    let mut digests = vec![Digest::ZERO; k];
    let mut node_scratch = Vec::new();
    let mut child_scratch = Vec::new();

    hash_by_tarjan_sccs(
        egraph,
        &graph,
        &mut digests,
        &mut node_scratch,
        &mut child_scratch,
    );

    let mut sorted_all = digests.clone();
    sorted_all.sort_unstable();
    let mut gh = Hasher::with_domain(EGRAPH_HASH_DOMAIN);
    gh.write_tag(TAG_GRAPH);
    gh.write_slice(&sorted_all, |h, d| h.write_digest(*d));
    let graph_digest = gh.finish();

    CanonicalDigests {
        root_to_dense: graph.root_to_dense,
        class_digests: digests,
        graph_digest,
    }
}

fn build_child_graph(egraph: &EGraph) -> ChildGraph {
    let uf = egraph.uf_ref();
    let classes = egraph.classes_ref();
    let canon_nodes = egraph.canon_nodes_ref();
    let total = classes.len();

    let mut root_to_dense = vec![UNASSIGNED; total];
    let mut dense_roots = Vec::with_capacity(egraph.num_classes());
    for (raw, slot) in root_to_dense.iter_mut().enumerate() {
        let raw_u32 = u32::try_from(raw).unwrap_or(u32::MAX);
        if uf.find_immutable(raw_u32) == raw_u32 {
            let dense = u32::try_from(dense_roots.len()).unwrap_or(u32::MAX);
            *slot = dense;
            dense_roots.push(EClassId(raw_u32));
        }
    }

    let k = dense_roots.len();
    let mut has_self_loop = vec![false; k];
    let mut child_head = vec![UNASSIGNED; k];
    let mut child_to = Vec::with_capacity(k);
    let mut child_next = Vec::with_capacity(k);
    let mut seen_mark = vec![0u32; k];
    let mut stamp = 0u32;

    for (u_idx, &root) in dense_roots.iter().enumerate() {
        stamp = stamp.wrapping_add(1);
        for &nid in &classes[root.0 as usize].nodes {
            canon_nodes[nid.0 as usize].for_each_child(|child| {
                let c_root = uf.find_immutable(child.0);
                let v = root_to_dense[c_root as usize];
                let v_idx = v as usize;
                if v_idx == u_idx {
                    has_self_loop[u_idx] = true;
                } else if seen_mark[v_idx] != stamp {
                    seen_mark[v_idx] = stamp;
                    let edge_idx = u32::try_from(child_to.len()).unwrap_or(u32::MAX);
                    child_to.push(v);
                    child_next.push(child_head[u_idx]);
                    child_head[u_idx] = edge_idx;
                }
            });
        }
    }

    ChildGraph {
        root_to_dense,
        dense_roots,
        has_self_loop,
        child_head,
        child_to,
        child_next,
    }
}

fn hash_by_tarjan_sccs(
    egraph: &EGraph,
    graph: &ChildGraph,
    digests: &mut [Digest],
    node_scratch: &mut Vec<Digest>,
    child_scratch: &mut Vec<Digest>,
) {
    let k = graph.dense_roots.len();
    let mut state = TarjanState {
        index: vec![UNASSIGNED; k],
        lowlink: vec![UNASSIGNED; k],
        on_stack: vec![false; k],
        tarjan_stack: Vec::with_capacity(k),
        call_stack: Vec::new(),
        scc_buf: Vec::new(),
        next_index: 0,
    };

    for start in 0..k {
        if state.index[start] != UNASSIGNED {
            continue;
        }
        push_tarjan_vertex(&mut state, graph, start);
        while let Some(frame) = state.call_stack.last_mut() {
            let u = frame.node;
            if frame.edge != UNASSIGNED {
                let edge_idx = frame.edge as usize;
                frame.edge = graph.child_next[edge_idx];
                let v = graph.child_to[edge_idx] as usize;
                if state.index[v] == UNASSIGNED {
                    push_tarjan_vertex(&mut state, graph, v);
                } else if state.on_stack[v] {
                    state.lowlink[u] = state.lowlink[u].min(state.index[v]);
                }
            } else {
                state.call_stack.pop();
                if let Some(parent) = state.call_stack.last() {
                    let p = parent.node;
                    state.lowlink[p] = state.lowlink[p].min(state.lowlink[u]);
                }
                if state.lowlink[u] == state.index[u] {
                    pop_and_hash_scc(
                        &mut state,
                        egraph,
                        graph,
                        u,
                        digests,
                        node_scratch,
                        child_scratch,
                    );
                }
            }
        }
    }
}

fn push_tarjan_vertex(state: &mut TarjanState, graph: &ChildGraph, v: usize) {
    let idx = state.next_index;
    state.next_index += 1;
    state.index[v] = idx;
    state.lowlink[v] = idx;
    state.on_stack[v] = true;
    state.tarjan_stack.push(v);
    state.call_stack.push(TarjanFrame {
        node: v,
        edge: graph.child_head[v],
    });
}

fn pop_and_hash_scc(
    state: &mut TarjanState,
    egraph: &EGraph,
    graph: &ChildGraph,
    root_u: usize,
    digests: &mut [Digest],
    node_scratch: &mut Vec<Digest>,
    child_scratch: &mut Vec<Digest>,
) {
    state.scc_buf.clear();
    while let Some(w) = state.tarjan_stack.pop() {
        state.on_stack[w] = false;
        state.scc_buf.push(w);
        if w == root_u {
            break;
        }
    }
    if state.scc_buf.len() == 1 && !graph.has_self_loop[root_u] {
        digests[root_u] = hash_class(
            egraph,
            &graph.root_to_dense,
            digests,
            graph.dense_roots[root_u],
            node_scratch,
            child_scratch,
        );
        return;
    }
    for &u in &state.scc_buf {
        digests[u] = hash_cyclic_seed(egraph, graph.dense_roots[u], node_scratch);
    }
    let mut next_vals = vec![Digest::ZERO; state.scc_buf.len()];
    for _ in 0..CYCLIC_WL_ROUNDS {
        for (slot, &u) in state.scc_buf.iter().enumerate() {
            next_vals[slot] = hash_class(
                egraph,
                &graph.root_to_dense,
                digests,
                graph.dense_roots[u],
                node_scratch,
                child_scratch,
            );
        }
        for (slot, &u) in state.scc_buf.iter().enumerate() {
            digests[u] = next_vals[slot];
        }
    }
}

fn hash_cyclic_seed(egraph: &EGraph, root: EClassId, node_scratch: &mut Vec<Digest>) -> Digest {
    let data = &egraph.classes_ref()[root.0 as usize];
    let canon_nodes = egraph.canon_nodes_ref();
    node_scratch.clear();
    for &nid in &data.nodes {
        let mut h = Hasher::with_domain(EGRAPH_HASH_DOMAIN);
        h.write_tag(TAG_CYCLIC_SEED);
        hash_node_local(&mut h, &canon_nodes[nid.0 as usize]);
        node_scratch.push(h.finish());
    }
    node_scratch.sort_unstable();
    node_scratch.dedup();
    finalize_class_hash(TAG_CYCLIC_SEED, data, node_scratch)
}

fn hash_class(
    egraph: &EGraph,
    root_to_dense: &[u32],
    digests: &[Digest],
    root: EClassId,
    node_scratch: &mut Vec<Digest>,
    child_scratch: &mut Vec<Digest>,
) -> Digest {
    let uf = egraph.uf_ref();
    let data = &egraph.classes_ref()[root.0 as usize];
    let canon_nodes = egraph.canon_nodes_ref();
    node_scratch.clear();
    for &nid in &data.nodes {
        let node = &canon_nodes[nid.0 as usize];
        let mut h = Hasher::with_domain(EGRAPH_HASH_DOMAIN);
        h.write_tag(TAG_NODE);
        hash_node_local(&mut h, node);
        child_scratch.clear();
        node.for_each_child(|child| {
            let c_root = uf.find_immutable(child.0);
            let dense = root_to_dense[c_root as usize] as usize;
            child_scratch.push(digests[dense]);
        });
        if matches!(node, ENode::AcMulti(_, _)) {
            child_scratch.sort_unstable();
        }
        h.write_slice(child_scratch, |inner, d| inner.write_digest(*d));
        node_scratch.push(h.finish());
    }
    node_scratch.sort_unstable();
    node_scratch.dedup();
    finalize_class_hash(TAG_CLASS, data, node_scratch)
}

fn finalize_class_hash(tag: u8, data: &EClassData, node_digests: &[Digest]) -> Digest {
    let mut h = Hasher::with_domain(EGRAPH_HASH_DOMAIN);
    h.write_tag(tag);
    h.write_bool(data.secret);
    h.write_bool(data.has_wipe);
    hash_const_lattice(&mut h, &data.const_val);
    h.write_slice(node_digests, |inner, d| inner.write_digest(*d));
    h.finish()
}

fn hash_node_local(h: &mut Hasher, node: &ENode) {
    h.write_variant(node.tag(), |inner| match node {
        ENode::ConstInt(v) => hash_int_canon(inner, v),
        ENode::ConstRat(r) => {
            hash_int_canon(inner, r.num_ref());
            hash_int_canon(inner, r.den_ref());
        }
        ENode::ConstF64(f) => inner.write_u64(f.to_bits()),
        ENode::ConstF32(f) => inner.write_u32(f.to_bits()),
        ENode::ConstBool(b) => inner.write_bool(*b),
        ENode::Var(idx) => inner.write_u32(*idx),
        ENode::Unary(op, _) => inner.write_u8(op.tag()),
        ENode::Binary(op, _, _) => inner.write_u8(op.tag()),
        ENode::AcMulti(op, args) => {
            inner.write_u8(op.tag());
            inner.write_u64(u64::try_from(args.len()).unwrap_or(u64::MAX));
        }
        ENode::CtSelect { .. } => inner.write_u8(3),
        ENode::Op { tag, args } => {
            inner.write_u32(*tag);
            inner.write_u64(u64::try_from(args.len()).unwrap_or(u64::MAX));
        }
    });
}

fn hash_const_lattice(h: &mut Hasher, value: &ConstLattice) {
    h.write_variant(value.tag(), |inner| match value {
        ConstLattice::Unknown | ConstLattice::Conflict => {}
        ConstLattice::Int(v) => hash_int_canon(inner, v),
        ConstLattice::Rat(r) => {
            hash_int_canon(inner, r.num_ref());
            hash_int_canon(inner, r.den_ref());
        }
        ConstLattice::F64(f) => inner.write_u64(f.to_bits()),
        ConstLattice::F32(f) => inner.write_u32(f.to_bits()),
        ConstLattice::Bool(b) => inner.write_bool(*b),
    });
}

fn hash_int_canon(h: &mut Hasher, value: &Int) {
    if let Some(small) = value.as_small() {
        h.write_tag(0);
        h.write_i64(small);
    } else {
        h.write_tag(1);
        h.write_str(&value.to_string());
    }
}
