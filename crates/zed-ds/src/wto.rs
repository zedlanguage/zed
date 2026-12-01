//! Almost-linear `O((V + E) alpha(V))` Bourdoncle Weak Topological Ordering
//! (WTO) via loop-nesting forests.
//!
//! References:
//! - F. Bourdoncle, "Efficient chaotic iteration strategies with widenings",
//!   FMPA, LNCS 735, Springer, 1993, pp. 128-141, doi:10.1007/BFb0039704.
//! - G. Ramalingam, "Identifying loops in almost linear time", ACM TOPLAS
//!   21(2), 1999, pp. 175-188, doi:10.1145/316686.316687 (loop-nesting forest
//!   via DFS-LCA cross-edge activation + union-find).
//! - S. K. Kim, A. J. Venet, and A. V. Thakur, "Deterministic parallel
//!   fixpoint computation", POPL 2020 (emitting Bourdoncle WTO from the
//!   loop-nesting forest in reverse DFS finish order).
//!
//! Complexity: `O((V + E) alpha(V))` worst case regardless of loop nesting
//! depth, with explicit iterative DFS, union-find, bottom-up emission, and
//! non-recursive [`Drop`] so arbitrarily deep loop towers never overflow the
//! native call stack.

use std::fmt;

use crate::{DiGraph, DsError, NodeId, UnionFind};

/// Element of a hierarchical Weak Topological Ordering.
///
/// Implements [`Clone`], [`PartialEq`], [`Eq`], [`fmt::Debug`], and [`Drop`]
/// iteratively with explicit heap worklists so arbitrarily deep loop nesting
/// towers never overflow the native call stack.
pub enum WtoElem {
    /// Acyclic vertex that is not the head of a strongly connected component.
    Vertex(NodeId),
    /// Strongly connected component headed by `head`, with recursively ordered `body`.
    Component {
        /// Widening / entry head of this strongly connected component.
        head: NodeId,
        /// Ordered WTO elements inside the component (excluding `head`).
        body: Vec<WtoElem>,
    },
}

impl Clone for WtoElem {
    fn clone(&self) -> Self {
        enum Task<'a> {
            Visit(&'a WtoElem),
            Finish { head: NodeId, count: usize },
        }
        let mut tasks = vec![Task::Visit(self)];
        let mut out: Vec<WtoElem> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(Self::Vertex(v)) => out.push(Self::Vertex(*v)),
                Task::Visit(Self::Component { head, body }) => {
                    tasks.push(Task::Finish {
                        head: *head,
                        count: body.len(),
                    });
                    for child in body.iter().rev() {
                        tasks.push(Task::Visit(child));
                    }
                }
                Task::Finish { head, count } => {
                    let start = out.len().saturating_sub(count);
                    let body = out.split_off(start);
                    out.push(Self::Component { head, body });
                }
            }
        }
        out.pop().unwrap_or(Self::Vertex(NodeId(0)))
    }
}

impl PartialEq for WtoElem {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (Self::Vertex(va), Self::Vertex(vb)) => {
                    if va != vb {
                        return false;
                    }
                }
                (
                    Self::Component { head: ha, body: ba },
                    Self::Component { head: hb, body: bb },
                ) => {
                    if ha != hb || ba.len() != bb.len() {
                        return false;
                    }
                    for (ca, cb) in ba.iter().zip(bb.iter()) {
                        stack.push((ca, cb));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for WtoElem {}

impl fmt::Debug for WtoElem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        enum Step<'a> {
            Elem(&'a WtoElem),
            Str(&'static str),
        }
        let mut stack = vec![Step::Elem(self)];
        while let Some(step) = stack.pop() {
            match step {
                Step::Str(s) => f.write_str(s)?,
                Step::Elem(Self::Vertex(v)) => write!(f, "Vertex({v:?})")?,
                Step::Elem(Self::Component { head, body }) => {
                    write!(f, "Component {{ head: {head:?}, body: [")?;
                    stack.push(Step::Str("] }"));
                    for (i, child) in body.iter().enumerate().rev() {
                        stack.push(Step::Elem(child));
                        if i > 0 {
                            stack.push(Step::Str(", "));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl Drop for WtoElem {
    fn drop(&mut self) {
        if let Self::Component { body, .. } = self
            && !body.is_empty()
        {
            let mut stack = std::mem::take(body);
            while let Some(mut elem) = stack.pop() {
                if let Self::Component { body: inner, .. } = &mut elem {
                    stack.append(inner);
                }
            }
        }
    }
}

impl WtoElem {
    /// Returns the representative vertex (`v` for `Vertex(v)`, `head` for `Component`).
    #[must_use]
    pub const fn head(&self) -> NodeId {
        match self {
            Self::Vertex(v) => *v,
            Self::Component { head, .. } => *head,
        }
    }

    /// Returns `true` when this element is a strongly connected [`Self::Component`].
    #[must_use]
    pub const fn is_component(&self) -> bool {
        matches!(self, Self::Component { .. })
    }

    /// Appends all vertices in this WTO subtree in flattened order using an explicit stack.
    pub fn flatten_into(&self, out: &mut Vec<NodeId>) {
        let mut stack: Vec<&WtoElem> = vec![self];
        while let Some(elem) = stack.pop() {
            match elem {
                Self::Vertex(v) => out.push(*v),
                Self::Component { head, body } => {
                    out.push(*head);
                    for child in body.iter().rev() {
                        stack.push(child);
                    }
                }
            }
        }
    }
}

/// Output of the single-pass iterative DFS + inline Tarjan DFS-LCA edge classifier.
struct DfsForest {
    /// 1-indexed DFS preorder -> `NodeId` (`vertex[0]` is a sentinel).
    vertex: Vec<NodeId>,
    /// 1-indexed DFS tree parent (`0` for DFS roots).
    parent: Vec<u32>,
    /// DFS preorder numbers in strictly ascending finish (postorder) time.
    postorder: Vec<u32>,
    /// Intrusive linked lists of back-edge sources `p -> y` indexed by `y`.
    back_head: Vec<u32>,
    back_nodes: Vec<(u32, u32)>,
    /// Intrusive linked lists of cross-edges `p -> y` bucketed at `LCA_T(p, y)`.
    cross_head: Vec<u32>,
    cross_nodes: Vec<(u32, u32, u32)>,
}

struct DfsBuilder {
    dfn: Vec<u32>,
    vertex: Vec<NodeId>,
    parent: Vec<u32>,
    postorder: Vec<u32>,
    on_stack: Vec<bool>,
    lca_uf: UnionFind,
    lca_anc: Vec<u32>,
    back_head: Vec<u32>,
    back_nodes: Vec<(u32, u32)>,
    cross_head: Vec<u32>,
    cross_nodes: Vec<(u32, u32, u32)>,
    stack: Vec<(NodeId, u32, usize)>,
}

impl DfsBuilder {
    fn new(n: usize) -> Self {
        let cap = n + 1;
        let lca_anc: Vec<u32> = (0..cap)
            .map(|i| u32::try_from(i).unwrap_or(u32::MAX))
            .collect();
        Self {
            dfn: vec![0u32; n],
            vertex: vec![NodeId(0)],
            parent: vec![0u32],
            postorder: Vec::with_capacity(n),
            on_stack: vec![false; cap],
            lca_uf: UnionFind::with_len(cap),
            lca_anc,
            back_head: vec![0u32; cap],
            back_nodes: vec![(0, 0)],
            cross_head: vec![0u32; cap],
            cross_nodes: vec![(0, 0, 0)],
            stack: Vec::new(),
        }
    }

    fn push_node(&mut self, node: NodeId, par_dfn: u32) -> u32 {
        let id = u32::try_from(self.vertex.len()).unwrap_or(u32::MAX);
        self.dfn[node.index()] = id;
        self.vertex.push(node);
        self.parent.push(par_dfn);
        self.on_stack[id as usize] = true;
        id
    }

    fn visit_root(&mut self, g: &DiGraph, root: NodeId) {
        if self.dfn[root.index()] != 0 {
            return;
        }
        let r_dfn = self.push_node(root, 0);
        self.stack.push((root, r_dfn, 0));

        while let Some(&mut (u, u_dfn, ref mut edge_idx)) = self.stack.last_mut() {
            let succs = g.successors(u);
            if *edge_idx < succs.len() {
                let v = succs[*edge_idx];
                *edge_idx += 1;
                let v_dfn = self.dfn[v.index()];
                if v_dfn == 0 {
                    let next_dfn = self.push_node(v, u_dfn);
                    self.stack.push((v, next_dfn, 0));
                } else if self.on_stack[v_dfn as usize] {
                    let idx = u32::try_from(self.back_nodes.len()).unwrap_or(u32::MAX);
                    self.back_nodes
                        .push((u_dfn, self.back_head[v_dfn as usize]));
                    self.back_head[v_dfn as usize] = idx;
                } else if v_dfn < u_dfn {
                    let lca = self.lca_anc[self.lca_uf.find(v_dfn) as usize];
                    if self.on_stack[lca as usize] {
                        let idx = u32::try_from(self.cross_nodes.len()).unwrap_or(u32::MAX);
                        self.cross_nodes
                            .push((u_dfn, v_dfn, self.cross_head[lca as usize]));
                        self.cross_head[lca as usize] = idx;
                    }
                }
            } else {
                self.stack.pop();
                self.on_stack[u_dfn as usize] = false;
                self.postorder.push(u_dfn);
                let p_dfn = self.parent[u_dfn as usize];
                if p_dfn != 0 {
                    let rep = self.lca_uf.union(p_dfn, u_dfn);
                    self.lca_anc[rep as usize] = p_dfn;
                }
            }
        }
    }

    fn finish(self) -> DfsForest {
        DfsForest {
            vertex: self.vertex,
            parent: self.parent,
            postorder: self.postorder,
            back_head: self.back_head,
            back_nodes: self.back_nodes,
            cross_head: self.cross_head,
            cross_nodes: self.cross_nodes,
        }
    }
}

struct LoopNestState {
    uf: UnionFind,
    header_of: Vec<u32>,
    loop_parent: Vec<u32>,
    is_header: Vec<bool>,
    in_body: Vec<u32>,
    active_cross_head: Vec<u32>,
    active_cross_nodes: Vec<(u32, u32)>,
    body: Vec<u32>,
}

impl LoopNestState {
    fn new(k: usize) -> Self {
        let len = k + 1;
        let header_of: Vec<u32> = (0..len)
            .map(|i| u32::try_from(i).unwrap_or(u32::MAX))
            .collect();
        Self {
            uf: UnionFind::with_len(len),
            header_of,
            loop_parent: vec![0u32; len],
            is_header: vec![false; len],
            in_body: vec![0u32; len],
            active_cross_head: vec![0u32; len],
            active_cross_nodes: vec![(0, 0)],
            body: Vec::new(),
        }
    }

    #[inline]
    fn find_header(&mut self, x: u32) -> u32 {
        let r = self.uf.find(x);
        self.header_of[r as usize]
    }

    #[inline]
    fn enqueue_member(&mut self, cand: u32, h_u32: u32) {
        let rep = self.find_header(cand);
        if rep != h_u32 && self.in_body[rep as usize] != h_u32 {
            self.in_body[rep as usize] = h_u32;
            self.body.push(rep);
        }
    }

    fn process_header(&mut self, h: usize, dfs: &DfsForest) {
        let h_u32 = u32::try_from(h).unwrap_or(u32::MAX);

        // 1. Activate cross-edges `p -> y` whose `LCA_T(p, y) == h` once on `find_header(y)`.
        let mut c_idx = dfs.cross_head[h];
        while c_idx != 0 {
            let (p_dfn, y_dfn, next) = dfs.cross_nodes[c_idx as usize];
            let y_top = self.find_header(y_dfn);
            let node_id = u32::try_from(self.active_cross_nodes.len()).unwrap_or(u32::MAX);
            self.active_cross_nodes
                .push((p_dfn, self.active_cross_head[y_top as usize]));
            self.active_cross_head[y_top as usize] = node_id;
            c_idx = next;
        }

        // 2. Seed `body` from back-edges `p -> h` (self-loops mark `h` as a header).
        self.body.clear();
        let mut b_idx = dfs.back_head[h];
        while b_idx != 0 {
            let (p_dfn, next) = dfs.back_nodes[b_idx as usize];
            if p_dfn == h_u32 {
                self.is_header[h] = true;
            } else {
                self.enqueue_member(p_dfn, h_u32);
            }
            b_idx = next;
        }
        if self.body.is_empty() {
            return;
        }

        // 3. Backward reachability inside `h`'s subtree via tree parents + active cross-edges.
        self.is_header[h] = true;
        let mut qi = 0usize;
        while qi < self.body.len() {
            let cur = self.body[qi];
            qi += 1;
            let par = dfs.parent[cur as usize];
            if par != 0 && par != h_u32 {
                self.enqueue_member(par, h_u32);
            }
            let mut x_idx = self.active_cross_head[cur as usize];
            while x_idx != 0 {
                let (p_dfn, next) = self.active_cross_nodes[x_idx as usize];
                self.enqueue_member(p_dfn, h_u32);
                x_idx = next;
            }
        }

        // 4. Contract discovered loop body into `h` and record loop-nesting parent.
        for i in 0..self.body.len() {
            let member = self.body[i];
            self.loop_parent[member as usize] = h_u32;
            let rep = self.uf.union(h_u32, member);
            self.header_of[rep as usize] = h_u32;
        }
    }
}

fn emit_wto(dfs: &DfsForest) -> Vec<WtoElem> {
    let k = dfs.vertex.len() - 1;
    if k == 0 {
        return Vec::new();
    }

    let mut nest = LoopNestState::new(k);
    for h in (1..=k).rev() {
        nest.process_header(h, dfs);
    }

    let mut slot_of = vec![0u32; k + 1];
    let mut buckets: Vec<Vec<WtoElem>> = vec![Vec::new()];
    for u in 1..=k {
        if nest.is_header[u] {
            slot_of[u] = u32::try_from(buckets.len()).unwrap_or(u32::MAX);
            buckets.push(Vec::new());
        }
    }

    // Bottom-up emission in ascending DFS finish time; reversing each bucket
    // yields descending finish time, a proven valid topological order of every
    // component's sibling DAG.
    for &u_u32 in &dfs.postorder {
        let u = u_u32 as usize;
        let elem = if nest.is_header[u] {
            let mut body = std::mem::take(&mut buckets[slot_of[u] as usize]);
            body.reverse();
            WtoElem::Component {
                head: dfs.vertex[u],
                body,
            }
        } else {
            WtoElem::Vertex(dfs.vertex[u])
        };
        let par = nest.loop_parent[u] as usize;
        let par_slot = if par == 0 { 0 } else { slot_of[par] as usize };
        buckets[par_slot].push(elem);
    }

    let mut root = std::mem::take(&mut buckets[0]);
    root.reverse();
    root
}

/// Computes Bourdoncle's Weak Topological Ordering over all vertices reachable
/// from `entry` in `g` in `O((V + E) alpha(V))` worst-case time.
pub fn bourdoncle_wto(g: &DiGraph, entry: NodeId) -> Result<Vec<WtoElem>, DsError> {
    if entry.index() >= g.node_count() {
        return Err(DsError::NodeOutOfBounds {
            node: entry,
            node_count: g.node_count(),
        });
    }
    let mut dfs = DfsBuilder::new(g.node_count());
    dfs.visit_root(g, entry);
    Ok(emit_wto(&dfs.finish()))
}

/// Computes Bourdoncle's Weak Topological Ordering covering every vertex in `g`
/// (handling disconnected components deterministically in ascending [`NodeId`]
/// order) in `O((V + E) alpha(V))` worst-case time.
#[must_use]
pub fn bourdoncle_wto_all(g: &DiGraph) -> Vec<WtoElem> {
    let mut dfs = DfsBuilder::new(g.node_count());
    for u in g.nodes() {
        dfs.visit_root(g, u);
    }
    emit_wto(&dfs.finish())
}
