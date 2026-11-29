//! Iterative Bourdoncle Weak Topological Ordering (WTO) for fixpoint iteration.
//!
//! Reference: F. Bourdoncle, "Efficient chaotic iteration strategies with
//! widenings", Formal Methods in Programming and Their Applications, LNCS 735,
//! Springer, 1993, pp. 128–141, doi:10.1007/BFb0039704 (checked 2026-11-29,
//! Figure 4).
//!
//! Complexity: `O(e * d)` where `e` is the number of edges and `d` is the loop
//! nesting depth (linear `O(V + E)` on graphs with bounded loop nesting depth).
//! Uses an explicit heap frame stack (`Vec<Frame>`) so deep chains and nested
//! loops never overflow the native call stack.

use crate::{DiGraph, DsError, NodeId};

/// Element of a hierarchical Weak Topological Ordering.
#[derive(Clone, Debug, PartialEq, Eq)]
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

enum Frame {
    Visit {
        u: u32,
        next_edge: usize,
        head_low: u32,
        is_loop: bool,
        part_idx: usize,
    },
    Component {
        head: u32,
        next_edge: usize,
        body_part: usize,
        parent_part: usize,
    },
}

struct WtoState {
    dfn: Vec<u32>,
    next_dfn: u32,
    tarjan_stack: Vec<u32>,
    parts: Vec<Vec<WtoElem>>,
    frames: Vec<Frame>,
}

impl WtoState {
    fn new(n: usize) -> Self {
        Self {
            dfn: vec![0u32; n],
            next_dfn: 0,
            tarjan_stack: Vec::with_capacity(n),
            parts: vec![Vec::new()],
            frames: Vec::new(),
        }
    }

    fn visit_root(&mut self, g: &DiGraph, root: u32) {
        if self.dfn[root as usize] != 0 {
            return;
        }
        self.push_visit(root, 0);
        self.drive(g);
    }

    fn push_visit(&mut self, v: u32, part_idx: usize) {
        self.next_dfn += 1;
        let d = self.next_dfn;
        self.dfn[v as usize] = d;
        self.tarjan_stack.push(v);
        self.frames.push(Frame::Visit {
            u: v,
            next_edge: 0,
            head_low: d,
            is_loop: false,
            part_idx,
        });
    }

    fn drive(&mut self, g: &DiGraph) {
        while let Some(top) = self.frames.last_mut() {
            match top {
                Frame::Visit {
                    u,
                    next_edge,
                    head_low,
                    is_loop,
                    part_idx,
                } => {
                    let u_val = *u;
                    let part = *part_idx;
                    let succs = g.successors(NodeId(u_val));
                    if *next_edge < succs.len() {
                        let w = succs[*next_edge].0;
                        *next_edge += 1;
                        let w_dfn = self.dfn[w as usize];
                        if w_dfn == 0 {
                            self.push_visit(w, part);
                        } else if w_dfn <= *head_low {
                            *head_low = w_dfn;
                            *is_loop = true;
                        }
                    } else {
                        self.finish_visit();
                    }
                }
                Frame::Component {
                    head,
                    next_edge,
                    body_part,
                    ..
                } => {
                    let h_val = *head;
                    let b_part = *body_part;
                    let succs = g.successors(NodeId(h_val));
                    if *next_edge < succs.len() {
                        let w = succs[*next_edge].0;
                        *next_edge += 1;
                        if self.dfn[w as usize] == 0 {
                            self.push_visit(w, b_part);
                        }
                    } else {
                        self.finish_component();
                    }
                }
            }
        }
    }

    fn finish_visit(&mut self) {
        let Some(Frame::Visit {
            u,
            head_low,
            is_loop,
            part_idx,
            ..
        }) = self.frames.pop()
        else {
            return;
        };
        let u_dfn = self.dfn[u as usize];
        if head_low == u_dfn {
            self.dfn[u as usize] = u32::MAX;
            if is_loop {
                while let Some(elem) = self.tarjan_stack.pop() {
                    if elem == u {
                        break;
                    }
                    self.dfn[elem as usize] = 0;
                }
                let body_part = self.parts.len();
                self.parts.push(Vec::new());
                self.frames.push(Frame::Component {
                    head: u,
                    next_edge: 0,
                    body_part,
                    parent_part: part_idx,
                });
            } else {
                let _ = self.tarjan_stack.pop();
                self.parts[part_idx].push(WtoElem::Vertex(NodeId(u)));
            }
        } else if let Some(Frame::Visit {
            head_low: p_head,
            is_loop: p_loop,
            ..
        }) = self.frames.last_mut()
            && head_low <= *p_head
        {
            *p_head = head_low;
            *p_loop = true;
        }
    }

    fn finish_component(&mut self) {
        let Some(Frame::Component {
            head,
            body_part,
            parent_part,
            ..
        }) = self.frames.pop()
        else {
            return;
        };
        let mut body = std::mem::take(&mut self.parts[body_part]);
        body.reverse();
        self.parts[parent_part].push(WtoElem::Component {
            head: NodeId(head),
            body,
        });
    }

    fn finish(mut self) -> Vec<WtoElem> {
        let mut root = std::mem::take(&mut self.parts[0]);
        root.reverse();
        root
    }
}

/// Computes Bourdoncle's Weak Topological Ordering over all vertices reachable
/// from `entry` in `g`.
pub fn bourdoncle_wto(g: &DiGraph, entry: NodeId) -> Result<Vec<WtoElem>, DsError> {
    if entry.index() >= g.node_count() {
        return Err(DsError::NodeOutOfBounds {
            node: entry,
            node_count: g.node_count(),
        });
    }
    let mut state = WtoState::new(g.node_count());
    state.visit_root(g, entry.0);
    Ok(state.finish())
}

/// Computes Bourdoncle's Weak Topological Ordering covering every vertex in `g`
/// (handling disconnected components deterministically in ascending [`NodeId`] order).
#[must_use]
pub fn bourdoncle_wto_all(g: &DiGraph) -> Vec<WtoElem> {
    let mut state = WtoState::new(g.node_count());
    for u in g.nodes() {
        state.visit_root(g, u.0);
    }
    state.finish()
}
