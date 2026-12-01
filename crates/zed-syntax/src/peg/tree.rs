//! Flat arena parse DAG (`PegTree`) with `O(n)` deferred transparent-splice flattening.

use super::compile::RuleId;

/// Compact `Copy` handle for a matched rule node in [`PegTree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MatchId(pub u32);

/// Single matched rule node stored inside [`PegTree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchNode {
    /// Rule that matched.
    pub rule: RuleId,
    /// Starting byte offset in the input string.
    pub start: u32,
    /// Matched byte length.
    pub len: u32,
    children_start: u32,
    children_len: u32,
}

/// Flat arena parse DAG produced by [`super::PegParseResult`].
///
/// Taller left-recursive matches share shorter matches by [`MatchId`] without
/// subtree cloning or recursive `Drop` stack frames.
#[derive(Clone, Debug, Default)]
pub struct PegTree {
    nodes: Vec<MatchNode>,
    child_pool: Vec<MatchId>,
}

impl PegTree {
    /// Borrows a [`MatchNode`] by handle.
    #[must_use]
    pub fn node(&self, id: MatchId) -> Option<MatchNode> {
        self.nodes.get(id.0 as usize).copied()
    }

    /// Returns the direct child rule matches of `id` in source order.
    #[must_use]
    pub fn children(&self, id: MatchId) -> &[MatchId] {
        let Some(node) = self.node(id) else {
            return &[];
        };
        let start = node.children_start as usize;
        let end = start + node.children_len as usize;
        self.child_pool.get(start..end).unwrap_or(&[])
    }

    /// Returns the total number of allocated match nodes.
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
}

/// Unflattened child entry recorded in `O(1)` during PEG parsing.
#[derive(Clone, Copy, Debug)]
pub(super) enum RawChild {
    /// Concrete (non-transparent) child node.
    Node(MatchId),
    /// Deferred transparent splice referencing a completed match node's raw children.
    Splice(MatchId),
}

/// Incremental builder storing unflattened transparent splices in `O(1)` per step
/// so left-recursive transparent chains (`E = ~E T | T`) use `O(n)` space and
/// flatten once from the winning root in a single iterative `O(n)` pass.
#[derive(Default)]
pub(super) struct RawTreeBuilder {
    nodes: Vec<MatchNode>,
    raw_pool: Vec<RawChild>,
}

impl RawTreeBuilder {
    pub(super) fn alloc(
        &mut self,
        rule: RuleId,
        start: usize,
        len: usize,
        children: &[RawChild],
    ) -> MatchId {
        let c_start = u32::try_from(self.raw_pool.len()).unwrap_or(u32::MAX);
        let c_len = u32::try_from(children.len()).unwrap_or(u32::MAX);
        self.raw_pool.extend_from_slice(children);
        let id = MatchId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(MatchNode {
            rule,
            start: u32::try_from(start).unwrap_or(u32::MAX),
            len: u32::try_from(len).unwrap_or(u32::MAX),
            children_start: c_start,
            children_len: c_len,
        });
        id
    }

    /// Flattens transparent child splices for all nodes reachable from `root`
    /// iteratively in `O(total reachable children)`.
    pub(super) fn finish(mut self, root: Option<MatchId>) -> PegTree {
        let Some(root_id) = root else {
            return PegTree {
                nodes: Vec::new(),
                child_pool: Vec::new(),
            };
        };
        let n = self.nodes.len();
        let mut raw_ranges: Vec<(u32, u32)> = Vec::with_capacity(n);
        for node in &mut self.nodes {
            raw_ranges.push((node.children_start, node.children_len));
            node.children_start = 0;
            node.children_len = 0;
        }
        let mut child_pool = Vec::new();
        let mut visited = vec![false; n];
        let mut work = vec![root_id];
        visited[root_id.0 as usize] = true;
        let mut splice_stack: Vec<RawChild> = Vec::new();

        while let Some(nid) = work.pop() {
            let (r_start, r_len) = raw_ranges[nid.0 as usize];
            let s = r_start as usize;
            let e = s + r_len as usize;
            splice_stack.clear();
            for &rc in self.raw_pool[s..e].iter().rev() {
                splice_stack.push(rc);
            }
            let flat_start = child_pool.len();
            while let Some(rc) = splice_stack.pop() {
                match rc {
                    RawChild::Node(cid) => {
                        child_pool.push(cid);
                        let ci = cid.0 as usize;
                        if !visited[ci] {
                            visited[ci] = true;
                            work.push(cid);
                        }
                    }
                    RawChild::Splice(tid) => {
                        let (ts, tl) = raw_ranges[tid.0 as usize];
                        let t0 = ts as usize;
                        let t1 = t0 + tl as usize;
                        for &inner in self.raw_pool[t0..t1].iter().rev() {
                            splice_stack.push(inner);
                        }
                    }
                }
            }
            let flat_len = child_pool.len() - flat_start;
            let node = &mut self.nodes[nid.0 as usize];
            node.children_start = u32::try_from(flat_start).unwrap_or(u32::MAX);
            node.children_len = u32::try_from(flat_len).unwrap_or(u32::MAX);
        }

        PegTree {
            nodes: self.nodes,
            child_pool,
        }
    }
}
