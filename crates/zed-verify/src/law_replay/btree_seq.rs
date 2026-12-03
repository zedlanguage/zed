//! Order-statistic B-tree per region and Fenwick prefix tree for `O(log n)`
//! compact-`NodeId` translation and in-place region edits during incremental
//! certificate replay.

use zed_ds::Id;
use zed_zir::{NodeId, RegionId, ZirModule};

const MAX_LEAF: usize = 64;
const MAX_BRANCH: usize = 64;
const BUILD_CHUNK: usize = 32;
const NO_PARENT: u32 = u32::MAX;

/// Binary Indexed Tree maintaining prefix sums of live node counts across
/// BFS-ordered reachable regions (`O(log R)` update and binary-lifting lookup).
pub(crate) struct Fenwick {
    tree: Vec<usize>,
    total: usize,
}

impl Fenwick {
    pub(crate) fn build(counts: &[usize]) -> Self {
        let n = counts.len();
        let mut tree = vec![0usize; n + 1];
        let mut total = 0usize;
        for (idx, &c) in counts.iter().enumerate() {
            total += c;
            let i = idx + 1;
            tree[i] += c;
            let p = i + i.isolate_lowest_one();
            if p <= n {
                tree[p] += tree[i];
            }
        }
        Self { tree, total }
    }

    pub(crate) const fn total(&self) -> usize {
        self.total
    }

    pub(crate) fn add(&mut self, idx: usize, delta: isize) {
        self.total = self.total.wrapping_add_signed(delta);
        let mut i = idx + 1;
        while i < self.tree.len() {
            self.tree[i] = self.tree[i].wrapping_add_signed(delta);
            i += i.isolate_lowest_one();
        }
    }

    /// Translates `target` (`0 <= target < total`) into `(region_bfs_idx, offset_in_region)`.
    pub(crate) fn find(&self, target: usize) -> Option<(usize, usize)> {
        if target >= self.total {
            return None;
        }
        let n = self.tree.len().saturating_sub(1);
        let mut pos = 0usize;
        let mut acc = 0usize;
        let mut bit = 1usize;
        while (bit << 1) <= n {
            bit <<= 1;
        }
        while bit > 0 {
            let next = pos + bit;
            if next <= n && acc + self.tree[next] <= target {
                pos = next;
                acc += self.tree[next];
            }
            bit >>= 1;
        }
        Some((pos, target - acc))
    }
}

enum BNode {
    Leaf(Vec<NodeId>),
    Branch {
        children: Vec<u32>,
        counts: Vec<u32>,
    },
}

/// Multi-region counted B-tree storing each reachable region's live `NodeId`
/// sequence with `O(log |R|)` indexed lookup, rank query, insertion, and deletion.
pub(crate) struct RegionNodeTree {
    nodes: Vec<BNode>,
    parent: Vec<u32>,
    roots: Vec<u32>,
    region_lens: Vec<usize>,
    leaf_of_node: Vec<u32>,
}

impl RegionNodeTree {
    pub(crate) fn build(module: &ZirModule, bfs_regions: &[RegionId]) -> Self {
        let mut tree = Self {
            nodes: Vec::with_capacity(module.nodes.len() / BUILD_CHUNK + bfs_regions.len() + 1),
            parent: Vec::new(),
            roots: vec![NO_PARENT; module.regions.len()],
            region_lens: vec![0; module.regions.len()],
            leaf_of_node: vec![NO_PARENT; module.nodes.len()],
        };
        for &rid in bfs_regions {
            let slice = module
                .regions
                .get(rid)
                .map_or(&[][..], |r| r.nodes.as_slice());
            tree.region_lens[rid.index()] = slice.len();
            let root = tree.build_region(slice);
            tree.roots[rid.index()] = root;
        }
        tree
    }

    fn alloc(&mut self, node: BNode) -> u32 {
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.nodes.push(node);
        self.parent.push(NO_PARENT);
        id
    }

    fn build_region(&mut self, slice: &[NodeId]) -> u32 {
        if slice.is_empty() {
            return self.alloc(BNode::Leaf(Vec::new()));
        }
        let mut level: Vec<(u32, u32)> = Vec::with_capacity(slice.len().div_ceil(BUILD_CHUNK));
        for chunk in slice.chunks(BUILD_CHUNK) {
            let leaf_id = self.alloc(BNode::Leaf(chunk.to_vec()));
            for &nid in chunk {
                self.leaf_of_node[nid.index()] = leaf_id;
            }
            level.push((leaf_id, u32::try_from(chunk.len()).unwrap_or(u32::MAX)));
        }
        while level.len() > 1 {
            let mut next_level = Vec::with_capacity(level.len().div_ceil(BUILD_CHUNK));
            for chunk in level.chunks(BUILD_CHUNK) {
                let mut children = Vec::with_capacity(chunk.len());
                let mut counts = Vec::with_capacity(chunk.len());
                let mut sum = 0u32;
                for &(cid, cnt) in chunk {
                    children.push(cid);
                    counts.push(cnt);
                    sum = sum.saturating_add(cnt);
                }
                let branch_id = self.alloc(BNode::Branch { children, counts });
                for &(cid, _) in chunk {
                    self.parent[cid as usize] = branch_id;
                }
                next_level.push((branch_id, sum));
            }
            level = next_level;
        }
        level[0].0
    }

    pub(crate) fn region_len(&self, rid: RegionId) -> usize {
        self.region_lens.get(rid.index()).copied().unwrap_or(0)
    }

    pub(crate) fn is_live(&self, nid: NodeId) -> bool {
        self.leaf_of_node
            .get(nid.index())
            .copied()
            .is_some_and(|l| l != NO_PARENT)
    }

    pub(crate) fn nth(&self, rid: RegionId, mut pos: usize) -> Option<NodeId> {
        let mut cur = *self.roots.get(rid.index())?;
        if cur == NO_PARENT {
            return None;
        }
        loop {
            match &self.nodes[cur as usize] {
                BNode::Leaf(items) => return items.get(pos).copied(),
                BNode::Branch { children, counts } => {
                    let mut next = None;
                    for (&cid, &cnt) in children.iter().zip(counts.iter()) {
                        let c = cnt as usize;
                        if pos < c {
                            next = Some(cid);
                            break;
                        }
                        pos -= c;
                    }
                    cur = next?;
                }
            }
        }
    }

    pub(crate) fn rank_of(&self, nid: NodeId) -> Option<usize> {
        let mut cur = *self.leaf_of_node.get(nid.index())?;
        if cur == NO_PARENT {
            return None;
        }
        let BNode::Leaf(items) = &self.nodes[cur as usize] else {
            return None;
        };
        let mut rank = items.iter().position(|&x| x == nid)?;
        while self.parent[cur as usize] != NO_PARENT {
            let p = self.parent[cur as usize];
            if let BNode::Branch { children, counts } = &self.nodes[p as usize] {
                for (&cid, &cnt) in children.iter().zip(counts.iter()) {
                    if cid == cur {
                        break;
                    }
                    rank += cnt as usize;
                }
            }
            cur = p;
        }
        Some(rank)
    }

    pub(crate) fn insert_before(&mut self, rid: RegionId, anchor: NodeId, new_nid: NodeId) -> bool {
        if rid.index() >= self.region_lens.len() {
            return false;
        }
        let Some(&leaf_id) = self.leaf_of_node.get(anchor.index()) else {
            return false;
        };
        if leaf_id == NO_PARENT {
            return false;
        }
        if self.leaf_of_node.len() <= new_nid.index() {
            self.leaf_of_node.resize(new_nid.index() + 1, NO_PARENT);
        }
        let needs_split = if let BNode::Leaf(items) = &mut self.nodes[leaf_id as usize] {
            let Some(pos) = items.iter().position(|&x| x == anchor) else {
                return false;
            };
            items.insert(pos, new_nid);
            items.len() > MAX_LEAF
        } else {
            return false;
        };
        self.leaf_of_node[new_nid.index()] = leaf_id;
        self.region_lens[rid.index()] += 1;
        self.bump_ancestors(leaf_id, 1);
        if needs_split {
            self.split_upward(rid, leaf_id);
        }
        true
    }

    pub(crate) fn remove(&mut self, rid: RegionId, nid: NodeId) -> bool {
        if rid.index() >= self.region_lens.len() {
            return false;
        }
        let Some(&leaf_id) = self.leaf_of_node.get(nid.index()) else {
            return false;
        };
        if leaf_id == NO_PARENT {
            return false;
        }
        let became_empty = if let BNode::Leaf(items) = &mut self.nodes[leaf_id as usize] {
            let Some(pos) = items.iter().position(|&x| x == nid) else {
                return false;
            };
            items.remove(pos);
            items.is_empty()
        } else {
            return false;
        };
        self.leaf_of_node[nid.index()] = NO_PARENT;
        self.region_lens[rid.index()] -= 1;
        self.bump_ancestors(leaf_id, -1);
        if became_empty {
            self.unlink_empty(rid, leaf_id);
        }
        true
    }

    pub(crate) fn collect_region(&self, rid: RegionId) -> Vec<NodeId> {
        let Some(&root) = self.roots.get(rid.index()) else {
            return Vec::new();
        };
        if root == NO_PARENT {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(self.region_len(rid));
        let mut stack = vec![root];
        while let Some(cur) = stack.pop() {
            match &self.nodes[cur as usize] {
                BNode::Leaf(items) => out.extend_from_slice(items),
                BNode::Branch { children, .. } => {
                    for &cid in children.iter().rev() {
                        stack.push(cid);
                    }
                }
            }
        }
        out
    }

    fn bump_ancestors(&mut self, mut child: u32, delta: i32) {
        while self.parent[child as usize] != NO_PARENT {
            let p = self.parent[child as usize];
            if let BNode::Branch { children, counts } = &mut self.nodes[p as usize]
                && let Some(idx) = children.iter().position(|&c| c == child)
            {
                counts[idx] = counts[idx].wrapping_add_signed(delta);
            }
            child = p;
        }
    }

    fn split_upward(&mut self, rid: RegionId, mut node_id: u32) {
        loop {
            let (left_cnt, right_id, right_cnt) = match &mut self.nodes[node_id as usize] {
                BNode::Leaf(items) => {
                    let mid = items.len() / 2;
                    let right_items = items.split_off(mid);
                    let lc = u32::try_from(items.len()).unwrap_or(u32::MAX);
                    let rc = u32::try_from(right_items.len()).unwrap_or(u32::MAX);
                    let right_id = self.alloc(BNode::Leaf(right_items));
                    if let BNode::Leaf(r_items) = &self.nodes[right_id as usize] {
                        for &nid in r_items {
                            self.leaf_of_node[nid.index()] = right_id;
                        }
                    }
                    (lc, right_id, rc)
                }
                BNode::Branch { children, counts } => {
                    let mid = children.len() / 2;
                    let r_children = children.split_off(mid);
                    let r_counts = counts.split_off(mid);
                    let lc: u32 = counts.iter().copied().sum();
                    let rc: u32 = r_counts.iter().copied().sum();
                    let right_id = self.alloc(BNode::Branch {
                        children: r_children,
                        counts: r_counts,
                    });
                    if let BNode::Branch { children: rcs, .. } = &self.nodes[right_id as usize] {
                        for &cid in rcs {
                            self.parent[cid as usize] = right_id;
                        }
                    }
                    (lc, right_id, rc)
                }
            };
            let p = self.parent[node_id as usize];
            if p == NO_PARENT {
                let new_root = self.alloc(BNode::Branch {
                    children: vec![node_id, right_id],
                    counts: vec![left_cnt, right_cnt],
                });
                self.parent[node_id as usize] = new_root;
                self.parent[right_id as usize] = new_root;
                self.roots[rid.index()] = new_root;
                return;
            }
            self.parent[right_id as usize] = p;
            let parent_full =
                if let BNode::Branch { children, counts } = &mut self.nodes[p as usize] {
                    if let Some(pos) = children.iter().position(|&c| c == node_id) {
                        counts[pos] = left_cnt;
                        children.insert(pos + 1, right_id);
                        counts.insert(pos + 1, right_cnt);
                    }
                    children.len() > MAX_BRANCH
                } else {
                    false
                };
            if !parent_full {
                return;
            }
            node_id = p;
        }
    }

    fn unlink_empty(&mut self, rid: RegionId, mut node_id: u32) {
        while self.parent[node_id as usize] != NO_PARENT {
            let p = self.parent[node_id as usize];
            self.parent[node_id as usize] = NO_PARENT;
            let remaining = if let BNode::Branch { children, counts } = &mut self.nodes[p as usize]
            {
                if let Some(pos) = children.iter().position(|&c| c == node_id) {
                    children.remove(pos);
                    counts.remove(pos);
                }
                children.len()
            } else {
                return;
            };
            if remaining == 0 {
                node_id = p;
                continue;
            }
            if remaining == 1 && self.parent[p as usize] == NO_PARENT {
                let only = if let BNode::Branch { children, .. } = &self.nodes[p as usize] {
                    children[0]
                } else {
                    return;
                };
                self.parent[only as usize] = NO_PARENT;
                self.roots[rid.index()] = only;
            }
            return;
        }
    }
}
