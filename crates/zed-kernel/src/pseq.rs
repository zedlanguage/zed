//! Arena-indexed persistent balanced AVL chunk-tree sequences.
//!
//! Zero `Rc`/`Arc`, zero `unsafe`, zero native recursion: `len` is `O(1)`,
//! `get`/`push`/`pop`/`set`/`concat`/`slice` are `O(log n)` worst-case, and
//! `from_vec`/`to_vec` are `O(n)`.

/// Empty persistent sequence handle.
pub(crate) const EMPTY_SEQ: u32 = u32::MAX;

#[derive(Clone, Debug)]
enum PSeqNode<T> {
    Leaf(Vec<T>),
    Branch {
        left: u32,
        right: u32,
        len: usize,
        height: u8,
    },
}

/// Arena-backed persistent sequence pool with leaf chunk capacity `CHUNK`.
#[derive(Clone, Debug)]
pub(crate) struct PSeqArena<T, const CHUNK: usize> {
    nodes: Vec<PSeqNode<T>>,
}

impl<T, const CHUNK: usize> Default for PSeqArena<T, CHUNK> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const CHUNK: usize> PSeqArena<T, CHUNK> {
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    #[must_use]
    pub(crate) fn len(&self, root: u32) -> usize {
        if root == EMPTY_SEQ {
            return 0;
        }
        match self.nodes.get(root as usize) {
            Some(PSeqNode::Leaf(xs)) => xs.len(),
            Some(PSeqNode::Branch { len, .. }) => *len,
            None => 0,
        }
    }

    fn height(&self, id: u32) -> u8 {
        if id == EMPTY_SEQ {
            return 0;
        }
        match self.nodes.get(id as usize) {
            Some(PSeqNode::Leaf(_)) => 1,
            Some(PSeqNode::Branch { height, .. }) => *height,
            None => 0,
        }
    }

    fn alloc_leaf(&mut self, items: Vec<T>) -> u32 {
        if items.is_empty() {
            return EMPTY_SEQ;
        }
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX - 1);
        self.nodes.push(PSeqNode::Leaf(items));
        id
    }

    fn alloc_branch(&mut self, left: u32, right: u32) -> u32 {
        if left == EMPTY_SEQ {
            return right;
        }
        if right == EMPTY_SEQ {
            return left;
        }
        let len = self.len(left).saturating_add(self.len(right));
        let height = self.height(left).max(self.height(right)).saturating_add(1);
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX - 1);
        self.nodes.push(PSeqNode::Branch {
            left,
            right,
            len,
            height,
        });
        id
    }

    fn branch_parts(&self, id: u32) -> Option<(u32, u32)> {
        match self.nodes.get(id as usize) {
            Some(PSeqNode::Branch { left, right, .. }) => Some((*left, *right)),
            _ => None,
        }
    }

    /// Balances `(left, right)` assuming `|height(left) - height(right)| <= 2`.
    fn balance(&mut self, left: u32, right: u32) -> u32 {
        if left == EMPTY_SEQ {
            return right;
        }
        if right == EMPTY_SEQ {
            return left;
        }
        let hl = self.height(left);
        let hr = self.height(right);
        if hl > hr + 1
            && let Some((ll, lr)) = self.branch_parts(left)
        {
            if self.height(ll) >= self.height(lr) {
                let nr = self.alloc_branch(lr, right);
                return self.alloc_branch(ll, nr);
            }
            if let Some((lrl, lrr)) = self.branch_parts(lr) {
                let nl = self.alloc_branch(ll, lrl);
                let nr = self.alloc_branch(lrr, right);
                return self.alloc_branch(nl, nr);
            }
        }
        if hr > hl + 1
            && let Some((rl, rr)) = self.branch_parts(right)
        {
            if self.height(rr) >= self.height(rl) {
                let nl = self.alloc_branch(left, rl);
                return self.alloc_branch(nl, rr);
            }
            if let Some((rll, rlr)) = self.branch_parts(rl) {
                let nl = self.alloc_branch(left, rll);
                let nr = self.alloc_branch(rlr, rr);
                return self.alloc_branch(nl, nr);
            }
        }
        self.alloc_branch(left, right)
    }

    /// Returns a reference to the element at `idx` in `O(log n)` iterative time.
    #[must_use]
    pub(crate) fn get(&self, mut root: u32, mut idx: usize) -> Option<&T> {
        while root != EMPTY_SEQ {
            match self.nodes.get(root as usize)? {
                PSeqNode::Leaf(xs) => return xs.get(idx),
                PSeqNode::Branch { left, right, .. } => {
                    let l_len = self.len(*left);
                    if idx < l_len {
                        root = *left;
                    } else {
                        idx -= l_len;
                        root = *right;
                    }
                }
            }
        }
        None
    }
}

impl<T: Clone, const CHUNK: usize> PSeqArena<T, CHUNK> {
    /// Builds a balanced persistent sequence from `items` in `O(n)` time.
    pub(crate) fn build_from_vec(&mut self, items: Vec<T>) -> u32 {
        if items.is_empty() {
            return EMPTY_SEQ;
        }
        let mut level: Vec<u32> = Vec::with_capacity(items.len().div_ceil(CHUNK));
        let mut it = items.into_iter();
        loop {
            let chunk: Vec<T> = it.by_ref().take(CHUNK).collect();
            if chunk.is_empty() {
                break;
            }
            level.push(self.alloc_leaf(chunk));
        }
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len().div_ceil(2));
            let mut idx = 0usize;
            while idx < level.len() {
                if idx + 1 < level.len() {
                    next.push(self.alloc_branch(level[idx], level[idx + 1]));
                } else {
                    next.push(level[idx]);
                }
                idx += 2;
            }
            level = next;
        }
        level.pop().unwrap_or(EMPTY_SEQ)
    }

    /// Concatenates two persistent sequences in `O(|h_l - h_r| + 1) = O(log n)` time.
    pub(crate) fn concat(&mut self, left: u32, right: u32) -> u32 {
        if left == EMPTY_SEQ {
            return right;
        }
        if right == EMPTY_SEQ {
            return left;
        }
        if let (Some(PSeqNode::Leaf(a)), Some(PSeqNode::Leaf(b))) = (
            self.nodes.get(left as usize),
            self.nodes.get(right as usize),
        ) && a.len() + b.len() <= CHUNK
        {
            let mut merged = Vec::with_capacity(a.len() + b.len());
            merged.extend_from_slice(a);
            merged.extend_from_slice(b);
            return self.alloc_leaf(merged);
        }
        let hl = self.height(left);
        let hr = self.height(right);
        if hl > hr + 1 {
            let mut spine = Vec::new();
            let mut cur = left;
            while self.height(cur) > hr + 1
                && let Some((cl, cr)) = self.branch_parts(cur)
            {
                spine.push(cl);
                cur = cr;
            }
            let mut acc = self.concat(cur, right);
            while let Some(sib_l) = spine.pop() {
                acc = self.balance(sib_l, acc);
            }
            return acc;
        }
        if hr > hl + 1 {
            let mut spine = Vec::new();
            let mut cur = right;
            while self.height(cur) > hl + 1
                && let Some((cl, cr)) = self.branch_parts(cur)
            {
                spine.push(cr);
                cur = cl;
            }
            let mut acc = self.concat(left, cur);
            while let Some(sib_r) = spine.pop() {
                acc = self.balance(acc, sib_r);
            }
            return acc;
        }
        self.balance(left, right)
    }

    /// Appends `val` to the end in `O(log n)` time.
    pub(crate) fn push(&mut self, root: u32, val: T) -> u32 {
        if root == EMPTY_SEQ {
            return self.alloc_leaf(vec![val]);
        }
        let mut spine: Vec<u32> = Vec::new();
        let mut cur = root;
        while let Some((l, r)) = self.branch_parts(cur) {
            spine.push(l);
            cur = r;
        }
        let mut acc = match self.nodes.get(cur as usize) {
            Some(PSeqNode::Leaf(xs)) if xs.len() < CHUNK => {
                let mut next = Vec::with_capacity(xs.len() + 1);
                next.extend_from_slice(xs);
                next.push(val);
                self.alloc_leaf(next)
            }
            _ => {
                let leaf = self.alloc_leaf(vec![val]);
                self.alloc_branch(cur, leaf)
            }
        };
        while let Some(sib_l) = spine.pop() {
            acc = self.balance(sib_l, acc);
        }
        acc
    }

    /// Pops the last element in `O(log n)` time, returning `(new_root, last)`.
    pub(crate) fn pop(&mut self, root: u32) -> Option<(u32, T)> {
        if root == EMPTY_SEQ {
            return None;
        }
        let mut spine: Vec<u32> = Vec::new();
        let mut cur = root;
        while let Some((l, r)) = self.branch_parts(cur) {
            spine.push(l);
            cur = r;
        }
        let (last, mut acc) = match self.nodes.get(cur as usize)? {
            PSeqNode::Leaf(xs) => {
                let last = xs.last()?.clone();
                let next_leaf = if xs.len() > 1 {
                    self.alloc_leaf(xs[..xs.len() - 1].to_vec())
                } else {
                    EMPTY_SEQ
                };
                (last, next_leaf)
            }
            PSeqNode::Branch { .. } => return None,
        };
        while let Some(sib_l) = spine.pop() {
            acc = self.concat(sib_l, acc);
        }
        Some((acc, last))
    }

    /// Replaces the element at `idx` in `O(log n)` time, or returns `None` if OOB.
    pub(crate) fn set(&mut self, root: u32, mut idx: usize, val: T) -> Option<u32> {
        if idx >= self.len(root) {
            return None;
        }
        let mut path: Vec<(bool, u32)> = Vec::new();
        let mut cur = root;
        while let Some((l, r)) = self.branch_parts(cur) {
            let l_len = self.len(l);
            if idx < l_len {
                path.push((true, r));
                cur = l;
            } else {
                idx -= l_len;
                path.push((false, l));
                cur = r;
            }
        }
        let mut acc = match self.nodes.get(cur as usize)? {
            PSeqNode::Leaf(xs) => {
                let mut next = xs.clone();
                *next.get_mut(idx)? = val;
                self.alloc_leaf(next)
            }
            PSeqNode::Branch { .. } => return None,
        };
        while let Some((went_left, sib)) = path.pop() {
            acc = if went_left {
                self.alloc_branch(acc, sib)
            } else {
                self.alloc_branch(sib, acc)
            };
        }
        Some(acc)
    }

    /// Splits `root` at `at` into `(prefix[0..at], suffix[at..])` in `O(log n)` time.
    fn split(&mut self, root: u32, mut at: usize) -> (u32, u32) {
        let total = self.len(root);
        if at == 0 {
            return (EMPTY_SEQ, root);
        }
        if at >= total {
            return (root, EMPTY_SEQ);
        }
        let mut lefts: Vec<u32> = Vec::new();
        let mut rights: Vec<u32> = Vec::new();
        let mut cur = root;
        while let Some((l, r)) = self.branch_parts(cur) {
            let l_len = self.len(l);
            if at < l_len {
                rights.push(r);
                cur = l;
            } else if at > l_len {
                lefts.push(l);
                at -= l_len;
                cur = r;
            } else {
                lefts.push(l);
                rights.push(r);
                cur = EMPTY_SEQ;
                break;
            }
        }
        let (mut l_acc, mut r_acc) = if let Some(PSeqNode::Leaf(xs)) = self.nodes.get(cur as usize)
        {
            let lp = xs[..at].to_vec();
            let rp = xs[at..].to_vec();
            (self.alloc_leaf(lp), self.alloc_leaf(rp))
        } else {
            (EMPTY_SEQ, EMPTY_SEQ)
        };
        while let Some(l) = lefts.pop() {
            l_acc = self.concat(l, l_acc);
        }
        while let Some(r) = rights.pop() {
            r_acc = self.concat(r_acc, r);
        }
        (l_acc, r_acc)
    }

    /// Returns `root[lo..hi]` in `O(log n)` time.
    pub(crate) fn slice(&mut self, root: u32, lo: usize, hi: usize) -> u32 {
        if lo >= hi || root == EMPTY_SEQ {
            return EMPTY_SEQ;
        }
        let (_, tail) = self.split(root, lo);
        let (mid, _) = self.split(tail, hi - lo);
        mid
    }

    /// Flattens `root` into an owned `Vec<T>` iteratively in `O(n)` time.
    #[must_use]
    pub(crate) fn to_vec(&self, root: u32) -> Vec<T> {
        let total = self.len(root);
        let mut out = Vec::with_capacity(total);
        if root == EMPTY_SEQ {
            return out;
        }
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            match self.nodes.get(id as usize) {
                Some(PSeqNode::Leaf(xs)) => out.extend_from_slice(xs),
                Some(PSeqNode::Branch { left, right, .. }) => {
                    stack.push(*right);
                    stack.push(*left);
                }
                None => {}
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pseq_avl_rotations_and_edge_cases() {
        let mut arena: PSeqArena<u32, 4> = PSeqArena::default();
        assert_eq!(arena.len(EMPTY_SEQ), 0);
        assert_eq!(arena.len(999), 0);
        assert_eq!(arena.height(EMPTY_SEQ), 0);
        assert_eq!(arena.height(999), 0);
        assert_eq!(arena.alloc_leaf(Vec::new()), EMPTY_SEQ);
        assert_eq!(arena.build_from_vec(Vec::new()), EMPTY_SEQ);
        assert!(arena.to_vec(EMPTY_SEQ).is_empty());
        assert_eq!(arena.get(EMPTY_SEQ, 0), None);
        assert_eq!(arena.pop(EMPTY_SEQ), None);
        assert_eq!(arena.slice(EMPTY_SEQ, 0, 1), EMPTY_SEQ);

        let one = arena.push(EMPTY_SEQ, 42);
        assert_eq!(arena.alloc_branch(EMPTY_SEQ, one), one);
        assert_eq!(arena.alloc_branch(one, EMPTY_SEQ), one);
        assert_eq!(arena.balance(EMPTY_SEQ, one), one);
        assert_eq!(arena.balance(one, EMPTY_SEQ), one);
        assert_eq!(arena.concat(EMPTY_SEQ, one), one);
        assert_eq!(arena.concat(one, EMPTY_SEQ), one);
        assert_eq!(arena.slice(one, 1, 0), EMPTY_SEQ);
        assert_eq!(arena.pop(one), Some((EMPTY_SEQ, 42)));

        // Build left-heavy & right-heavy trees to hit LL, LR, RR, RL rotations.
        let big = arena.build_from_vec((0..25).collect());
        let tail = arena.build_from_vec(vec![99]);
        let lr_joined = arena.concat(big, tail);
        let rl_joined = arena.concat(tail, big);
        assert_eq!(arena.len(lr_joined), 26);
        assert_eq!(arena.get(lr_joined, 25), Some(&99));
        assert_eq!(arena.get(lr_joined, 26), None);
        assert_eq!(arena.len(rl_joined), 26);
        assert_eq!(arena.get(rl_joined, 0), Some(&99));

        // Force LR and RL double rotations directly via balance().
        let a = arena.alloc_leaf(vec![1]);
        let b = arena.alloc_leaf(vec![2]);
        let c = arena.alloc_leaf(vec![3]);
        let d = arena.alloc_leaf(vec![4]);
        let deep_right = arena.alloc_branch(b, c);
        let lr_left = arena.alloc_branch(a, deep_right);
        let balanced_lr = arena.balance(lr_left, d);
        assert_eq!(arena.to_vec(balanced_lr), vec![1, 2, 3, 4]);
        let ll_left = arena.alloc_branch(deep_right, a);
        let balanced_ll = arena.balance(ll_left, d);
        assert_eq!(arena.to_vec(balanced_ll), vec![2, 3, 1, 4]);
        let rl_right = arena.alloc_branch(deep_right, d);
        let balanced_rl = arena.balance(a, rl_right);
        assert_eq!(arena.to_vec(balanced_rl), vec![1, 2, 3, 4]);

        // Test set on both left and right branches + exact-boundary split.
        let updated = arena.set(big, 20, 777);
        assert!(updated.is_some());
        if let Some(u) = updated {
            assert_eq!(arena.get(u, 20), Some(&777));
            assert_eq!(arena.get(u, 0), Some(&0));
        }
        assert_eq!(arena.set(big, 99, 0), None);
        let sliced = arena.slice(big, 8, 16);
        assert_eq!(arena.to_vec(sliced), (8..16).collect::<Vec<u32>>());
        let popped = arena.pop(big);
        assert!(popped.is_some());
        if let Some((r, last)) = popped {
            assert_eq!(last, 24);
            assert_eq!(arena.len(r), 24);
        }
    }
}
