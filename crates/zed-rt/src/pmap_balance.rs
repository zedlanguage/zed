//! Iterative AVL balancing, rotations (with Perceus in-place reuse), `avl_pop_min`,
//! and height-balanced `avl_join_owned` / `avl_join2_owned`.

use std::ptr::NonNull;

use crate::heap::{RcHeader, RtError, RtHeap};
use crate::pmap::{MAX_AVL_DEPTH, PathStep};
use crate::word::Word;

impl RtHeap {
    #[inline]
    fn balance_factor(&self, ptr: NonNull<RcHeader>) -> i32 {
        let b = self.pmap_node_ref(ptr);
        let lh = self.pmap_node_meta(b.left).1 as i32;
        let rh = self.pmap_node_meta(b.right).1 as i32;
        lh - rh
    }

    /// Returns `true` iff rebalancing when `sibling` is the taller side can run in place
    /// with strictly zero allocations (both `sibling` and its inner grandchild, if present,
    /// have `refcount == 1`).
    pub(crate) fn is_rot_sibling_unique(&self, sibling: Word, is_left_sibling: bool) -> bool {
        let Some(s_ptr) = Self::opt_ptr(sibling) else {
            return true;
        };
        if !self.is_unique_ptr(s_ptr) {
            return false;
        }
        let sb = self.pmap_node_ref(s_ptr);
        let inner = if is_left_sibling { sb.right } else { sb.left };
        match Self::opt_ptr(inner) {
            Some(g_ptr) => self.is_unique_ptr(g_ptr),
            None => true,
        }
    }

    /// Returns `true` iff `avl_pop_min(root_ptr, true)` is guaranteed to execute with
    /// strictly zero allocations (every node on the left spine and its right rebalancing
    /// sibling/inner-grandchild has `refcount == 1`).
    pub(crate) fn is_pop_min_zero_alloc(&self, root_ptr: NonNull<RcHeader>) -> bool {
        let mut cur = root_ptr;
        loop {
            if !self.is_unique_ptr(cur) {
                return false;
            }
            let b = self.pmap_node_ref(cur);
            let Some(left_ptr) = Self::opt_ptr(b.left) else {
                return true;
            };
            if !self.is_rot_sibling_unique(b.right, false) {
                return false;
            }
            cur = left_ptr;
        }
    }

    /// Rebalances an owned `PMapNode` (`refcount == 1`) whose children satisfy `|h_l - h_r| <= 2`.
    ///
    /// Detaches the rotated child from `ptr` before inner double-rotations so uniquely owned
    /// trees (`rc == 1`) rebalance in place with strictly **zero** heap allocations.
    pub(crate) fn avl_balance_owned(&mut self, ptr: NonNull<RcHeader>) -> Result<Word, RtError> {
        let bf = self.balance_factor(ptr);
        if bf > 1 {
            let left = self.pmap_node_ref(ptr).left;
            if let Some(mut left_ptr) = Self::opt_ptr(left) {
                if self.balance_factor(left_ptr) < 0 {
                    // Transfer `ptr`'s owned reference to `left_ptr` without bumping its refcount.
                    self.pmap_node_mut(ptr).left = Word::unit();
                    left_ptr = match self.avl_rotate_left_owned(left_ptr) {
                        Ok(p) => p,
                        Err(err) => {
                            self.release_live(Self::word_from_ptr(ptr));
                            return Err(err);
                        }
                    };
                    self.pmap_node_mut(ptr).left = Self::word_from_ptr(left_ptr);
                    self.refresh_pmap_node_meta(ptr);
                }
                return self
                    .avl_rotate_right_owned(ptr, left_ptr)
                    .map(Self::word_from_ptr);
            }
        }
        if bf < -1 {
            let right = self.pmap_node_ref(ptr).right;
            if let Some(mut right_ptr) = Self::opt_ptr(right) {
                if self.balance_factor(right_ptr) > 0 {
                    // Transfer `ptr`'s owned reference to `right_ptr` without bumping its refcount.
                    self.pmap_node_mut(ptr).right = Word::unit();
                    right_ptr = match self.avl_rotate_right_owned_auto(right_ptr) {
                        Ok(p) => p,
                        Err(err) => {
                            self.release_live(Self::word_from_ptr(ptr));
                            return Err(err);
                        }
                    };
                    self.pmap_node_mut(ptr).right = Self::word_from_ptr(right_ptr);
                    self.refresh_pmap_node_meta(ptr);
                }
                return self
                    .avl_rotate_left_owned_pair(ptr, right_ptr)
                    .map(Self::word_from_ptr);
            }
        }
        Ok(Self::word_from_ptr(ptr))
    }

    fn avl_rotate_right_owned_auto(
        &mut self,
        y_ptr: NonNull<RcHeader>,
    ) -> Result<NonNull<RcHeader>, RtError> {
        let Some(x_ptr) = Self::opt_ptr(self.pmap_node_ref(y_ptr).left) else {
            return Ok(y_ptr);
        };
        self.avl_rotate_right_owned(y_ptr, x_ptr)
    }

    fn avl_rotate_right_owned(
        &mut self,
        y_ptr: NonNull<RcHeader>,
        x_ptr: NonNull<RcHeader>,
    ) -> Result<NonNull<RcHeader>, RtError> {
        let y = Self::word_from_ptr(y_ptr);
        let yb = *self.pmap_node_ref(y_ptr);
        let xb = *self.pmap_node_ref(x_ptr);
        if self.is_unique_ptr(y_ptr) && self.is_unique_ptr(x_ptr) {
            self.pmap_node_mut(y_ptr).left = xb.right;
            self.refresh_pmap_node_meta(y_ptr);
            self.pmap_node_mut(x_ptr).right = y;
            self.refresh_pmap_node_meta(x_ptr);
            self.bump_reuse_count();
            return Ok(x_ptr);
        }
        self.retain_live(yb.key);
        self.retain_live(yb.val);
        self.retain_live(xb.right);
        self.retain_live(yb.right);
        let new_y = match self.alloc_pmap_node_owned(yb.key, yb.val, xb.right, yb.right) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(y);
                return Err(err);
            }
        };
        self.retain_live(xb.key);
        self.retain_live(xb.val);
        self.retain_live(xb.left);
        let new_x = match self.alloc_pmap_node_ptr_owned(xb.key, xb.val, xb.left, new_y) {
            Ok(p) => p,
            Err(err) => {
                self.release_live(y);
                return Err(err);
            }
        };
        self.release_live(y);
        Ok(new_x)
    }

    fn avl_rotate_left_owned(
        &mut self,
        x_ptr: NonNull<RcHeader>,
    ) -> Result<NonNull<RcHeader>, RtError> {
        let Some(y_ptr) = Self::opt_ptr(self.pmap_node_ref(x_ptr).right) else {
            return Ok(x_ptr);
        };
        self.avl_rotate_left_owned_pair(x_ptr, y_ptr)
    }

    fn avl_rotate_left_owned_pair(
        &mut self,
        x_ptr: NonNull<RcHeader>,
        y_ptr: NonNull<RcHeader>,
    ) -> Result<NonNull<RcHeader>, RtError> {
        let x = Self::word_from_ptr(x_ptr);
        let xb = *self.pmap_node_ref(x_ptr);
        let yb = *self.pmap_node_ref(y_ptr);
        if self.is_unique_ptr(x_ptr) && self.is_unique_ptr(y_ptr) {
            self.pmap_node_mut(x_ptr).right = yb.left;
            self.refresh_pmap_node_meta(x_ptr);
            self.pmap_node_mut(y_ptr).left = x;
            self.refresh_pmap_node_meta(y_ptr);
            self.bump_reuse_count();
            return Ok(y_ptr);
        }
        self.retain_live(xb.key);
        self.retain_live(xb.val);
        self.retain_live(xb.left);
        self.retain_live(yb.left);
        let new_x = match self.alloc_pmap_node_owned(xb.key, xb.val, xb.left, yb.left) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(x);
                return Err(err);
            }
        };
        self.retain_live(yb.key);
        self.retain_live(yb.val);
        self.retain_live(yb.right);
        let new_y = match self.alloc_pmap_node_ptr_owned(yb.key, yb.val, new_x, yb.right) {
            Ok(p) => p,
            Err(err) => {
                self.release_live(x);
                return Err(err);
            }
        };
        self.release_live(x);
        Ok(new_y)
    }

    /// Removes and returns the minimum `(key, val, remaining_tree)` of non-empty `root_ptr`.
    ///
    /// When `can_reuse` is `true`, caller guarantees [`Self::is_pop_min_zero_alloc`] holds
    /// so every spine node and rebalancing rotation runs in place with strictly 0 allocations.
    /// When `can_reuse` is `false`, borrows `root_ptr` without mutating or consuming it.
    pub(crate) fn avl_pop_min(
        &mut self,
        root_ptr: NonNull<RcHeader>,
        can_reuse: bool,
    ) -> Result<(Word, Word, Word), RtError> {
        let mut spine = [root_ptr; MAX_AVL_DEPTH];
        let mut depth = 0usize;
        let mut cur_ptr = root_ptr;
        while let Some(left_ptr) = Self::opt_ptr(self.pmap_node_ref(cur_ptr).left) {
            spine[depth] = cur_ptr;
            depth += 1;
            cur_ptr = left_ptr;
        }
        let min_b = *self.pmap_node_ref(cur_ptr);
        self.retain_live(min_b.key);
        self.retain_live(min_b.val);
        self.retain_live(min_b.right);
        if can_reuse && depth == 0 {
            self.release_live(Self::word_from_ptr(root_ptr));
            return Ok((min_b.key, min_b.val, min_b.right));
        }
        let mut child = min_b.right;
        let mut d = depth;
        while d > 0 {
            d -= 1;
            let n_ptr = spine[d];
            let next = if can_reuse {
                if d > 0 {
                    self.pmap_node_mut(spine[d - 1]).left = Word::unit();
                }
                let prev = {
                    let m = self.pmap_node_mut(n_ptr);
                    let p = m.left;
                    m.left = child;
                    p
                };
                self.refresh_pmap_node_meta(n_ptr);
                self.bump_reuse_count();
                self.release_live(prev);
                self.avl_balance_owned(n_ptr)
            } else {
                let b = *self.pmap_node_ref(n_ptr);
                self.retain_live(b.key);
                self.retain_live(b.val);
                self.retain_live(b.right);
                self.alloc_pmap_node_ptr_owned(b.key, b.val, child, b.right)
                    .and_then(|p| self.avl_balance_owned(p))
            };
            match next {
                Ok(n) => child = n,
                Err(err) => {
                    self.release_live(min_b.key);
                    self.release_live(min_b.val);
                    return Err(err);
                }
            }
        }
        Ok((min_b.key, min_b.val, child))
    }

    /// Joins two owned AVL trees `left` and `right` around owned `(key, val)` in
    /// `O(|h_l - h_r| + 1)` time iteratively. Releases all inputs on OOM.
    pub(crate) fn avl_join_owned(
        &mut self,
        left: Word,
        key: Word,
        val: Word,
        right: Word,
    ) -> Result<Word, RtError> {
        let lh = self.pmap_node_meta(left).1;
        let rh = self.pmap_node_meta(right).1;
        if lh > rh + 1
            && let Some(left_ptr) = Self::opt_ptr(left)
        {
            return self.avl_join_left_tall(left, left_ptr, key, val, right, rh);
        }
        if rh > lh + 1
            && let Some(right_ptr) = Self::opt_ptr(right)
        {
            return self.avl_join_right_tall(left, key, val, right, right_ptr, lh);
        }
        self.alloc_pmap_node_owned(key, val, left, right)
    }

    fn avl_join_left_tall(
        &mut self,
        left: Word,
        left_ptr: NonNull<RcHeader>,
        key: Word,
        val: Word,
        right: Word,
        rh: u32,
    ) -> Result<Word, RtError> {
        let mut spine = [left_ptr; MAX_AVL_DEPTH];
        let mut depth = 0usize;
        let mut cur = left;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let b = self.pmap_node_ref(ptr);
            if b.height <= rh + 1 {
                break;
            }
            spine[depth] = ptr;
            depth += 1;
            cur = b.right;
        }
        self.retain_live(cur);
        let mut acc = match self.alloc_pmap_node_owned(key, val, cur, right) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(left);
                return Err(err);
            }
        };
        let mut d = depth;
        while d > 0 {
            d -= 1;
            let b = *self.pmap_node_ref(spine[d]);
            self.retain_live(b.key);
            self.retain_live(b.val);
            self.retain_live(b.left);
            match self
                .alloc_pmap_node_ptr_owned(b.key, b.val, b.left, acc)
                .and_then(|p| self.avl_balance_owned(p))
            {
                Ok(n) => acc = n,
                Err(err) => {
                    self.release_live(left);
                    return Err(err);
                }
            }
        }
        self.release_live(left);
        Ok(acc)
    }

    fn avl_join_right_tall(
        &mut self,
        left: Word,
        key: Word,
        val: Word,
        right: Word,
        right_ptr: NonNull<RcHeader>,
        lh: u32,
    ) -> Result<Word, RtError> {
        let mut spine = [right_ptr; MAX_AVL_DEPTH];
        let mut depth = 0usize;
        let mut cur = right;
        while let Some(ptr) = Self::opt_ptr(cur) {
            let b = self.pmap_node_ref(ptr);
            if b.height <= lh + 1 {
                break;
            }
            spine[depth] = ptr;
            depth += 1;
            cur = b.left;
        }
        self.retain_live(cur);
        let mut acc = match self.alloc_pmap_node_owned(key, val, left, cur) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(right);
                return Err(err);
            }
        };
        let mut d = depth;
        while d > 0 {
            d -= 1;
            let b = *self.pmap_node_ref(spine[d]);
            self.retain_live(b.key);
            self.retain_live(b.val);
            self.retain_live(b.right);
            match self
                .alloc_pmap_node_ptr_owned(b.key, b.val, acc, b.right)
                .and_then(|p| self.avl_balance_owned(p))
            {
                Ok(n) => acc = n,
                Err(err) => {
                    self.release_live(right);
                    return Err(err);
                }
            }
        }
        self.release_live(right);
        Ok(acc)
    }

    /// Joins two owned AVL trees without a middle pivot (`keys(left) < keys(right)`).
    pub(crate) fn avl_join2_owned(&mut self, left: Word, right: Word) -> Result<Word, RtError> {
        if left.is_unit() {
            return Ok(right);
        }
        let Some(right_ptr) = Self::opt_ptr(right) else {
            return Ok(left);
        };
        let (k, v, rest_right) = match self.avl_pop_min(right_ptr, false) {
            Ok(parts) => parts,
            Err(err) => {
                self.release_live(left);
                self.release_live(right);
                return Err(err);
            }
        };
        self.release_live(right);
        self.avl_join_owned(left, k, v, rest_right)
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn rebuild_shared_step(
        &mut self,
        step: PathStep,
        child: Word,
        rebalance: bool,
    ) -> Result<Word, RtError> {
        let b = *self.pmap_node_ref(step.ptr);
        let (l, r) = if step.went_left {
            self.retain_live(b.right);
            (child, b.right)
        } else {
            self.retain_live(b.left);
            (b.left, child)
        };
        self.retain_live(b.key);
        self.retain_live(b.val);
        let updated = self.alloc_pmap_node_ptr_owned(b.key, b.val, l, r)?;
        if rebalance {
            self.avl_balance_owned(updated)
        } else {
            Ok(Self::word_from_ptr(updated))
        }
    }

    pub(crate) fn tree_kth(&self, mut node: Word, mut rank: u64) -> Result<(Word, Word), RtError> {
        let total = self.pmap_node_meta(node).0;
        if rank >= total {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(rank).unwrap_or(usize::MAX),
                len: usize::try_from(total).unwrap_or(usize::MAX),
            });
        }
        while let Some(ptr) = Self::opt_ptr(node) {
            let b = *self.pmap_node_ref(ptr);
            let left_sz = self.pmap_node_meta(b.left).0;
            if rank < left_sz {
                node = b.left;
            } else if rank == left_sz {
                return Ok((b.key, b.val));
            } else {
                rank -= left_sz + 1;
                node = b.right;
            }
        }
        Err(RtError::OutOfBounds {
            index: usize::try_from(rank).unwrap_or(usize::MAX),
            len: 0,
        })
    }
}
