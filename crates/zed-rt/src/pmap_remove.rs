//! Iterative AVL removal (`pmap_remove` / `tree_wrapper_remove`) with Perceus
//! refcount-1 in-place reuse and single-owner spine detachment.

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::PMapNodeBody;
use crate::pmap::{MAX_AVL_DEPTH, PathStep};
use crate::word::Word;

impl RtHeap {
    /// Clears the parent pointer slot holding `path[d].ptr` to `Word::unit()`
    /// so `path[d].ptr` has no aliased parent during in-place rebalancing.
    pub(crate) fn detach_unique_slot(
        &mut self,
        wrapper_ptr: NonNull<RcHeader>,
        path: &[PathStep],
        d: usize,
    ) {
        if d == 0 {
            self.words_slice_mut_raw(wrapper_ptr, 1)[0] = Word::unit();
        } else {
            let parent = path[d - 1];
            let b = self.pmap_node_mut(parent.ptr);
            if parent.went_left {
                b.left = Word::unit();
            } else {
                b.right = Word::unit();
            }
        }
    }

    /// Removes `key` from `old`, returning `(new_map, removed_value)`.
    ///
    /// Consumes one ownership reference to `old` on `Ok`; any `Some(v)` is owned by
    /// the caller. When `key` is absent, returns `(old, None)` with zero allocations.
    pub(crate) fn pmap_remove_inner(
        &mut self,
        old: Word,
        key: Word,
    ) -> Result<(Word, Option<Word>), RtError> {
        if self.is_flat_map_word(old) {
            return self.flat_map_remove_inner(old, key);
        }
        self.tree_wrapper_remove(old, ObjTag::PMap, key)
    }

    /// Computes the longest prefix of `path` where in-place removal and any triggered AVL
    /// rebalancing are guaranteed to perform strictly zero heap allocations.
    fn compute_remove_safe_prefix(&self, wrapper_unique: bool, path: &[PathStep]) -> usize {
        if !wrapper_unique {
            return 0;
        }
        let mut safe = 0usize;
        for &step in path {
            if !self.is_unique_ptr(step.ptr) {
                break;
            }
            let b = self.pmap_node_ref(step.ptr);
            let sibling = if step.went_left { b.right } else { b.left };
            if !self.is_rot_sibling_unique(sibling, !step.went_left) {
                break;
            }
            safe += 1;
        }
        safe
    }

    pub(crate) fn tree_wrapper_remove(
        &mut self,
        old: Word,
        tag: ObjTag,
        key: Word,
    ) -> Result<(Word, Option<Word>), RtError> {
        let (wrapper_ptr, root) = self.tree_wrapper_root(old, tag)?;
        self.validate_orderable_key(key)?;
        let wrapper_unique = self.is_unique_ptr(wrapper_ptr);
        let mut path = [PathStep {
            ptr: wrapper_ptr,
            went_left: false,
        }; MAX_AVL_DEPTH];
        let (depth, _, found_ptr) = self.find_avl_path(root, key, wrapper_unique, &mut path)?;
        let Some(target_ptr) = found_ptr else {
            return Ok((old, None));
        };
        let safe_prefix = self.compute_remove_safe_prefix(wrapper_unique, &path[..depth]);
        let target_body = *self.pmap_node_ref(target_ptr);
        let removed_val = target_body.val;
        self.retain_live(removed_val);
        let target_unique = wrapper_unique
            && safe_prefix == depth
            && self.is_unique_ptr(target_ptr)
            && (target_body.left.is_unit()
                || target_body.right.is_unit()
                || self.is_rot_sibling_unique(target_body.left, true));
        let child = match self.remove_found_node(
            wrapper_ptr,
            &path[..depth],
            target_ptr,
            target_body,
            target_unique,
        ) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(removed_val);
                return Err(err);
            }
        };
        let new_root =
            match self.rebuild_path_up(wrapper_ptr, &path[..depth], safe_prefix, child, -1) {
                Ok(r) => r,
                Err(err) => {
                    self.release_live(removed_val);
                    return Err(err);
                }
            };
        if wrapper_unique {
            let old_root = self.words_slice_raw(wrapper_ptr, 1)[0];
            if old_root != new_root {
                self.words_slice_mut_raw(wrapper_ptr, 1)[0] = new_root;
                self.bump_reuse_count();
                self.release_live(old_root);
            }
            return Ok((old, Some(removed_val)));
        }
        let fresh = match self.alloc_tree_wrapper(tag, new_root) {
            Ok(w) => w,
            Err(err) => {
                self.release_live(removed_val);
                return Err(err);
            }
        };
        self.release_live(old);
        Ok((fresh, Some(removed_val)))
    }

    fn remove_found_node(
        &mut self,
        wrapper_ptr: NonNull<RcHeader>,
        path: &[PathStep],
        target_ptr: NonNull<RcHeader>,
        b: PMapNodeBody,
        node_unique: bool,
    ) -> Result<Word, RtError> {
        if b.left.is_unit() {
            self.retain_live(b.right);
            return Ok(b.right);
        }
        let Some(right_ptr) = Self::opt_ptr(b.right) else {
            self.retain_live(b.left);
            return Ok(b.left);
        };
        let can_reuse_right = node_unique && self.is_pop_min_zero_alloc(right_ptr);
        if can_reuse_right {
            self.pmap_node_mut(target_ptr).right = Word::unit();
        }
        let (succ_k, succ_v, new_right) = self.avl_pop_min(right_ptr, can_reuse_right)?;
        if node_unique {
            self.detach_unique_slot(wrapper_ptr, path, path.len());
            let (old_k, old_v, old_r) = {
                let m = self.pmap_node_mut(target_ptr);
                let prev = (m.key, m.val, m.right);
                m.key = succ_k;
                m.val = succ_v;
                m.right = new_right;
                prev
            };
            self.refresh_pmap_node_meta(target_ptr);
            self.bump_reuse_count();
            self.release_live(old_k);
            self.release_live(old_v);
            if old_r != new_right && !can_reuse_right {
                self.release_live(old_r);
            }
            return self.avl_balance_owned(target_ptr);
        }
        self.retain_live(b.left);
        let built = self.alloc_pmap_node_ptr_owned(succ_k, succ_v, b.left, new_right)?;
        self.avl_balance_owned(built)
    }
}
