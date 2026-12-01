//! Zero-allocation iterative forward/reverse iterators and structural
//! `WB(3, 2)` invariant verifier for [`Seq`].

use std::marker::PhantomData;

use crate::pam_iter::PamIter;
use crate::pam_monoid::{AugMonoid, SizeOnly, combine_node_summary};
use crate::pam_node::{
    NodePtr, OptNode, node_rc, node_ref, node_size, node_summary_ref, node_val_ref,
};
use crate::pam_types::{MAX_WB_DEPTH, is_wb_balanced};
use crate::seq::Seq;

/// Zero-allocation iterative forward iterator over a [`Seq`].
pub struct SeqIter<'a, V, M: AugMonoid<(), V> = SizeOnly> {
    inner: PamIter<'a, (), V, M>,
    remaining: u64,
}

impl<'a, V, M: AugMonoid<(), V>> SeqIter<'a, V, M> {
    pub(crate) fn new(inner: PamIter<'a, (), V, M>, len: u64) -> Self {
        Self {
            inner,
            remaining: len,
        }
    }
}

impl<'a, V, M: AugMonoid<(), V>> Iterator for SeqIter<'a, V, M> {
    type Item = &'a V;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let (_, val) = self.inner.next()?;
        self.remaining = self.remaining.saturating_sub(1);
        Some(val)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = usize::try_from(self.remaining).unwrap_or(usize::MAX);
        (rem, Some(rem))
    }
}

impl<V, M: AugMonoid<(), V>> ExactSizeIterator for SeqIter<'_, V, M> {}

/// Zero-allocation iterative reverse iterator over a [`Seq`].
pub struct SeqRevIter<'a, V, M: AugMonoid<(), V> = SizeOnly> {
    stack: [OptNode<(), V, M>; MAX_WB_DEPTH],
    sp: usize,
    remaining: u64,
    _marker: PhantomData<&'a Seq<V, M>>,
}

impl<'a, V, M: AugMonoid<(), V>> SeqRevIter<'a, V, M> {
    pub(crate) fn new(root: OptNode<(), V, M>, len: u64) -> Self {
        let mut iter = Self {
            stack: [None; MAX_WB_DEPTH],
            sp: 0,
            remaining: len,
            _marker: PhantomData,
        };
        iter.push_right_spine(root);
        iter
    }

    #[inline]
    fn push_right_spine(&mut self, mut cur: OptNode<(), V, M>) {
        while let Some(ptr) = cur {
            self.stack[self.sp] = Some(ptr);
            self.sp += 1;
            cur = node_ref(ptr).right;
        }
    }
}

impl<'a, V, M: AugMonoid<(), V>> Iterator for SeqRevIter<'a, V, M> {
    type Item = &'a V;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.sp == 0 {
            return None;
        }
        self.sp -= 1;
        let ptr: NodePtr<(), V, M> = self.stack[self.sp]?;
        let left = node_ref(ptr).left;
        self.push_right_spine(left);
        self.remaining = self.remaining.saturating_sub(1);
        Some(node_val_ref(ptr))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = usize::try_from(self.remaining).unwrap_or(usize::MAX);
        (rem, Some(rem))
    }
}

impl<V, M: AugMonoid<(), V>> ExactSizeIterator for SeqRevIter<'_, V, M> {}

/// Iteratively verifies `WB(3, 2)` balance, subtree size, refcount, and
/// associative monoid summary invariants across every node in `root`.
pub(crate) fn verify_seq_invariants<V, M>(root: OptNode<(), V, M>) -> Result<(), &'static str>
where
    M: AugMonoid<(), V>,
    M::Summary: PartialEq,
{
    let Some(first) = root else {
        return Ok(());
    };
    let mut work = vec![first];
    while let Some(ptr) = work.pop() {
        let n = node_ref(ptr);
        let ls = node_size(n.left);
        let rs = node_size(n.right);
        let expected = combine_node_summary::<(), V, M>(
            node_summary_ref(n.left),
            &n.key,
            &n.val,
            node_summary_ref(n.right),
        );
        if node_rc(ptr) == 0
            || n.size != 1 + ls + rs
            || !is_wb_balanced(ls, rs)
            || n.summary != expected
        {
            return Err("Seq WB(3, 2) structural or monoid invariant violated");
        }
        if let Some(r) = n.right {
            work.push(r);
        }
        if let Some(l) = n.left {
            work.push(l);
        }
    }
    Ok(())
}
