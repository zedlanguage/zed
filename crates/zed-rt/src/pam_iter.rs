//! Iterative zero-allocation in-order cursor [`PamIter`] and structural
//! invariant verifier for [`PamTree`].

use std::cmp::Ordering;
use std::marker::PhantomData;

use crate::pam::PamTree;
use crate::pam_monoid::{AugMonoid, combine_node_summary};
use crate::pam_node::{
    NodePtr, OptNode, node_key_ref, node_rc, node_ref, node_size, node_summary_ref, node_val_ref,
};
use crate::pam_types::{MAX_WB_DEPTH, PamOrder, is_wb_balanced};

/// Zero-allocation iterative in-order iterator over a [`PamTree`].
pub struct PamIter<'a, K, V, M: AugMonoid<K, V>> {
    stack: [OptNode<K, V, M>; MAX_WB_DEPTH],
    sp: usize,
    _marker: PhantomData<&'a PamTree<K, V, M>>,
}

impl<'a, K, V, M: AugMonoid<K, V>> PamIter<'a, K, V, M> {
    pub(crate) fn new(root: OptNode<K, V, M>) -> Self {
        let mut iter = Self {
            stack: [None; MAX_WB_DEPTH],
            sp: 0,
            _marker: PhantomData,
        };
        iter.push_left_spine(root);
        iter
    }

    #[inline]
    fn push_left_spine(&mut self, mut cur: OptNode<K, V, M>) {
        while let Some(ptr) = cur {
            self.stack[self.sp] = Some(ptr);
            self.sp += 1;
            cur = node_ref(ptr).left;
        }
    }
}

impl<'a, K, V, M: AugMonoid<K, V>> Iterator for PamIter<'a, K, V, M> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        if self.sp == 0 {
            return None;
        }
        self.sp -= 1;
        let ptr: NodePtr<K, V, M> = self.stack[self.sp]?;
        let right = node_ref(ptr).right;
        self.push_left_spine(right);
        Some((node_key_ref(ptr), node_val_ref(ptr)))
    }
}

/// Iteratively verifies every `WB(3, 2)` balance, size, monoid summary, and
/// strict ascending key-order invariant across `tree`.
pub(crate) fn verify_tree_invariants<K, V, M, O>(
    tree: &PamTree<K, V, M>,
    ord: &O,
) -> Result<(), &'static str>
where
    M: AugMonoid<K, V>,
    M::Summary: PartialEq,
    O: PamOrder<K>,
{
    let Some(first) = tree.root else {
        return Ok(());
    };
    let mut work = vec![first];
    while let Some(ptr) = work.pop() {
        let n = node_ref(ptr);
        let ls = node_size(n.left);
        let rs = node_size(n.right);
        let expected = combine_node_summary::<K, V, M>(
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
            return Err("PAM node structural or monoid invariant violated");
        }
        if let Some(r) = n.right {
            work.push(r);
        }
        if let Some(l) = n.left {
            work.push(l);
        }
    }
    let mut prev: Option<&K> = None;
    for (k, _) in tree.iter() {
        if let Some(p) = prev {
            match ord.cmp_keys(p, k) {
                Ok(Ordering::Less) => {}
                _ => return Err("strict ascending key order violated"),
            }
        }
        prev = Some(k);
    }
    Ok(())
}
