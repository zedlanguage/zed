//! Iterative Perceus-reusing `O(n)` sequence reversal, zero-clone unique drain,
//! and stable equal-run reversal helpers for [`Seq`].

use std::cmp::Ordering;

use crate::pam_monoid::AugMonoid;
use crate::pam_node::{
    NodePtr, OptNode, alloc_node, is_unique_ptr, node_mut, node_ref, record_reuse_opt,
    refresh_node, release_opt, unpack_unique_node,
};
use crate::pam_types::{PamBudget, PamError};
use crate::seq::Seq;
use crate::seq_order::SeqError;

enum RevTask<V, M: AugMonoid<(), V>> {
    Visit {
        node: OptNode<(), V, M>,
        owned: bool,
    },
    FinishUnique(NodePtr<(), V, M>),
    FinishShared(NodePtr<(), V, M>),
    Release(NodePtr<(), V, M>),
}

struct ReverseGuard<'a, 'b, V, M: AugMonoid<(), V>> {
    tasks: Vec<RevTask<V, M>>,
    built: Vec<OptNode<(), V, M>>,
    budget: &'a mut Option<&'b mut PamBudget>,
}

impl<V, M: AugMonoid<(), V>> Drop for ReverseGuard<'_, '_, V, M> {
    fn drop(&mut self) {
        for node in std::mem::take(&mut self.built) {
            release_opt(node, self.budget);
        }
        for task in std::mem::take(&mut self.tasks) {
            match task {
                RevTask::Visit { node, owned: true } => release_opt(node, self.budget),
                RevTask::FinishUnique(ptr) | RevTask::Release(ptr) => {
                    release_opt(Some(ptr), self.budget);
                }
                RevTask::Visit { owned: false, .. } | RevTask::FinishShared(_) => {}
            }
        }
    }
}

/// Iteratively reverses a `WB(3, 2)` tree in `O(n)` time, mutating uniquely
/// owned (`rc == 1`) nodes in place (`0` allocations) and copy-on-writing
/// shared subtrees while refreshing monoid summaries in strict new order.
pub(crate) fn reverse_raw<V, M>(
    first: NodePtr<(), V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<(), V, M>, PamError>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let mut guard = ReverseGuard {
        tasks: vec![RevTask::Visit {
            node: Some(first),
            owned: true,
        }],
        built: Vec::new(),
        budget,
    };
    while let Some(task) = guard.tasks.pop() {
        match task {
            RevTask::Visit { node: None, .. } => guard.built.push(None),
            RevTask::Visit {
                node: Some(ptr),
                owned,
            } => push_reverse_children(&mut guard, ptr, owned),
            RevTask::FinishUnique(ptr) => finish_unique_reverse(&mut guard, ptr),
            RevTask::FinishShared(orig) => finish_shared_reverse(&mut guard, orig)?,
            RevTask::Release(ptr) => release_opt(Some(ptr), guard.budget),
        }
    }
    Ok(guard.built.pop().flatten())
}

fn push_reverse_children<V, M: AugMonoid<(), V>>(
    guard: &mut ReverseGuard<'_, '_, V, M>,
    ptr: NodePtr<(), V, M>,
    owned: bool,
) {
    if owned && is_unique_ptr(ptr) {
        let (old_left, old_right) = {
            let m = node_mut(ptr);
            (m.left.take(), m.right.take())
        };
        guard.tasks.push(RevTask::FinishUnique(ptr));
        guard.tasks.push(RevTask::Visit {
            node: old_left,
            owned: true,
        });
        guard.tasks.push(RevTask::Visit {
            node: old_right,
            owned: true,
        });
    } else {
        let (old_left, old_right) = {
            let n = node_ref(ptr);
            (n.left, n.right)
        };
        if owned {
            // Keep `Release(ptr)` beneath `FinishShared(ptr)` so `ReverseGuard::drop`
            // still releases `ptr` if `V::clone()` or `AugMonoid` panics on `ptr`.
            guard.tasks.push(RevTask::Release(ptr));
        }
        guard.tasks.push(RevTask::FinishShared(ptr));
        guard.tasks.push(RevTask::Visit {
            node: old_left,
            owned: false,
        });
        guard.tasks.push(RevTask::Visit {
            node: old_right,
            owned: false,
        });
    }
}

fn finish_unique_reverse<V, M: AugMonoid<(), V>>(
    guard: &mut ReverseGuard<'_, '_, V, M>,
    ptr: NodePtr<(), V, M>,
) {
    let new_right = guard.built.pop().flatten();
    let new_left = guard.built.pop().flatten();
    {
        let m = node_mut(ptr);
        m.left = new_left;
        m.right = new_right;
    }
    // Register `ptr` (with attached children) BEFORE `refresh_node` invokes
    // user monoid callbacks so `ReverseGuard::drop` releases the subtree on unwind.
    guard.built.push(Some(ptr));
    refresh_node(ptr);
    record_reuse_opt(guard.budget);
}

fn finish_shared_reverse<V: Clone, M: AugMonoid<(), V>>(
    guard: &mut ReverseGuard<'_, '_, V, M>,
    orig: NodePtr<(), V, M>,
) -> Result<(), PamError> {
    let val = node_ref(orig).val.clone();
    let new_right = guard.built.pop().flatten();
    let new_left = guard.built.pop().flatten();
    let built = alloc_node((), val, new_left, new_right, guard.budget)?;
    guard.built.push(Some(built));
    Ok(())
}

enum DrainTask<V, M: AugMonoid<(), V>> {
    Visit {
        node: OptNode<(), V, M>,
        owned: bool,
    },
    EmitUnique(V),
    EmitShared(NodePtr<(), V, M>),
    Release(NodePtr<(), V, M>),
}

struct DrainGuard<'a, 'b, V, M: AugMonoid<(), V>> {
    tasks: Vec<DrainTask<V, M>>,
    budget: &'a mut Option<&'b mut PamBudget>,
}

impl<V, M: AugMonoid<(), V>> Drop for DrainGuard<'_, '_, V, M> {
    fn drop(&mut self) {
        for task in std::mem::take(&mut self.tasks) {
            match task {
                DrainTask::Visit { node, owned: true } => release_opt(node, self.budget),
                DrainTask::Release(ptr) => release_opt(Some(ptr), self.budget),
                DrainTask::Visit { owned: false, .. }
                | DrainTask::EmitUnique(_)
                | DrainTask::EmitShared(_) => {}
            }
        }
    }
}

/// Iteratively drains an owned tree in order into `Vec<V>`, moving values out
/// of uniquely owned (`rc == 1`) nodes without cloning and releasing shells
/// immediately before the caller allocates a replacement tree.
pub(crate) fn drain_into_vec<V, M>(
    root: OptNode<(), V, M>,
    len: u64,
    budget: &mut Option<&mut PamBudget>,
) -> Vec<V>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let mut out = Vec::with_capacity(usize::try_from(len).unwrap_or(0));
    let mut guard = DrainGuard {
        tasks: vec![DrainTask::Visit {
            node: root,
            owned: true,
        }],
        budget,
    };
    while let Some(task) = guard.tasks.pop() {
        match task {
            DrainTask::Visit { node: None, .. } => {}
            DrainTask::Visit {
                node: Some(ptr),
                owned,
            } => {
                if owned && is_unique_ptr(ptr) {
                    let u = unpack_unique_node(ptr, guard.budget);
                    guard.tasks.push(DrainTask::Visit {
                        node: u.right,
                        owned: true,
                    });
                    guard.tasks.push(DrainTask::EmitUnique(u.val));
                    guard.tasks.push(DrainTask::Visit {
                        node: u.left,
                        owned: true,
                    });
                } else {
                    let (left, right) = {
                        let n = node_ref(ptr);
                        (n.left, n.right)
                    };
                    if owned {
                        guard.tasks.push(DrainTask::Release(ptr));
                    }
                    guard.tasks.push(DrainTask::Visit {
                        node: right,
                        owned: false,
                    });
                    guard.tasks.push(DrainTask::EmitShared(ptr));
                    guard.tasks.push(DrainTask::Visit {
                        node: left,
                        owned: false,
                    });
                }
            }
            DrainTask::EmitUnique(val) => out.push(val),
            DrainTask::EmitShared(ptr) => out.push(node_ref(ptr).val.clone()),
            DrainTask::Release(ptr) => release_opt(Some(ptr), guard.budget),
        }
    }
    out
}

#[inline]
pub(crate) fn orient_cmp(cmp: Ordering, ascending: bool) -> Ordering {
    if ascending { cmp } else { cmp.reverse() }
}

/// Reverses `elems` in `O(n)` time while restoring original relative order
/// inside each contiguous equal-key run (`SortStrategy::ReverseStableRuns`).
///
/// Returns `true` iff at least one adjacent pair compared `Ordering::Equal`.
pub(crate) fn reverse_preserving_runs<V>(
    elems: &mut [V],
    ascending: bool,
    cmp: &mut dyn FnMut(&V, &V) -> Result<Ordering, SeqError>,
) -> Result<bool, SeqError> {
    elems.reverse();
    let n = elems.len();
    let mut had_ties = false;
    let mut i = 0usize;
    while i + 1 < n {
        let mut j = i + 1;
        while j < n && orient_cmp(cmp(&elems[j - 1], &elems[j])?, ascending) == Ordering::Equal {
            j += 1;
        }
        if j - i > 1 {
            elems[i..j].reverse();
            had_ties = true;
        }
        i = j;
    }
    Ok(had_ties)
}

impl<V: Clone, M: AugMonoid<(), V>> Seq<V, M> {
    /// Reverses the sequence in `O(n)` time (`O(1)` when `len <= 1`), inverting
    /// [`Self::order`] via [`OrderTag::reversed`](crate::OrderTag::reversed).
    ///
    /// When uniquely owned (`rc == 1`), mutates nodes in place with zero heap
    /// allocations while refreshing associative monoid summaries.
    pub fn reverse(self) -> Result<Self, SeqError> {
        self.reverse_budgeted(&mut None)
    }

    /// Budget-tracked [`Self::reverse`].
    pub fn reverse_budgeted(
        mut self,
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, SeqError> {
        let rev_order = self.order.reversed();
        let Some(first) = self.tree.root else {
            self.order = rev_order;
            return Ok(self);
        };
        if node_ref(first).size == 1 {
            self.order = rev_order;
            return Ok(self);
        }
        let _ = self.into_raw();
        let reversed = reverse_raw(first, budget)?;
        Ok(Self::from_raw(reversed, rev_order))
    }
}
