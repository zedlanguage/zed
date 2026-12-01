//! Reference-counted PAM node storage, OOM-safe allocation, and iterative
//! `O(1)`-stack zero-allocation deallocation.

use std::alloc::{Layout, alloc, dealloc};
use std::ptr::NonNull;

use crate::pam_monoid::{AugMonoid, combine_node_summary};
use crate::pam_types::{PamBudget, PamError};

/// Proven upper bound on heavy-first iterative drop stack depth (`S(63) = 2^64 - 1`).
const MAX_DROP_STACK: usize = 64;

/// Internal reference-counted node of a persistent weight-balanced augmented tree.
pub(crate) struct PamNode<K, V, M: AugMonoid<K, V>> {
    pub(crate) rc: u64,
    pub(crate) size: u64,
    pub(crate) left: Option<NonNull<Self>>,
    pub(crate) right: Option<NonNull<Self>>,
    pub(crate) key: K,
    pub(crate) val: V,
    pub(crate) summary: M::Summary,
}

pub(crate) type NodePtr<K, V, M> = NonNull<PamNode<K, V, M>>;
pub(crate) type OptNode<K, V, M> = Option<NodePtr<K, V, M>>;

#[inline]
pub(crate) fn node_ref<'a, K, V, M: AugMonoid<K, V>>(
    ptr: NodePtr<K, V, M>,
) -> &'a PamNode<K, V, M> {
    #[expect(
        unsafe_code,
        reason = "borrowing immutable live PamNode metadata/payload via valid NonNull pointer"
    )]
    // SAFETY: `ptr` was allocated by `alloc_node` and remains live with `rc >= 1`.
    unsafe {
        ptr.as_ref()
    }
}

#[inline]
pub(crate) fn node_mut<'a, K, V, M: AugMonoid<K, V>>(
    mut ptr: NodePtr<K, V, M>,
) -> &'a mut PamNode<K, V, M> {
    #[expect(
        unsafe_code,
        reason = "mutably borrowing uniquely owned (rc == 1) PamNode during Perceus in-place reuse"
    )]
    // SAFETY: Caller verified `rc == 1` and holds exclusive ownership of the handle.
    unsafe {
        ptr.as_mut()
    }
}

#[inline]
pub(crate) fn node_rc<K, V, M: AugMonoid<K, V>>(ptr: NodePtr<K, V, M>) -> u64 {
    #[expect(
        unsafe_code,
        reason = "reading PamNode.rc via raw pointer without aliasing &PamNode across RC updates"
    )]
    // SAFETY: `ptr` is a live `PamNode` with `rc >= 1`.
    unsafe {
        (*ptr.as_ptr()).rc
    }
}

#[inline]
pub(crate) fn node_key_ref<'a, K, V, M: AugMonoid<K, V>>(ptr: NodePtr<K, V, M>) -> &'a K {
    #[expect(
        unsafe_code,
        reason = "borrowing immutable key field via raw pointer disjoint from rc mutations"
    )]
    // SAFETY: `ptr` is a live `PamNode` whose immutable `key` outlives `'a`.
    unsafe {
        &(*ptr.as_ptr()).key
    }
}

#[inline]
pub(crate) fn node_val_ref<'a, K, V, M: AugMonoid<K, V>>(ptr: NodePtr<K, V, M>) -> &'a V {
    #[expect(
        unsafe_code,
        reason = "borrowing immutable val field via raw pointer disjoint from rc mutations"
    )]
    // SAFETY: `ptr` is a live `PamNode` whose immutable `val` outlives `'a`.
    unsafe {
        &(*ptr.as_ptr()).val
    }
}

#[inline]
pub(crate) fn is_unique_ptr<K, V, M: AugMonoid<K, V>>(ptr: NodePtr<K, V, M>) -> bool {
    node_rc(ptr) == 1
}

#[inline]
pub(crate) fn node_size<K, V, M: AugMonoid<K, V>>(node: OptNode<K, V, M>) -> u64 {
    match node {
        Some(ptr) => node_ref(ptr).size,
        None => 0,
    }
}

#[inline]
pub(crate) fn node_summary_ref<'a, K: 'a, V: 'a, M: AugMonoid<K, V> + 'a>(
    node: OptNode<K, V, M>,
) -> Option<&'a M::Summary> {
    node.map(|ptr| &node_ref(ptr).summary)
}

#[inline]
pub(crate) fn record_reuse_opt(budget: &mut Option<&mut PamBudget>) {
    if let Some(b) = budget.as_deref_mut() {
        b.record_reuse();
    }
}

/// Allocates a `PamNode` taking ownership of `(key, val, left, right)`.
///
/// On allocation failure, iteratively releases `left` and `right` so callers
/// never leak memory under OOM conditions.
pub(crate) fn alloc_node<K, V, M: AugMonoid<K, V>>(
    key: K,
    val: V,
    left: OptNode<K, V, M>,
    right: OptNode<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError> {
    let layout = Layout::new::<PamNode<K, V, M>>();
    if let Some(b) = budget.as_deref()
        && let Err(err) = b.check_alloc(layout.size())
    {
        release_opt(left, budget);
        release_opt(right, budget);
        return Err(err);
    }
    #[expect(
        unsafe_code,
        reason = "allocating a single PamNode via global allocator with non-zero Layout"
    )]
    // SAFETY: `PamNode` contains `rc: u64` and `size: u64`, so `layout.size() >= 16 > 0`.
    let raw = unsafe { alloc(layout) };
    let Some(nn_u8) = NonNull::new(raw) else {
        release_opt(left, budget);
        release_opt(right, budget);
        return Err(PamError::OutOfMemory {
            bytes: layout.size(),
        });
    };
    if let Some(b) = budget.as_deref_mut() {
        b.record_alloc(layout.size());
    }
    let size = 1 + node_size(left) + node_size(right);
    let summary = combine_node_summary::<K, V, M>(
        node_summary_ref(left),
        &key,
        &val,
        node_summary_ref(right),
    );
    let ptr = nn_u8.cast::<PamNode<K, V, M>>();
    #[expect(
        unsafe_code,
        reason = "initializing freshly allocated PamNode memory via ptr::write"
    )]
    // SAFETY: `ptr` is non-null, properly aligned for `PamNode`, and exclusively owned.
    unsafe {
        ptr.as_ptr().write(PamNode {
            rc: 1,
            size,
            left,
            right,
            key,
            val,
            summary,
        });
    }
    Ok(ptr)
}

/// Recomputes `size` and `summary` in place on a uniquely owned (`rc == 1`) node.
#[inline]
pub(crate) fn refresh_node<K, V, M: AugMonoid<K, V>>(ptr: NodePtr<K, V, M>) {
    let (left, right) = {
        let n = node_ref(ptr);
        (n.left, n.right)
    };
    let size = 1 + node_size(left) + node_size(right);
    let summary = {
        let n = node_ref(ptr);
        combine_node_summary::<K, V, M>(
            node_summary_ref(left),
            &n.key,
            &n.val,
            node_summary_ref(right),
        )
    };
    let n = node_mut(ptr);
    n.size = size;
    n.summary = summary;
}

/// Increments the reference count of `ptr`, returning `Err(RefCountOverflow)` on `u64::MAX`.
#[inline]
pub(crate) fn retain_ptr<K, V, M: AugMonoid<K, V>>(
    ptr: NodePtr<K, V, M>,
) -> Result<NodePtr<K, V, M>, PamError> {
    #[expect(
        unsafe_code,
        reason = "incrementing PamNode.rc via raw field pointer without forming &mut PamNode"
    )]
    // SAFETY: `ptr` is a live `PamNode` with `rc >= 1`; raw field access to `rc` never
    // aliases outstanding immutable `&K`/`&V` references into disjoint fields.
    unsafe {
        let rc_ptr = &raw mut (*ptr.as_ptr()).rc;
        let next = (*rc_ptr).checked_add(1).ok_or(PamError::RefCountOverflow)?;
        *rc_ptr = next;
    }
    Ok(ptr)
}

/// Increments the reference count of an optional node pointer (checked for `share`).
#[inline]
pub(crate) fn retain_opt<K, V, M: AugMonoid<K, V>>(
    node: OptNode<K, V, M>,
) -> Result<OptNode<K, V, M>, PamError> {
    match node {
        Some(ptr) => retain_ptr(ptr).map(Some),
        None => Ok(None),
    }
}

/// Increments the reference count of an already-validated live node pointer.
#[inline]
pub(crate) fn retain_live_ptr<K, V, M: AugMonoid<K, V>>(ptr: NodePtr<K, V, M>) -> NodePtr<K, V, M> {
    #[expect(
        unsafe_code,
        reason = "incrementing PamNode.rc via raw field pointer during internal sharing"
    )]
    // SAFETY: `ptr` is a live `PamNode` with `rc >= 1`; raw field access to `rc` never
    // forms `&mut PamNode` over shared payload fields.
    unsafe {
        let rc_ptr = &raw mut (*ptr.as_ptr()).rc;
        *rc_ptr = (*rc_ptr).saturating_add(1);
    }
    ptr
}

/// Increments the reference count of an already-validated live optional node pointer.
///
/// Uses saturating arithmetic on `u64` (matching `RtHeap::retain_live`) so internal
/// structural sharing never overflows or wraps to zero.
#[inline]
pub(crate) fn retain_live_opt<K, V, M: AugMonoid<K, V>>(
    node: OptNode<K, V, M>,
) -> OptNode<K, V, M> {
    node.map(retain_live_ptr)
}

/// Unpacked owned fields of a freed unique (`rc == 1`) PAM node.
pub(crate) struct UnpackedNode<K, V, M: AugMonoid<K, V>> {
    pub(crate) key: K,
    pub(crate) val: V,
    pub(crate) left: OptNode<K, V, M>,
    pub(crate) right: OptNode<K, V, M>,
}

/// Releases a single uniquely owned (`rc == 1`) shell node after its children
/// have already been detached, returning its owned `(key, val, left, right)`.
pub(crate) fn unpack_unique_node<K, V, M: AugMonoid<K, V>>(
    ptr: NodePtr<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> UnpackedNode<K, V, M> {
    let layout = Layout::new::<PamNode<K, V, M>>();
    #[expect(
        unsafe_code,
        reason = "moving fields out of uniquely owned (rc == 1) PamNode and deallocating its shell"
    )]
    // SAFETY: Caller verified `rc == 1` and exclusively owns `ptr`; `read` moves
    // out all owned fields once before freeing the backing block.
    let node = unsafe {
        let val = ptr.as_ptr().read();
        dealloc(ptr.as_ptr().cast::<u8>(), layout);
        val
    };
    if let Some(b) = budget.as_deref_mut() {
        b.record_free(layout.size());
    }
    UnpackedNode {
        key: node.key,
        val: node.val,
        left: node.left,
        right: node.right,
    }
}

/// Iteratively decrements reference counts and frees zero-refcount subtrees
/// using `O(1)` native stack space and **zero heap allocations**.
///
/// Always pushes the heavier child onto the fixed 64-slot stack and descends
/// into the lighter child directly; because `S(63) = 2^64 - 1`, stack depth
/// never exceeds 63 for any binary tree representable in 64-bit memory.
pub(crate) fn release_opt<K, V, M: AugMonoid<K, V>>(
    root: OptNode<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) {
    let Some(first) = root else {
        return;
    };
    let layout = Layout::new::<PamNode<K, V, M>>();
    let mut stack = [first; MAX_DROP_STACK];
    let mut sp = 0usize;
    let mut cur = Some(first);
    while let Some(ptr) = cur {
        #[expect(
            unsafe_code,
            reason = "decrementing PamNode.rc via raw field pointer without forming &mut PamNode"
        )]
        // SAFETY: `ptr` is an owned live `PamNode` reference with `rc >= 1`; raw field
        // access to `rc` never invalidates outstanding `&K`/`&V` references on shared nodes.
        let should_free = unsafe {
            let rc_ptr = &raw mut (*ptr.as_ptr()).rc;
            if *rc_ptr > 1 {
                *rc_ptr -= 1;
                false
            } else {
                *rc_ptr = 0;
                true
            }
        };
        if !should_free {
            cur = pop_stack(&stack, &mut sp);
            continue;
        }
        #[expect(
            unsafe_code,
            reason = "dropping owned payload of rc == 0 PamNode and deallocating backing block"
        )]
        // SAFETY: `rc` just reached 0 so no other reference exists; `ptr::read` takes
        // ownership of `(key, val, summary, left, right)` before `dealloc`.
        let (left, right) = unsafe {
            let owned = ptr.as_ptr().read();
            dealloc(ptr.as_ptr().cast::<u8>(), layout);
            (owned.left, owned.right)
        };
        if let Some(b) = budget.as_deref_mut() {
            b.record_free(layout.size());
        }
        cur = match (left, right) {
            (None, None) => pop_stack(&stack, &mut sp),
            (Some(c), None) | (None, Some(c)) => Some(c),
            (Some(l), Some(r)) => {
                let (heavy, light) = if node_ref(l).size >= node_ref(r).size {
                    (l, r)
                } else {
                    (r, l)
                };
                stack[sp] = heavy;
                sp += 1;
                Some(light)
            }
        };
    }
}

#[inline]
fn pop_stack<K, V, M: AugMonoid<K, V>>(
    stack: &[NodePtr<K, V, M>; MAX_DROP_STACK],
    sp: &mut usize,
) -> OptNode<K, V, M> {
    if *sp == 0 {
        None
    } else {
        *sp -= 1;
        Some(stack[*sp])
    }
}
