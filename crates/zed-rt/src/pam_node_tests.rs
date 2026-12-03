//! Internal unit tests for PAM node allocation OOM handling, reference-count
//! overflow saturation, cross-budget ownership accounting, and Linux boottime
//! clock validation.

use std::alloc::Layout;

use crate::pam::PamTree;
use crate::pam_monoid::SizeOnly;
use crate::pam_node::{
    PamNode, alloc_node_with, node_rc, release_opt, retain_live_ptr, retain_ptr,
};
use crate::pam_types::{PamBudget, PamError, StdOrd};
use crate::port_cap::parse_boottime_ns;

#[expect(
    unsafe_code,
    reason = "matching std::alloc::alloc signature for deterministic null-OOM unit test"
)]
unsafe fn null_alloc(_layout: Layout) -> *mut u8 {
    std::ptr::null_mut()
}

#[test]
fn alloc_node_with_null_allocator_releases_children_and_returns_oom() {
    let mut budget = PamBudget::new();
    let left: PamTree<i64, i64, SizeOnly> =
        PamTree::singleton_budgeted(1, 10, &mut Some(&mut budget)).expect("left alloc");
    let right: PamTree<i64, i64, SizeOnly> =
        PamTree::singleton_budgeted(3, 30, &mut Some(&mut budget)).expect("right alloc");
    assert_eq!(budget.stats().live_nodes, 2);

    let err = alloc_node_with::<i64, i64, SizeOnly>(
        2,
        20,
        left.into_raw(),
        right.into_raw(),
        &mut Some(&mut budget),
        null_alloc,
    )
    .expect_err("null allocator must return PamError::OutOfMemory");

    let expected_bytes = Layout::new::<PamNode<i64, i64, SizeOnly>>().size();
    assert_eq!(
        err,
        PamError::OutOfMemory {
            bytes: expected_bytes
        }
    );
    let stats = budget.stats();
    assert_eq!(stats.live_nodes, 0);
    assert_eq!(stats.live_bytes, 0);
    assert_eq!(stats.total_allocs, 2);
    assert_eq!(stats.total_frees, 2);
}

#[test]
fn pam_node_rc_overflow_saturates_and_becomes_immortal_until_reset() {
    let mut budget = PamBudget::new();
    let tree: PamTree<i64, i64, SizeOnly> =
        PamTree::singleton_budgeted(7, 70, &mut Some(&mut budget)).expect("singleton alloc");
    let ptr = tree.root.expect("non-empty root");

    #[expect(
        unsafe_code,
        reason = "seeding PamNode.rc to u64::MAX in unit test to exercise refcount saturation"
    )]
    // SAFETY: `ptr` is uniquely owned by `tree` in this single-threaded test.
    unsafe {
        (*ptr.as_ptr()).rc = u64::MAX;
    }

    assert_eq!(node_rc(ptr), u64::MAX);
    assert_eq!(tree.share().err(), Some(PamError::RefCountOverflow));
    assert_eq!(retain_ptr(ptr).err(), Some(PamError::RefCountOverflow));

    let same = retain_live_ptr(ptr);
    assert_eq!(same, ptr);
    assert_eq!(node_rc(ptr), u64::MAX);

    release_opt(Some(ptr), &mut Some(&mut budget));
    assert_eq!(node_rc(ptr), u64::MAX);
    assert_eq!(budget.stats().live_nodes, 1);

    // Restore `rc = 1` before `tree` drops so teardown frees cleanly with zero leak.
    #[expect(
        unsafe_code,
        reason = "restoring PamNode.rc to 1 so unit test frees node cleanly"
    )]
    // SAFETY: No other handle aliases `ptr`; `tree` is the sole owner.
    unsafe {
        (*ptr.as_ptr()).rc = 1;
    }
    drop(tree);
    assert_eq!(budget.stats().live_nodes, 0);
    assert_eq!(budget.stats().live_bytes, 0);
}

#[test]
fn pam_budget_ownership_credits_originating_budget_on_drop_and_cross_drop() {
    let node_bytes = Layout::new::<PamNode<i64, i64, SizeOnly>>().size() as u64;

    // 1. Ordinary `Drop` credits the originating budget so tight limits recover.
    let mut b1 = PamBudget::with_limit(node_bytes);
    let t1: PamTree<i64, i64, SizeOnly> =
        PamTree::singleton_budgeted(1, 10, &mut Some(&mut b1)).expect("first node fits");
    assert!(PamTree::<i64, i64, SizeOnly>::singleton_budgeted(2, 20, &mut Some(&mut b1)).is_err());
    drop(t1);
    assert_eq!(b1.stats().live_nodes, 0);
    assert_eq!(b1.stats().live_bytes, 0);
    assert_eq!(b1.stats().total_frees, 1);
    let t2: PamTree<i64, i64, SizeOnly> =
        PamTree::singleton_budgeted(2, 20, &mut Some(&mut b1)).expect("slot reclaimed on Drop");
    assert_eq!(b1.stats().live_nodes, 1);

    // 2. `drop_budgeted(&mut b2)` never deducts from `b2`, and credits `b1`.
    let mut b2 = PamBudget::new();
    let other: PamTree<i64, i64, SizeOnly> =
        PamTree::singleton_budgeted(99, 990, &mut Some(&mut b2)).expect("b2 alloc");
    let before_b2 = b2.stats();
    t2.drop_budgeted(&mut b2);
    assert_eq!(b2.stats(), before_b2);
    assert_eq!(b1.stats().live_nodes, 0);
    assert_eq!(b1.stats().live_bytes, 0);
    assert_eq!(b1.stats().total_frees, 2);

    // 3. Unbudgeted tree dropped via `drop_budgeted(&mut b2)` leaves `b2` untouched.
    let unbudgeted: PamTree<i64, i64, SizeOnly> = PamTree::singleton(5, 50).expect("unbudgeted");
    unbudgeted.drop_budgeted(&mut b2);
    assert_eq!(b2.stats(), before_b2);

    // 4. In-place `remove_budgeted` with an unrelated fresh budget credits `b2`,
    //    and records reuse on the fresh budget before any allocation attaches its account.
    let mut b3 = PamBudget::new();
    let updated = other
        .insert_by_budgeted(&StdOrd, 99, 1000, &mut Some(&mut b3))
        .expect("unique reuse on b2-owned node");
    assert_eq!(b3.stats().total_reuses, 1);
    assert_eq!(b3.stats().live_nodes, 0);
    let (empty, removed) = updated
        .remove_by_budgeted(&StdOrd, &99, &mut Some(&mut b3))
        .expect("remove unique node");
    assert_eq!(removed, Some(1000));
    assert!(empty.is_empty());
    assert_eq!(b2.stats().live_nodes, 0);
    assert_eq!(b2.stats().total_frees, 1);
    assert_eq!(b3.stats().live_nodes, 0);
    assert_eq!(b3.stats().total_frees, 0);

    // Allocating on `b3` promotes its previously unattached reuse count into the ledger.
    let promoted: PamTree<i64, i64, SizeOnly> =
        PamTree::singleton_budgeted(42, 420, &mut Some(&mut b3)).expect("b3 first alloc");
    assert_eq!(b3.stats().total_reuses, 1);
    assert_eq!(b3.stats().live_nodes, 1);
    drop(promoted);
    assert_eq!(b3.stats().live_nodes, 0);
    assert_eq!(b3.stats().total_reuses, 1);
}

#[test]
fn pam_tree_outlives_originating_budget_cleanly() {
    let tree: PamTree<i64, i64, SizeOnly> = {
        let mut transient = PamBudget::new();
        PamTree::singleton_budgeted(1, 2, &mut Some(&mut transient)).expect("alloc")
    };
    assert_eq!(tree.len(), 1);
    drop(tree);
}

#[test]
fn parse_boottime_ns_validates_bounds_and_linux_clock_advances() {
    assert_eq!(parse_boottime_ns(0, 0, 0), Some(0));
    assert_eq!(parse_boottime_ns(0, 3, 250), Some(3_000_000_250));
    assert_eq!(parse_boottime_ns(-1, 1, 0), None);
    assert_eq!(parse_boottime_ns(0, -1, 0), None);
    assert_eq!(parse_boottime_ns(0, 1, -1), None);
    assert_eq!(parse_boottime_ns(0, 1, 1_000_000_000), None);
    assert_eq!(parse_boottime_ns(0, i64::MAX, 0), None);

    #[cfg(target_os = "linux")]
    {
        let t1 = crate::port_cap::read_linux_boottime_ns().expect("CLOCK_BOOTTIME readable");
        std::thread::sleep(std::time::Duration::from_millis(2));
        let t2 = crate::port_cap::read_linux_boottime_ns().expect("CLOCK_BOOTTIME readable");
        assert!(t1 > 0);
        assert!(t2 > t1, "expected CLOCK_BOOTTIME advance: t1={t1}, t2={t2}");
    }
}
