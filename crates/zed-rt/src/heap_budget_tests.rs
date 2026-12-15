//! White-box unit tests for [`super::SharedMemBudget`], [`super::BudgetHold`],
//! [`crate::heap::RtHeap`] shared-budget accounting, and retire-queue backpressure.

#![forbid(unsafe_code)]

use std::sync::atomic::Ordering;
use std::sync::{Arc, Barrier};

use crate::heap::{RtError, RtHeap};
use crate::word::Word;

use super::{BudgetHold, SharedMemBudget};

#[test]
fn shared_mem_budget_hierarchy_debit_credit_rollback_and_contention() {
    let root = SharedMemBudget::new(100);
    assert_eq!(root.limit(), 100);
    assert_eq!(root.remaining(), 100);
    assert!(!root.tripped());
    assert!(!format!("{root:?}").is_empty());

    // Zero-byte debit and credit are lock-free no-ops.
    assert!(root.try_debit(0));
    root.credit(0);
    assert_eq!(root.remaining(), 100);

    // Child with limit > parent clamps to parent limit; child with limit < parent keeps own.
    let clamped_child = SharedMemBudget::with_parent(500, Arc::clone(&root));
    assert_eq!(clamped_child.limit(), 100);
    let child = SharedMemBudget::with_parent(60, Arc::clone(&root));
    assert_eq!(child.limit(), 60);
    assert_eq!(child.remaining(), 60);

    // Child debit debits both child and root.
    assert!(child.try_debit(40));
    assert_eq!(child.remaining(), 20);
    assert_eq!(root.remaining(), 60);

    // Child exceeding its own limit (40 + 30 > 60 <= root 100) rolls back parent debit!
    assert!(!child.try_debit(30));
    assert!(child.tripped());
    assert!(!root.tripped());
    assert_eq!(child.remaining(), 20);
    assert_eq!(root.remaining(), 60);

    // Direct debit on root reduces parent remaining below child's own headroom.
    assert!(root.try_debit(50));
    assert_eq!(root.remaining(), 10);
    assert_eq!(child.remaining(), 10);

    // Child debit within child's own 20B headroom fails on parent (15 > 10) and trips both.
    let child2 = SharedMemBudget::with_parent(60, Arc::clone(&root));
    assert!(!child2.try_debit(15));
    assert!(child2.tripped());
    assert!(root.tripped());
    assert_eq!(root.remaining(), 10);

    // Root overflow (`u64::MAX`) fails closed without wrapping.
    assert!(!root.try_debit(u64::MAX));
    assert_eq!(root.remaining(), 10);

    // Credit on child propagates back up to root.
    child.credit(40);
    assert_eq!(child.remaining(), 50);
    assert_eq!(root.remaining(), 50);
    root.credit(50);
    assert_eq!(root.remaining(), 100);
    assert_eq!(child.remaining(), 60);

    // Multi-threaded CAS contention exercises compare_exchange_weak retry loops.
    let race_pool = SharedMemBudget::new(64);
    let bar = Arc::new(Barrier::new(4));
    let mut joins = Vec::with_capacity(4);
    for _ in 0..4 {
        let p = Arc::clone(&race_pool);
        let b = Arc::clone(&bar);
        joins.push(std::thread::spawn(move || {
            b.wait();
            for _ in 0..512 {
                if p.try_debit(8) {
                    std::hint::spin_loop();
                    p.credit(8);
                }
            }
        }));
    }
    for j in joins {
        assert!(j.join().is_ok());
    }
    assert_eq!(race_pool.remaining(), 64);
}

#[test]
fn budget_hold_raii_and_from_heap_variants() {
    let def_hold = BudgetHold::default();
    assert!(!format!("{def_hold:?}").is_empty());
    drop(def_hold);

    let pool = SharedMemBudget::new(200);
    assert!(pool.try_debit(80));
    assert_eq!(pool.remaining(), 120);

    // Zero-byte `from_debited` returns empty default hold without crediting on drop.
    let zero_hold = BudgetHold::from_debited(Some(Arc::clone(&pool)), 0);
    drop(zero_hold);
    assert_eq!(pool.remaining(), 120);

    // Non-zero `from_debited` with `None` budget drops cleanly.
    drop(BudgetHold::from_debited(None, 50));

    // Active `BudgetHold` preserves reservation until dropped.
    let hold = BudgetHold::from_debited(Some(Arc::clone(&pool)), 80);
    assert_eq!(pool.remaining(), 120);
    drop(hold);
    assert_eq!(pool.remaining(), 200);

    // `SharedMemBudget::from_heap`: unbounded -> None, local limit -> new pool, attached -> clone.
    let unbounded = RtHeap::new();
    assert!(SharedMemBudget::from_heap(&unbounded).is_none());

    let mut local_lim = RtHeap::with_memory_limit(512);
    let derived = SharedMemBudget::from_heap(&local_lim);
    assert_eq!(derived.as_ref().map(|p| p.limit()), Some(512));

    local_lim.set_shared_budget(Arc::clone(&pool));
    assert_eq!(local_lim.max_live_bytes, Some(200));
    let attached = SharedMemBudget::from_heap(&local_lim);
    assert!(attached.is_some_and(|p| Arc::ptr_eq(&p, &pool)));

    // `set_shared_budget` onto unbounded heap sets `max_live_bytes = Some(pool.limit())`;
    // onto tighter local limit preserves the tighter local ceiling.
    let mut from_unbounded = RtHeap::new();
    from_unbounded.set_shared_budget(Arc::clone(&pool));
    assert_eq!(from_unbounded.max_live_bytes, Some(200));

    let mut tighter = RtHeap::with_memory_limit(128);
    tighter.set_shared_budget(Arc::clone(&pool));
    assert_eq!(tighter.max_live_bytes, Some(128));
}

#[test]
fn heap_remaining_host_bytes_hold_release_and_shared_retire_relief() -> Result<(), RtError> {
    let pool = SharedMemBudget::new(400);

    // Exercise all 4 `(local_rem, shared_rem)` arms in `remaining_budget()`.
    let mut h = RtHeap::new();
    assert_eq!(h.remaining_budget(), None);
    h.max_live_bytes = Some(300);
    assert_eq!(h.remaining_budget(), Some(300));
    h.max_live_bytes = None;
    h.shared_budget = Some(Arc::clone(&pool));
    assert_eq!(h.remaining_budget(), Some(400));
    h.set_shared_budget(Arc::clone(&pool));
    h.max_live_bytes = Some(350);
    assert_eq!(h.remaining_budget(), Some(350));

    // `check_budget`, `reserve_host_bytes` (0, peak, sub-peak, OOM), and `release_host_bytes`.
    assert_eq!(h.check_budget(350), Ok(()));
    assert_eq!(
        h.check_budget(351),
        Err(RtError::OutOfMemory { bytes: 351 })
    );
    assert_eq!(h.reserve_host_bytes(0), Ok(()));
    h.reserve_host_bytes(120)?;
    assert_eq!(h.current_live_bytes(), 120);
    assert_eq!(pool.remaining(), 280);
    assert_eq!(
        h.reserve_host_bytes(300),
        Err(RtError::OutOfMemory { bytes: 300 })
    );
    h.release_host_bytes(80);
    assert_eq!(h.current_live_bytes(), 40);
    assert_eq!(pool.remaining(), 360);
    // Sub-peak reservation (`40 + 40 = 80 < peak 120`).
    h.reserve_host_bytes(40)?;
    assert_eq!(h.stats().peak_live_bytes, 120);
    h.release_host_bytes(80);
    assert_eq!(h.current_live_bytes(), 0);
    assert_eq!(pool.remaining(), 400);

    // `hold_and_release_word` and `hold_and_release_words` transfer bytes without gap.
    let scalar_hold = h.hold_and_release_word(Word::int(7));
    drop(scalar_hold);
    assert_eq!(pool.remaining(), 400);

    let w1 = h.alloc_bytes(&[0x11u8; 64])?;
    let used1 = 400 - pool.remaining();
    assert!(used1 >= 88);
    let hold1 = h.hold_and_release_word(w1);
    assert_eq!(h.live_objects(), 0);
    assert_eq!(pool.remaining(), 400 - used1);
    drop(hold1);
    assert_eq!(pool.remaining(), 400);

    let wa = h.alloc_bytes(&[0x22u8; 48])?;
    let wb = h.alloc_bytes(&[0x33u8; 48])?;
    let used_ab = 400 - pool.remaining();
    let hold_many = h.hold_and_release_words(vec![wa, Word::int(9), wb]);
    assert_eq!(h.live_objects(), 0);
    assert_eq!(pool.remaining(), 400 - used_ab);
    drop(hold_many);
    assert_eq!(pool.remaining(), 400);

    // `atomic_freed_bytes` subtraction in `current_live_bytes()` + shared retire relief!
    h.atomic_freed_bytes.store(0, Ordering::Release);
    let shared2 = SharedMemBudget::new(600);
    let mut lane = RtHeap::new();
    lane.set_shared_budget(Arc::clone(&shared2));
    lane.set_retire_quantum(1);
    let mut cur = lane.alloc_tuple_inner(&[Word::int(0), Word::unit()])?;
    for i in 1..6 {
        let next = lane.alloc_tuple_inner(&[Word::int(i), cur])?;
        lane.dec_rc_inner(cur)?;
        cur = next;
    }
    lane.dec_rc_inner(cur)?;
    assert!(lane.retire_pending() > 0);
    // Simulate sibling lane holding 300B in `shared2`: local 200+250 <= 600 passes,
    // `shared2.try_debit` fails, drains `lane.retire`, and retry succeeds!
    assert!(shared2.try_debit(300));
    let w_relieved = lane.alloc_bytes(&[0x44u8; 180])?;
    assert_eq!(lane.retire_pending(), 0);
    lane.dec_rc_inner(w_relieved)?;
    shared2.credit(300);
    assert_eq!(lane.live_objects(), 0);
    assert_eq!(shared2.remaining(), 600);
    Ok(())
}
