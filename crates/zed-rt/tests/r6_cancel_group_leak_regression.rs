//! Bounded-memory regression tests for [`CancelToken`] weak child tracking
//! and amortized `O(1)` lazy compaction (`R6-R1-U10`).

#![forbid(unsafe_code)]

use zed_rt::{CancelToken, TaskPriority};

#[test]
fn cancel_token_100k_dropped_children_retains_bounded_slots() {
    let root = CancelToken::new();
    for _ in 0..100_000 {
        let ephemeral = root.child_with_priority(TaskPriority::Speculative);
        assert!(!ephemeral.is_cancelled());
        drop(ephemeral);
    }
    assert!(
        root.tracked_children_len() <= 64,
        "dropped child tokens leaked in CancelNode::children: tracked_children_len={}",
        root.tracked_children_len()
    );
    root.cancel();
    assert!(root.is_cancelled());
}

#[test]
fn cancel_token_burst_then_drop_compacts_and_shrinks_capacity() {
    let root = CancelToken::new();
    {
        let mut burst = Vec::with_capacity(4_096);
        for _ in 0..4_096 {
            burst.push(root.child());
        }
        assert_eq!(root.tracked_children_len(), 4_096);
    }
    // All 4,096 burst children have been dropped; subsequent ephemeral children
    // must cross the threshold, prune all dead Weak entries, and shrink storage.
    for _ in 0..8_192 {
        let _ephemeral = root.child();
    }
    assert!(
        root.tracked_children_len() <= 64,
        "expected burst capacity compaction to <= 64, got {}",
        root.tracked_children_len()
    );
}

#[test]
fn cancel_token_compaction_preserves_live_children_for_promote_and_cancel() {
    let root = CancelToken::with_priority(TaskPriority::Speculative);
    let mut live = Vec::with_capacity(16);
    let mut grandchildren = Vec::with_capacity(16);
    for i in 0..16 {
        let c = root.child_with_priority(TaskPriority::Speculative);
        let gc = c.child_with_priority(TaskPriority::Speculative);
        live.push(c);
        grandchildren.push(gc);
        for _ in 0..1_000 {
            let _dead = root.child_with_priority(TaskPriority::Speculative);
        }
        assert!(
            root.tracked_children_len() <= 128,
            "unexpected child growth at iteration {i}: {}",
            root.tracked_children_len()
        );
    }
    assert!(root.promote_to_mandatory());
    for tok in live.iter().chain(grandchildren.iter()) {
        assert_eq!(tok.priority(), TaskPriority::Mandatory);
        assert!(!tok.is_cancelled());
    }
    root.cancel();
    for tok in live.iter().chain(grandchildren.iter()) {
        assert!(tok.is_cancelled());
    }
}
