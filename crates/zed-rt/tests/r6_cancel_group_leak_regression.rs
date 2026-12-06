//! Bounded-memory and ancestor-chain regression tests for [`CancelToken`]
//! weak child tracking, amortized `O(1)` lazy compaction, and iterative
//! descendant-alive drop (`R6-R1-U10`, `R6-R2-U1`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::{Arc, Barrier};
use std::thread;

use zed_rt::{CancelGroup, CancelToken, TaskPriority};

type TestRes = Result<(), Box<dyn Error>>;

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

#[test]
fn r6_r2_u1_dropped_intermediate_token_propagates_cancel_and_promote() {
    let root = CancelToken::with_priority(TaskPriority::Speculative);
    // Drop intermediate parent tokens immediately; only `root` and leaves remain live.
    let grandchild = root
        .child_with_priority(TaskPriority::Speculative)
        .child_with_priority(TaskPriority::Speculative);
    let deep_leaf = root
        .child_with_priority(TaskPriority::Speculative)
        .child_with_priority(TaskPriority::Speculative)
        .child_with_priority(TaskPriority::Speculative)
        .child_with_priority(TaskPriority::Speculative);

    assert_eq!(grandchild.priority(), TaskPriority::Speculative);
    assert_eq!(deep_leaf.priority(), TaskPriority::Speculative);
    assert!(!grandchild.is_cancelled());
    assert!(!deep_leaf.is_cancelled());

    assert!(root.promote_to_mandatory());
    assert_eq!(grandchild.priority(), TaskPriority::Mandatory);
    assert_eq!(deep_leaf.priority(), TaskPriority::Mandatory);
    assert!(!grandchild.is_cancelled());
    assert!(!deep_leaf.is_cancelled());

    root.cancel();
    assert!(grandchild.is_cancelled());
    assert!(deep_leaf.is_cancelled());

    // Dropping leaves and ephemeral multi-hop chains must free all intermediate nodes.
    let cleanup_root = CancelToken::new();
    for _ in 0..1_000 {
        let ephemeral_gc = cleanup_root.child().child();
        assert!(!ephemeral_gc.is_cancelled());
        drop(ephemeral_gc);
    }
    assert!(
        cleanup_root.tracked_children_len() <= 64,
        "dropped 2-hop chains leaked in CancelNode::children: {}",
        cleanup_root.tracked_children_len()
    );
}

#[test]
fn r6_r2_u1_cancel_group_with_parent_lane_survives_group_drop() -> TestRes {
    let outer = CancelToken::with_priority(TaskPriority::Speculative);
    let lane0 = {
        let group = CancelGroup::with_parent(
            &outer,
            &[TaskPriority::Speculative, TaskPriority::Speculative],
        );
        group.lane_token(0).cloned()
    };
    let Some(lane0) = lane0 else {
        return Err("expected lane 0 token".into());
    };
    assert_eq!(lane0.priority(), TaskPriority::Speculative);
    assert!(!lane0.is_cancelled());

    assert!(outer.promote_to_mandatory());
    assert_eq!(lane0.priority(), TaskPriority::Mandatory);
    assert!(!lane0.is_cancelled());

    outer.cancel();
    assert!(lane0.is_cancelled());

    // Once the cloned lane token drops, `outer` can reclaim the group's root slot.
    drop(lane0);
    for _ in 0..128 {
        let _ephemeral = outer.child();
    }
    assert!(
        outer.tracked_children_len() <= 64,
        "dropped CancelGroup root leaked in outer children: {}",
        outer.tracked_children_len()
    );
    Ok(())
}

#[test]
fn r6_r2_u1_deep_chain_cancels_and_drops_iteratively_on_small_stack() -> TestRes {
    const DEPTH: usize = 250_000;
    let handle = thread::Builder::new()
        .name("r6-r2-u1-deep-drop".into())
        .stack_size(256 * 1024)
        .spawn(|| {
            let root = CancelToken::with_priority(TaskPriority::Speculative);
            let mut cur = root.clone();
            for _ in 0..DEPTH {
                cur = cur.child_with_priority(TaskPriority::Speculative);
            }
            let leaf = cur;
            assert!(root.promote_to_mandatory());
            assert_eq!(leaf.priority(), TaskPriority::Mandatory);
            root.cancel();
            assert!(leaf.is_cancelled());
            // Drop `root` first so `leaf` owns the sole strong chain of `DEPTH` ancestors.
            drop(root);
            drop(leaf);
        })?;
    handle
        .join()
        .map_err(|_| "deep cancel chain thread panicked")?;
    Ok(())
}

#[test]
fn r6_r2_u1_concurrent_four_thread_stress_zero_missed_cancels_and_bounded_slots() -> TestRes {
    const THREADS: usize = 4;
    const PER_THREAD: usize = 256;
    for round in 0..8usize {
        let root = CancelToken::new();
        let barrier = Arc::new(Barrier::new(THREADS + 1));
        let mut handles = Vec::with_capacity(THREADS);
        for tid in 0..THREADS {
            let r = root.clone();
            let b = Arc::clone(&barrier);
            handles.push(thread::spawn(move || {
                let mut kept = Vec::with_capacity(PER_THREAD / 2);
                b.wait();
                for i in 0..PER_THREAD {
                    if i % 4 == 0 {
                        kept.push(r.child());
                    } else if i % 4 == 1 {
                        // Keep grandchild, drop intermediate child immediately.
                        kept.push(r.child().child());
                    } else {
                        let ephemeral = r.child();
                        let _ = std::hint::black_box(ephemeral.is_cancelled());
                    }
                    if (i + tid) % 32 == 0 {
                        thread::yield_now();
                    }
                }
                kept
            }));
        }
        barrier.wait();
        for _ in 0..(round % 4) {
            thread::yield_now();
        }
        root.cancel();

        let mut all_kept = Vec::with_capacity(THREADS * PER_THREAD / 2);
        for h in handles {
            let kept = h.join().map_err(|_| "stress worker panicked")?;
            all_kept.extend(kept);
        }
        assert!(root.is_cancelled());
        for tok in &all_kept {
            assert!(
                tok.is_cancelled(),
                "missed cancellation in concurrent stress round {round}"
            );
        }
        let live = all_kept.len();
        let tracked = root.tracked_children_len();
        assert!(
            tracked <= 2 * live + 64,
            "tracked_children_len={tracked} exceeded 2*live+64 ({}) in round {round}",
            2 * live + 64
        );
        drop(all_kept);
        for _ in 0..(2 * live + 128) {
            let _ephemeral = root.child();
        }
        assert!(
            root.tracked_children_len() <= 64,
            "post-drop tracked_children_len={} > 64 in round {round}",
            root.tracked_children_len()
        );
    }
    Ok(())
}
