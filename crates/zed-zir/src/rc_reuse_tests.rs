//! Unit tests for `ReusePool` input-overlap skipping, stamp wrap-around, and `remove_indices`.

use super::*;
use crate::ir::{NodeId, ValueId};

#[test]
fn reuse_pool_skips_live_inputs_preserves_lifo_and_handles_stamp_wrap() {
    let mut pool = ReusePool::new(4);
    let c0 = ReuseCandidate {
        from: ValueId(0),
        layout: ReuseLayout::Tuple(1),
        source: DropSource::Entry(0),
    };
    let c1 = ReuseCandidate {
        from: ValueId(1),
        layout: ReuseLayout::Tuple(1),
        source: DropSource::Entry(1),
    };
    let c2 = ReuseCandidate {
        from: ValueId(2),
        layout: ReuseLayout::Array(1),
        source: DropSource::Post(NodeId(0), 0),
    };
    pool.push(c0);
    pool.push(c1);
    pool.push(c2);

    // Force u32::MAX stamp wrap-around while skipping c1 (live input) on exact Tuple(1) lookup.
    pool.cur_stamp = u32::MAX;
    let picked = pool.take(ReuseLayout::Tuple(1), &[ValueId(1)]);
    assert_eq!(picked.map(|c| c.from), Some(ValueId(0)));
    assert_eq!(pool.cur_stamp, 1);

    // c1 must remain on top of exact Tuple(1) in LIFO order when no longer an input.
    let picked2 = pool.take(ReuseLayout::Tuple(1), &[]);
    assert_eq!(picked2.map(|c| c.from), Some(ValueId(1)));

    // AtomPayload misses by_exact and falls back to by_class WordSeq(1), skipping lazily-deleted c1 & c0.
    let picked3 = pool.take(ReuseLayout::AtomPayload, &[]);
    assert_eq!(picked3.map(|c| c.from), Some(ValueId(2)));
    assert!(pool.take(ReuseLayout::AtomPayload, &[]).is_none());
}

#[test]
fn remove_indices_compacts_unsorted_and_duplicate_positions_in_one_pass() {
    let mut ops = vec![
        RcOp::Drop(ValueId(0)),
        RcOp::Drop(ValueId(1)),
        RcOp::Drop(ValueId(2)),
        RcOp::Drop(ValueId(3)),
    ];
    remove_indices(&mut ops, &mut [2, 0, 2]);
    assert_eq!(ops, vec![RcOp::Drop(ValueId(1)), RcOp::Drop(ValueId(3))]);
}
