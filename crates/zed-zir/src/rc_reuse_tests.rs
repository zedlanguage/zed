//! Unit tests for `ReusePool` input-overlap skipping, stamp wrap-around, `remove_indices`,
//! and child-holder classification of dropped residual shells.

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
    pool.push(c0, true);
    pool.push(c1, true);
    pool.push(c2, true);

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

#[test]
fn cow_mutator_evicts_child_holders_while_preserving_empty_dismantled_shells() {
    use crate::prim_meta::prim_is_cow_mutator;

    for op in [
        PrimOp::ArrayPush,
        PrimOp::ArrayPop,
        PrimOp::ArraySet,
        PrimOp::ArrayConcat,
        PrimOp::MapSet,
        PrimOp::MapRemove,
        PrimOp::SetInsert,
        PrimOp::SetRemove,
        PrimOp::SetUnion,
        PrimOp::SetInter,
        PrimOp::SetDiff,
        PrimOp::BytesConcat,
        PrimOp::SeqConcat,
        PrimOp::CollPatch,
        PrimOp::RecordWith(zed_intern::SymId(1)),
    ] {
        assert!(prim_is_cow_mutator(op), "{op:?} must be a CoW mutator");
    }
    assert!(!prim_is_cow_mutator(PrimOp::ArrayMake));
    assert!(!prim_is_cow_mutator(PrimOp::Add));

    let mut aliases: DenseMap<ValueId, AliasClass> = DenseMap::new();
    aliases.insert(ValueId(2), AliasClass::Unique);
    aliases.insert(ValueId(3), AliasClass::Unique);
    assert_eq!(
        drop_candidate_info(RcOp::Drop(ValueId(1)), &aliases),
        Some((ValueId(1), true))
    );
    assert_eq!(
        drop_candidate_info(
            RcOp::DropResidual {
                agg: ValueId(2),
                remaining_mask: 0,
            },
            &aliases
        ),
        Some((ValueId(2), false))
    );
    assert_eq!(
        drop_candidate_info(
            RcOp::DropResidual {
                agg: ValueId(3),
                remaining_mask: 2,
            },
            &aliases
        ),
        Some((ValueId(3), true))
    );
    assert_eq!(drop_candidate_info(RcOp::Dup(ValueId(4)), &aliases), None);

    let mut pool = ReusePool::new(4);
    pool.push(
        ReuseCandidate {
            from: ValueId(0),
            layout: ReuseLayout::Tuple(2),
            source: DropSource::Post(NodeId(0), 0),
        },
        false,
    );
    pool.push(
        ReuseCandidate {
            from: ValueId(1),
            layout: ReuseLayout::Array(2),
            source: DropSource::Post(NodeId(1), 0),
        },
        true,
    );
    pool.evict_child_holders();
    assert_eq!(
        pool.take(ReuseLayout::Tuple(2), &[]).map(|c| c.from),
        Some(ValueId(0))
    );
    assert!(pool.take(ReuseLayout::Array(2), &[]).is_none());
}

#[test]
fn zero_mask_residual_is_childless_only_for_a_statically_unique_shell() {
    // The runtime take vacates a slot only on a dynamically unique shell, so a zero
    // mask proves an empty shell only when the aggregate is statically `Unique`.
    let mut aliases: DenseMap<ValueId, AliasClass> = DenseMap::new();
    aliases.insert(ValueId(0), AliasClass::Unique);
    aliases.insert(ValueId(1), AliasClass::Unknown);
    aliases.insert(ValueId(2), AliasClass::Shared);
    aliases.insert(ValueId(3), AliasClass::Borrowed);
    aliases.insert(ValueId(4), AliasClass::Region(RegionId(0)));
    let residual = |agg: u32| RcOp::DropResidual {
        agg: ValueId(agg),
        remaining_mask: 0,
    };
    assert_eq!(
        drop_candidate_info(residual(0), &aliases),
        Some((ValueId(0), false))
    );
    for agg in 1..=5 {
        assert_eq!(
            drop_candidate_info(residual(agg), &aliases),
            Some((ValueId(agg), true)),
            "non-unique (or unrecorded) shell v{agg} must stay child-holding"
        );
    }
}
