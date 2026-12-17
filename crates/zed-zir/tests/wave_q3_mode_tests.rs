//! Unit tests verifying all Wave Q3 `PrimOp::CollPartWin` mode tags (`1..=35`) are distinct
//! and contiguous (`crates/zed-zir/src/coll_part_win_mode.rs`).

#![forbid(unsafe_code)]

use zed_zir::coll_part_win_mode as m;

#[test]
fn coll_part_win_mode_tags_are_contiguous_and_unique() {
    let modes = [
        m::WHERE_MAP_1,
        m::WHERE_MAP_2,
        m::PARTITION_1,
        m::PARTITION_2,
        m::PARTITION_MAP_1,
        m::PARTITION_MAP_2,
        m::TAKE_WHILE_1,
        m::TAKE_WHILE_2,
        m::DROP_WHILE_1,
        m::DROP_WHILE_2,
        m::SPAN_1,
        m::SPAN_2,
        m::SPLIT_WHEN_1,
        m::SPLIT_WHEN_2,
        m::SPLIT_BY_ELEM,
        m::SPLIT_BY_SUBSEQ,
        m::STARTS_WITH,
        m::ENDS_WITH,
        m::CONTAINS_SUBSEQ,
        m::INDEX_OF_SUBSEQ,
        m::IS_SORTED,
        m::IS_SORTED_BY_1,
        m::IS_SORTED_BY_2,
        m::WINDOWS,
        m::CHUNKS,
        m::CHUNKS_EXACT,
        m::PAIRS,
        m::DISTINCT,
        m::DISTINCT_BY_1,
        m::DISTINCT_BY_2,
        m::DEDUP,
        m::DEDUP_BY,
        m::FREQUENCIES,
        m::COUNTS_BY_1,
        m::COUNTS_BY_2,
    ];
    for (idx, &mode) in modes.iter().enumerate() {
        assert_eq!(mode, i64::try_from(idx + 1).unwrap_or(-1));
    }
}
