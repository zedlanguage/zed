//! Three-region binary relational joins, pointer-identity structural `diff`,
//! N-way Veldhuizen Leapfrog / Triejoin, and `MaxEnd`-augmented interval
//! overlap & range-algebra joins over persistent `WB(3, 2)` PAM / [`Seq`](crate::Seq)
//! collections (100% iterative, 100% safe Rust).

mod binary;
mod diff;
mod interval;
mod leapfrog;
mod policy;
mod trie;

pub use binary::{OwnedJoin3Opts, SameKeyCombine, join3_owned, join3_owned_by_budgeted};
pub use diff::{
    DiffEntry, DiffMode, DiffOutput, DiffStats, DiffTree, apply_diff, apply_diff_by_budgeted, diff,
    diff_by_budgeted, trees_equal_by,
};
pub use interval::{
    IntervalKey, IntervalTree, MaxEnd, OverlapKind, OverlapMatch, canonical_half_open_ranges,
    interval_overlap_join, intervals_overlap, query_overlaps, range_algebra_difference,
    range_algebra_intersect, range_algebra_union,
};
pub use leapfrog::{
    PamCursor, SeqCursor, leapfrog_intersect_seq, leapfrog_intersect_seq_by_budgeted,
    leapfrog_join_pam, leapfrog_join_pam_by_budgeted,
};
pub use policy::{
    Join3Kind, JoinEntry, canonicalize_region_error_by, classify_join3, join3_entries,
    join3_entries_by_budgeted, policy_for_kind,
};
pub use trie::{TrieJoinError, TrieRelation, leapfrog_triejoin};
