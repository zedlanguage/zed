//! Static typing, unified two-bound domain algebra (`design/04-01 §3.2`),
//! n-way relational join plans, structural `diff` typing, range-algebra &
//! interval overlap join domains, [`crate::order::OrderRelation`] preservation,
//! and structured diagnostics (`R3-02b2/join-3reg`).

mod check;
mod check_nway;
mod diag;
mod domain;
mod helpers;
mod nway;
mod order;
mod policy;
mod range;

pub use check::{CheckedJoinPlan, RangeAlgebraOp};
pub(crate) use check::{
    JoinTable, expected_join_method_param_types, is_builtin_join_fn_name, try_check_join_callee,
    try_check_join_method,
};

pub use diag::{
    E_JOIN_ASSERT_EMPTY_VIOLATED, E_JOIN_INCOMPATIBLE_KEYS, E_JOIN_INVALID_INTERVAL,
    E_JOIN_INVALID_KEY, E_JOIN_NON_COLLECTION, E_JOIN_NWAY_TOO_FEW, diag_assert_empty_violated,
    diag_incompatible_keys, diag_invalid_interval, diag_invalid_key, diag_non_collection,
    diag_nway_too_few,
};
pub use domain::{Join3CheckOutcome, Join3DomainBounds, Join3Plan, check_binary_join3};
pub use nway::{
    DiffCheckOutcome, DiffPlan, NWayCheckOutcome, NWayJoinPlan, check_diff, check_nway_join,
};
pub use order::{
    canonical_keyed_order, propagate_binary_join_order, propagate_diff_order,
    propagate_interval_join_order, propagate_nway_join_order,
};
pub use policy::{
    AbsenceTag, DiffMode, Join3Kind, Join3Policy, JoinInput, JoinRegion, NWayJoinKind,
    NWayJoinShape, RegionPolicy, RegionPresence,
};
pub use range::{
    IntervalJoinInput, IntervalOverlapOutcome, IntervalOverlapPlan, RangeAlgebraJoinPlan,
    RangeAlgebraOutcome, check_interval_overlap_join, check_range_algebra_join,
    extract_int_intervals,
};
