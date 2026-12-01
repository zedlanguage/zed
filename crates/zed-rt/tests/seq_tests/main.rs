//! Unified integration test suite for persistent order-aware [`Seq`](zed_rt::Seq),
//! mirroring `tests/pam_tests/`.

use zed_rt::AugMonoid;

mod edge;
mod order;
mod slice;
mod sort_chunk;
mod word_ops;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct KeyedRow {
    pub(crate) key: i64,
    pub(crate) orig_rank: usize,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct NonCommMonoid;

impl AugMonoid<(), i64> for NonCommMonoid {
    type Summary = Vec<i64>;

    fn identity() -> Self::Summary {
        Vec::new()
    }

    fn from_entry(_key: &(), val: &i64) -> Self::Summary {
        vec![*val]
    }

    fn combine(left: &Self::Summary, right: &Self::Summary) -> Self::Summary {
        let mut out = Vec::with_capacity(left.len() + right.len());
        out.extend_from_slice(left);
        out.extend_from_slice(right);
        out
    }
}

pub(crate) fn lcg(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    *state >> 32
}
