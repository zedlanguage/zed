//! Hardware-PMU `1x -> 8x` zero-allocation (`ExpectZero`, `0 -> 0 B`) scaling
//! verification for `RtHeap::cmp_words` on `Utf8String` (`RopeLeaf`) and `Bytes`
//! (`BytesSlice`) (`shard_e_syntax_types.md` Finding 4, `ZED_BENCH_REQUIRE_PMU=1`).

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
};
use zed_rt::{RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct CmpFixture {
    ctx: RtContext,
    str_a: Word,
    str_b: Word,
    bytes_a: Word,
    bytes_b: Word,
}

impl Drop for CmpFixture {
    fn drop(&mut self) {
        #[expect(
            unsafe_code,
            reason = "releasing live words allocated on self.ctx.heap during fixture teardown"
        )]
        // SAFETY: All four words belong to `self.ctx.heap` and are released exactly once.
        unsafe {
            for w in [self.str_a, self.str_b, self.bytes_a, self.bytes_b] {
                let _ = self.ctx.heap.dec_rc(w);
            }
        }
    }
}

fn build_fixture(n: usize) -> CmpFixture {
    let mut ctx = RtContext::default();
    let prefix = "x".repeat(n.saturating_sub(1));
    let sa = format!("{prefix}a");
    let sb = format!("{prefix}b");
    let ba = vec![0x5Au8; n.max(1)];
    let mut bb = ba.clone();
    if let Some(last) = bb.last_mut() {
        *last = 0x5B;
    }
    let str_a = ctx.heap.alloc_rope_str(&sa).unwrap_or(Word::unit());
    let str_b = ctx.heap.alloc_rope_str(&sb).unwrap_or(Word::unit());
    let bytes_a = ctx.heap.alloc_bytes(&ba).unwrap_or(Word::unit());
    let bytes_b = ctx.heap.alloc_bytes(&bb).unwrap_or(Word::unit());
    assert!(
        str_a.is_heap_ptr()
            && str_b.is_heap_ptr()
            && bytes_a.is_heap_ptr()
            && bytes_b.is_heap_ptr()
    );
    CmpFixture {
        ctx,
        str_a,
        str_b,
        bytes_a,
        bytes_b,
    }
}

#[test]
fn word_cmp_rope_and_bytes_scale_with_zero_heap_allocations() -> TestRes {
    // 1. O(1) fixed-size RopeLeaf comparison inside 1x -> 8x map-like probe: 0 -> 0 B!
    let rep_str_o1 = check_scaling(
        "rt_word_cmp_rope_leaf_zero_alloc_o1",
        64,
        5,
        |_| build_fixture(32),
        |fx| {
            #[expect(
                unsafe_code,
                reason = "benchmarking RtHeap::cmp_words on live pre-allocated RopeLeaf words"
            )]
            // SAFETY: `fx.str_a` and `fx.str_b` are live words on `fx.ctx.heap`.
            let ord = unsafe { fx.ctx.heap.cmp_words(fx.str_a, fx.str_b) };
            black_box(ord.is_ok())
        },
    )?;
    eprintln!("{rep_str_o1:?}");
    rep_str_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_str_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. O(1) fixed-size BytesSlice comparison: 0 -> 0 B!
    let rep_bytes_o1 = check_scaling(
        "rt_word_cmp_bytes_slice_zero_alloc_o1",
        64,
        5,
        |_| build_fixture(32),
        |fx| {
            #[expect(
                unsafe_code,
                reason = "benchmarking RtHeap::cmp_words on live pre-allocated BytesSlice words"
            )]
            // SAFETY: `fx.bytes_a` and `fx.bytes_b` are live words on `fx.ctx.heap`.
            let ord = unsafe { fx.ctx.heap.cmp_words(fx.bytes_a, fx.bytes_b) };
            black_box(ord.is_ok())
        },
    )?;
    eprintln!("{rep_bytes_o1:?}");
    rep_bytes_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_bytes_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 3. Linear byte-length scan on RopeLeaf (1 KiB -> 8 KiB): O(N) work AND 0 -> 0 B!
    let rep_str_lin = check_scaling(
        "rt_word_cmp_rope_leaf_linear_zero_alloc_1k_to_8k",
        1024,
        5,
        build_fixture,
        |fx| {
            #[expect(
                unsafe_code,
                reason = "benchmarking linear RopeLeaf byte comparison on live words"
            )]
            // SAFETY: `fx.str_a` and `fx.str_b` are live words on `fx.ctx.heap`.
            let ord = unsafe { fx.ctx.heap.cmp_words(fx.str_a, fx.str_b) };
            black_box(ord.is_ok())
        },
    )?;
    eprintln!("{rep_str_lin:?}");
    rep_str_lin.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_str_lin.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Negative control A: quadratic work fails closed.
    let quad = check_scaling(
        "rt_word_cmp_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 5. Negative control B: ExpectZero fails closed when heap allocation occurs.
    let alloc = check_scaling(
        "rt_word_cmp_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
