//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for the
//! BLAKE3 fact-address memoization subsystem (`R5-02b/fact-cache`,
//! `design/05-05 §4`).
//!
//! Enforces:
//! - `memo_arena_insert_and_hit_1024_to_8192`: `O(n)` (`<= 9.0x` work & bytes,
//!   `MustAllocate`, deferred cleanup outside measured closure),
//! - `memo_arena_steady_hit_zero_alloc_1024_to_8192`: `O(n)` (`<= 9.0x` work,
//!   **`BytesExpectation::ExpectZero` `0 -> 0` B**),
//! - `memo_factored_invariant_key_o1_vs_input_size`: **`O(1)` (`<= 1.5x` work,
//!   `BytesExpectation::ExpectZero` `0 -> 0` B)** proving SCC-invariant context
//!   factoring hashes invariant payloads once outside the lookup hot loop,
//! - `concurrent_memo_arena_insert_hit_1024_to_8192`: `O(n)` (`<= 9.0x` work &
//!   bytes, `MustAllocate`) for CAS-based `ConcurrentHashGrow`,
//! - Negative controls proving both quadratic work regression (`WorkLimitExceeded`)
//!   and unexpected heap allocation (`UnexpectedAllocation`) fail cleanly.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::{
    ConcurrentMemoArena, FactAddr, FactDomain, FactHasher, MemoArena, MemoContextId, OwnedWord,
    PromotedWord, RtHeap, Word,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn precompute_keys(n: usize) -> Vec<FactAddr> {
    let mut keys = Vec::with_capacity(n);
    for i in 0..n {
        let mut h = FactHasher::new(FactDomain::FactAddr);
        h.write_u64(i as u64);
        keys.push(h.finish());
    }
    keys
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    eprintln!(
        "[memo_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn assert_o1_zero_alloc(rep: &ScalingReport) -> TestResult {
    eprintln!(
        "[memo_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= 1.5,
        "{} expected O(1) <= 1.5x, got {:.2}x",
        rep.name,
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn memo_hardware_pmu_scaling_suite() -> TestResult {
    // 1. Sequential MemoArena insert + hit scaling (1,024 -> 8,192 entries, O(n) work & bytes).
    let r_seq_ins = check_scaling_fresh(
        "memo_arena_insert_and_hit_1024_to_8192",
        1_024,
        3,
        |n| (RtHeap::new(), precompute_keys(n)),
        |(heap, keys)| {
            let mut arena = MemoArena::new();
            for (idx, &k) in keys.iter().enumerate() {
                let _ =
                    arena.insert_with_digest(&heap, k, OwnedWord::int(idx as i64), k, idx as u64);
            }
            let mut sum = 0i64;
            for &k in &keys {
                if let Ok(Some((wref, _))) = arena.get_ref(&heap, k) {
                    sum = sum.wrapping_add(wref.as_word().as_int().unwrap_or(0));
                }
            }
            black_box((sum, arena, heap, keys))
        },
    )?;
    assert_linear(
        &r_seq_ins,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. Sequential MemoArena steady-state hit scaling (1,024 -> 8,192 lookups, 0 -> 0 B alloc).
    let r_seq_hit = check_scaling(
        "memo_arena_steady_hit_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| {
            let heap = RtHeap::new();
            let keys = precompute_keys(n);
            let mut arena = MemoArena::new();
            for (idx, &k) in keys.iter().enumerate() {
                let _ = arena.insert_with_digest(&heap, k, OwnedWord::int(idx as i64), k, 1);
            }
            (heap, arena, keys)
        },
        |(heap, arena, keys)| {
            let mut sum = 0i64;
            for _round in 0..8 {
                for &k in keys {
                    if let Ok(Some((wref, _))) = arena.get_ref(heap, k) {
                        sum = sum.wrapping_add(wref.as_word().as_int().unwrap_or(0));
                    }
                }
            }
            black_box(sum)
        },
    )?;
    assert_linear(
        &r_seq_hit,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. SCC-invariant context factoring: O(1) <= 1.5x work & 0 B alloc even as the
    //    invariant payload array grows 8x (1,024 -> 8,192 elements) in setup!
    struct FactoredFixture {
        heap: RtHeap,
        invariant_arr: OwnedWord,
        ctx: Option<MemoContextId>,
        arena: MemoArena,
    }
    impl Drop for FactoredFixture {
        fn drop(&mut self) {
            let _ = self.arena.release_all(&mut self.heap);
            let arr = std::mem::replace(&mut self.invariant_arr, OwnedWord::unit());
            let _ = self.heap.release(arr);
            debug_assert_eq!(self.heap.live_objects(), 0);
        }
    }

    let r_factored_o1 = check_scaling(
        "memo_factored_invariant_key_o1_vs_input_size",
        1_024,
        3,
        |inv_len| {
            let mut heap = RtHeap::new();
            let scalars: Vec<OwnedWord> = (0..inv_len).map(|i| OwnedWord::int(i as i64)).collect();
            let refs: Vec<&OwnedWord> = scalars.iter().collect();
            let invariant_arr = heap
                .alloc_array_owned(&refs)
                .unwrap_or_else(|_| OwnedWord::unit());
            let mut h_fn = FactHasher::new(FactDomain::FactAddr);
            h_fn.write_str("scc.dp.kernel");
            let fn_addr = h_fn.finish();
            let ctx = invariant_arr
                .as_ref(&heap)
                .ok()
                .and_then(|r| FactHasher::factor_context(&heap, fn_addr, &[r]).ok());
            let mut arena = MemoArena::new();
            if let Some(c) = ctx {
                for i in 0..256i64 {
                    if let Ok(k) = FactHasher::factored_key_scalars(c, &[Word::int(i)]) {
                        let _ = arena.insert_with_digest(&heap, k, OwnedWord::int(i * 3), k, 1);
                    }
                }
            }
            FactoredFixture {
                heap,
                invariant_arr,
                ctx,
                arena,
            }
        },
        |fix| {
            let mut acc = 0i64;
            if let Some(c) = fix.ctx {
                for step in 0..2_048i64 {
                    if let Ok(k) = FactHasher::factored_key_scalars(c, &[Word::int(step & 255)])
                        && let Ok(Some((wref, _))) = fix.arena.get_ref(&fix.heap, k)
                    {
                        acc = acc.wrapping_add(wref.as_word().as_int().unwrap_or(0));
                    }
                }
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&r_factored_o1)?;

    // 4. ConcurrentMemoArena (ConcurrentHashGrow) insert + hit scaling (1,024 -> 8,192).
    let r_conc = check_scaling_fresh(
        "concurrent_memo_arena_insert_hit_1024_to_8192",
        1_024,
        3,
        precompute_keys,
        |keys| {
            let arena = ConcurrentMemoArena::new();
            for (idx, &k) in keys.iter().enumerate() {
                if let Ok(p) = PromotedWord::from_scalar(Word::int(idx as i64)) {
                    let _ = arena.insert(k, p, k, idx as u64);
                }
            }
            let mut sum = 0i64;
            for &k in &keys {
                if let Some(hit) = arena.get(k) {
                    sum = sum.wrapping_add(hit.word.as_int().unwrap_or(0));
                }
            }
            black_box((sum, arena, keys))
        },
    )?;
    assert_linear(
        &r_conc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5. Negative controls: prove quadratic work and unexpected heap allocation are rejected.
    let neg_quad = check_scaling(
        "memo_negative_control_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x5a5a);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "memo_negative_control_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    let alloc_err = neg_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control must fail with UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
