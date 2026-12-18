//! Core-0 Hardware-PMU `1x -> 8x` scaling & Before/After speedup benchmarks for
//! `RtHeap`, `FlatSlab`, `FlatVec`, `PairSlab`, `RcFast`, and `RegionArena`, plus
//! fail-closed negative controls and `ZED_RT_ASSERT_UNIQUE=1` soundness checks.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::abi::{zed_rt_array_set_reuse, zed_rt_par_fold_seq_canonical};
use zed_rt::{RtContext, RtError, RtHeap, Word, par_fold_carrier, par_fold_op, par_fold_policy};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn log_and_assert_linear(label: &str, rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[rt_fastpath_pmu] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if matches!(bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(
            br <= HARD_LIMIT_RATIO,
            "{label}: bytes ratio {br:.2}x >= {HARD_LIMIT_RATIO:.2}x"
        );
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[rt_fastpath_pmu] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises FlatSlab recycle burst on local RtHeap"
)]
fn pmu_flat_slab_recycle_burst_1k_to_8k() -> TestRes {
    let rep = check_scaling(
        "flat_slab_recycle_burst_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let mut heap = RtHeap::new();
            let seed = [1_i64, 2, 3, 4, 5, 6, 7, 8];
            let w = heap.alloc_flat_i64(&seed, 8).expect("seed flat_i64");
            // SAFETY: `w` belongs exclusively to `heap`.
            unsafe { heap.dec_rc(w).expect("warm slab") };
            (n, RefCell::new(heap))
        },
        |(n, heap_cell)| -> Result<u64, RtError> {
            let mut heap = heap_cell.borrow_mut();
            let seed = [1_i64, 2, 3, 4, 5, 6, 7, 8];
            let mut acc = 0_u64;
            for _ in 0..*n {
                let w = heap.alloc_flat_i64(&seed, 8)?;
                acc = acc.wrapping_add(w.payload_bits());
                // SAFETY: `w` is live and uniquely owned on `heap`.
                unsafe { heap.dec_rc(w)? };
            }
            debug_assert_eq!(heap.live_objects(), 0);
            Ok(black_box(acc))
        },
    )?;
    log_and_assert_linear(
        "flat_slab_recycle_burst",
        &rep,
        BytesExpectation::ExpectZero,
    )
}

#[test]
#[expect(unsafe_code, reason = "exercises RC=1 FlatVec in-place push")]
fn pmu_flat_vec_rc1_push_inplace_1k_to_8k() -> TestRes {
    let rep = check_scaling_fresh(
        "flat_vec_rc1_push_inplace_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let mut heap = RtHeap::new();
            let w = heap.alloc_flat_i64(&[], n).expect("reserve flat_i64");
            (heap, w, n)
        },
        |(mut heap, mut w, n)| -> Result<(RtHeap, Word), RtError> {
            // SAFETY: `w` is uniquely owned (`RC=1`) on `heap`.
            unsafe {
                for i in 0..n as i64 {
                    w = heap.flat_push(w, Word::int(i))?;
                }
            }
            Ok(black_box((heap, w)))
        },
    )?;
    log_and_assert_linear("flat_vec_rc1_push", &rep, BytesExpectation::ExpectZero)
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises C-ABI array_any_set_reuse on RC=1 FlatI64"
)]
fn pmu_flat_vec_rc1_array_any_set_1k_to_8k() -> TestRes {
    let rep = check_scaling(
        "flat_vec_rc1_array_any_set_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let mut ctx = RtContext::new(256);
            let init = vec![0_i64; 128];
            let w = ctx.heap.alloc_flat_i64(&init, 128).expect("alloc flat_i64");
            (n, RefCell::new((ctx, w)))
        },
        |(n, cell)| {
            let mut guard = cell.borrow_mut();
            let (ref mut ctx, ref mut w) = *guard;
            for i in 0..*n {
                let idx = i & 127;
                // SAFETY: `ctx` is exclusively borrowed and `*w` is a live `RC=1` `FlatI64`.
                *w = unsafe { zed_rt_array_set_reuse(ctx, *w, idx, Word::int(i as i64)) };
            }
            black_box(w.payload_bits())
        },
    )?;
    log_and_assert_linear("flat_vec_array_any_set", &rep, BytesExpectation::ExpectZero)
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises serial FlatI64 par_fold_seq_canonical"
)]
fn pmu_flat_vec_i64_fold_add_2k_to_16k() -> TestRes {
    let flags = (u32::from(par_fold_policy::CANONICAL_TREE) << 4)
        | (u32::from(par_fold_carrier::INT) << 6)
        | (1_u32 << 16);
    let rep = check_scaling(
        "flat_vec_i64_fold_add_2k_to_16k",
        2_000,
        RUNS,
        |n| {
            let mut ctx = RtContext::new(256);
            let data: Vec<i64> = (0..n as i64).map(|i| (i & 1023) - 512).collect();
            let w = ctx.heap.alloc_flat_i64(&data, n).expect("alloc flat_i64");
            RefCell::new((ctx, w))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ref mut ctx, w) = *guard;
            // SAFETY: `ctx` is exclusively borrowed and `w` is a live `FlatI64`.
            let out =
                unsafe { zed_rt_par_fold_seq_canonical(ctx, w, par_fold_op::ADD, flags, 41, 42) };
            black_box(out.payload_bits())
        },
    )?;
    log_and_assert_linear("flat_vec_i64_fold_add", &rep, BytesExpectation::ExpectZero)
}

#[test]
fn pmu_region_arena_bump_alloc_1k_to_8k() -> TestRes {
    let rep = check_scaling(
        "region_arena_bump_alloc_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let mut heap = RtHeap::new();
            heap.set_arena_chunk_bytes(1024 * 1024);
            let m = heap.enter_region();
            let _ = heap.alloc_arena_tuple(&[Word::int(0), Word::int(1)]);
            heap.leave_region(m);
            (n, RefCell::new(heap))
        },
        |(n, heap_cell)| -> Result<u64, RtError> {
            let mut heap = heap_cell.borrow_mut();
            let mark = heap.enter_region();
            let mut last = 0_u64;
            for i in 0..*n {
                let w = heap.alloc_arena_tuple(&[Word::int(i as i64), Word::int(1)])?;
                last = w.payload_bits();
            }
            heap.leave_region(mark);
            debug_assert_eq!(heap.live_objects(), 0);
            Ok(black_box(last))
        },
    )?;
    log_and_assert_linear(
        "region_arena_bump_alloc",
        &rep,
        BytesExpectation::ExpectZero,
    )
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises PairSlab Tuple2 fresh chunk bump + teardown"
)]
fn pmu_pair_slab_tuple2_fresh_1k_to_8k() -> TestRes {
    let rep = check_scaling_fresh(
        "pair_slab_tuple2_fresh_1k_to_8k",
        1_000,
        RUNS,
        |n| (RtHeap::new(), Vec::with_capacity(n), n),
        |(mut heap, mut words, n)| -> Result<(RtHeap, Vec<Word>), RtError> {
            // SAFETY: immediate integers require no RC retain on `heap`.
            unsafe {
                for i in 0..n as i64 {
                    words.push(heap.alloc_tuple_pair_owned(Word::int(i), Word::int(i + 1))?);
                }
            }
            Ok(black_box((heap, words)))
        },
    )?;
    log_and_assert_linear(
        "pair_slab_tuple2_fresh",
        &rep,
        BytesExpectation::MustAllocate,
    )
}

#[test]
#[expect(unsafe_code, reason = "exercises PairSlab Tuple2 warm recycle burst")]
fn pmu_pair_slab_tuple2_recycle_1k_to_8k() -> TestRes {
    let rep = check_scaling(
        "pair_slab_tuple2_recycle_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let mut heap = RtHeap::new();
            // SAFETY: immediate integers on local `heap`.
            unsafe {
                let w = heap
                    .alloc_tuple_pair_owned(Word::int(1), Word::int(2))
                    .expect("warm tuple2");
                heap.dec_rc(w).expect("recycle tuple2");
            }
            (n, RefCell::new(heap))
        },
        |(n, heap_cell)| -> Result<u64, RtError> {
            let mut heap = heap_cell.borrow_mut();
            let mut acc = 0_u64;
            // SAFETY: immediate integers on local `heap`.
            unsafe {
                for i in 0..*n as i64 {
                    let w = heap.alloc_tuple_pair_owned(Word::int(i), Word::int(i + 1))?;
                    acc = acc.wrapping_add(w.payload_bits());
                    heap.dec_rc(w)?;
                }
            }
            debug_assert_eq!(heap.live_objects(), 0);
            Ok(black_box(acc))
        },
    )?;
    log_and_assert_linear(
        "pair_slab_tuple2_recycle",
        &rep,
        BytesExpectation::ExpectZero,
    )
}

#[test]
#[expect(unsafe_code, reason = "exercises RcFast inc_rc + dec_rc burst")]
fn pmu_rc_fast_inc_dec_burst_2k_to_16k() -> TestRes {
    let rep = check_scaling(
        "rc_fast_inc_dec_burst_2k_to_16k",
        2_000,
        RUNS,
        |n| {
            let mut heap = RtHeap::new();
            let w = heap.alloc_flat_i64(&[7, 11, 13, 17], 4).expect("alloc");
            (n, RefCell::new((heap, w)))
        },
        |(n, cell)| -> Result<u64, RtError> {
            let mut guard = cell.borrow_mut();
            let (ref mut heap, w) = *guard;
            // SAFETY: `w` is live on `heap` with balanced `inc_rc`/`dec_rc`.
            unsafe {
                for _ in 0..*n {
                    heap.inc_rc(w)?;
                    heap.dec_rc(w)?;
                }
            }
            debug_assert_eq!(heap.live_objects(), 1);
            Ok(black_box(w.payload_bits()))
        },
    )?;
    log_and_assert_linear("rc_fast_inc_dec_burst", &rep, BytesExpectation::ExpectZero)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "rt_fastpath_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let unexp = check_scaling(
        "rt_fastpath_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0_u64; n].len()),
    )?;
    assert!(matches!(
        unexp.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let missing = check_scaling(
        "rt_fastpath_neg_missing_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(n.wrapping_mul(3)),
    )?;
    assert!(matches!(
        missing.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercises C-ABI par_fold and array_any fast/slow paths"
)]
fn fastpath_edge_coverage() -> TestRes {
    let mut ctx = RtContext::new(64);
    let cptr: *mut RtContext = &mut ctx;
    let flags = (u32::from(par_fold_policy::CANONICAL_TREE) << 4)
        | (u32::from(par_fold_carrier::INT) << 6)
        | (1_u32 << 16);

    // flat_vec_fold: MIN (decreasing), MAX (both arms), BIT_AND, BIT_OR, BIT_XOR, MUL + overflow
    let vals = [10_i64, 3, 15, 7, 1, 12];
    let flat = ctx.heap.alloc_flat_i64(&vals, vals.len())?;
    // SAFETY: `cptr` is exclusively borrowed and `flat` is a live FlatI64 word.
    unsafe {
        assert_eq!(
            zed_rt_par_fold_seq_canonical(cptr, flat, par_fold_op::MIN, flags, 41, 42),
            Word::int(1)
        );
        assert_eq!(
            zed_rt_par_fold_seq_canonical(cptr, flat, par_fold_op::MAX, flags, 41, 42),
            Word::int(15)
        );
        assert_eq!(
            zed_rt_par_fold_seq_canonical(cptr, flat, par_fold_op::BIT_AND, flags, 41, 42),
            Word::int(0)
        );
        assert_eq!(
            zed_rt_par_fold_seq_canonical(cptr, flat, par_fold_op::BIT_OR, flags, 41, 42),
            Word::int(15)
        );
        assert_eq!(
            zed_rt_par_fold_seq_canonical(cptr, flat, par_fold_op::BIT_XOR, flags, 41, 42),
            Word::int(12)
        );
        assert_eq!(
            zed_rt_par_fold_seq_canonical(cptr, flat, par_fold_op::MUL, flags, 41, 42),
            Word::int(37_800)
        );
    }
    // SAFETY: word was allocated on `ctx.heap` and is live.
    unsafe {
        ctx.heap.dec_rc(flat)?;
    }

    let ov = ctx.heap.alloc_flat_i64(&[i64::MAX, 2], 2)?;
    // SAFETY: `cptr` is exclusively borrowed and `ov` is a live FlatI64 word.
    let ov_out =
        unsafe { zed_rt_par_fold_seq_canonical(cptr, ov, par_fold_op::MUL, flags, 41, 42) };
    assert!(ov_out.is_atom());
    // SAFETY: word was allocated on `ctx.heap` and is live.
    unsafe {
        ctx.heap.dec_rc(ov)?;
    }

    // flat_vec_ops: shared FlatI64 lazy set (>= 64) + FlatF64 push
    let big: Vec<i64> = (0..80).collect();
    let shared = ctx.heap.alloc_flat_i64(&big, big.len())?;
    // SAFETY: word was allocated on `ctx.heap` and is live.
    unsafe {
        ctx.heap.inc_rc(shared)?;
    }
    // SAFETY: `cptr` is exclusively borrowed and `shared` is live.
    let promoted = unsafe { zed_rt_array_set_reuse(cptr, shared, 5, Word::int(999)) };
    // SAFETY: word was allocated on `ctx.heap` and is live (`rc == 1`).
    unsafe {
        ctx.heap.inc_rc(shared)?;
    }
    // SAFETY: `cptr` is exclusively borrowed and `shared` is live (`rc == 2`).
    let promoted_any = unsafe { zed_rt_array_set_reuse(cptr, shared, 5, Word::bool(true)) };
    // SAFETY: words were allocated on `ctx.heap` and are live.
    unsafe {
        ctx.heap.dec_rc(shared)?;
        ctx.heap.dec_rc(promoted)?;
        ctx.heap.dec_rc(promoted_any)?;
    }

    let fvec = ctx.heap.alloc_flat_f64(&[1.5_f64, 2.5], 4)?;
    // SAFETY: `cptr` is exclusively borrowed and `fvec` is live.
    let fvec2 = unsafe { zed_rt::abi::zed_rt_array_push(cptr, fvec, Word::f64(3.5)) };
    // SAFETY: word was allocated on `ctx.heap` and is live.
    unsafe {
        ctx.heap.dec_rc(fvec2)?;
    }

    // region_arena_abi: empty + OOM error paths
    let m = ctx.heap.enter_region();
    let _z0 = ctx.heap.alloc_arena_flat_i64(0)?;
    let _t0 = ctx.heap.alloc_arena_tuple(&[])?;
    ctx.heap.leave_region(m);
    let mut tight = RtHeap::with_memory_limit(64);
    let mt = tight.enter_region();
    assert!(tight.alloc_arena_flat_i64(16).is_err());
    assert!(tight.alloc_arena_flat_i64(usize::MAX).is_err());
    assert!(tight.alloc_arena_flat_i64(u32::MAX as usize).is_err());
    assert!(tight.alloc_arena_tuple(&[Word::int(1); 16]).is_err());
    tight.leave_region(mt);
    Ok(())
}
