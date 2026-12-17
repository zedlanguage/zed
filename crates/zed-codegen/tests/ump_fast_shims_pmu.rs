//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for `UMP-1B-SHIMS` unconditional statically-unique (`rc == 1`) Perceus shims.

#![expect(
    clippy::undocumented_unsafe_blocks,
    reason = "Direct C-ABI tests of unsafe UMP-1B shims on controlled test heaps"
)]
#![expect(
    unsafe_code,
    reason = "benchmarking C-ABI extern \"C\" UMP-1B-SHIMS runtime bridges"
)]
use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::abi_map::AtomTable;
use zed_codegen::rt_ump_fast::{
    zed_jit_atom_wrap_reuse_unique_owned, zed_jit_record_make_reuse_unique_owned,
    zed_jit_record_take_unique_owned, zed_jit_tuple_reuse_unique_owned,
    zed_jit_tuple_take_unique_owned,
};
use zed_intern::Interner;
use zed_rt::abi::zed_rt_drop_unique;
use zed_rt::{RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct UniqueFixture {
    state: RefCell<(RtContext, Word)>,
    param: usize,
}

impl Drop for UniqueFixture {
    fn drop(&mut self) {
        let (ctx, cur) = self.state.get_mut();
        unsafe { zed_rt_drop_unique(ctx, *cur) };
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

fn make_atom_table() -> AtomTable {
    let mut interner = Interner::new();
    AtomTable::from_interner(&mut interner)
}

fn log_report(r: &ScalingReport) {
    eprintln!(
        "[pmu-ump1b] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        r.name,
        r.metric,
        r.small_n,
        r.large_n,
        r.work_small,
        r.work_large,
        r.work_ratio,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio
    );
}

fn assert_linear_zero_alloc(r: &ScalingReport) -> Result<(), BenchError> {
    log_report(r);
    r.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    r.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        r.work_ratio < HARD_LIMIT_RATIO && !r.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        r.name,
        r.work_ratio,
        PREFERRED_RATIO,
        r.metric
    );
    Ok(())
}

fn assert_const_zero_alloc(r: &ScalingReport) -> Result<(), BenchError> {
    log_report(r);
    r.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        r.work_ratio <= 1.5,
        "{} expected O(1) (<= 1.5x), got {:.2}x ({:?})",
        r.name,
        r.work_ratio,
        r.metric
    );
    Ok(())
}

#[test]
fn pmu_tuple_reuse_unique_linear_zero_alloc() -> BenchRes {
    let at = make_atom_table();
    let report = check_scaling(
        "ump1b_tuple_reuse_unique",
        2_000,
        16_000,
        |n| {
            let mut ctx = RtContext::new(256);
            let tup = unsafe {
                ctx.heap
                    .alloc_tuple(&[Word::int(0), Word::int(1), Word::int(2)])
                    .expect("alloc tup")
            };
            UniqueFixture {
                state: RefCell::new((ctx, tup)),
                param: n,
            }
        },
        |fix| {
            let mut guard = fix.state.borrow_mut();
            let (ctx, cur) = &mut *guard;
            for i in 0..fix.param {
                let items = [Word::int(i as i64), Word::int(i as i64 + 1), Word::int(42)];
                *cur = unsafe {
                    zed_jit_tuple_reuse_unique_owned(
                        ctx,
                        &raw const at,
                        cur.tag(),
                        cur.payload(),
                        items.as_ptr(),
                        items.len(),
                    )
                };
            }
            black_box(cur.payload())
        },
    )?;
    assert_linear_zero_alloc(&report)?;
    Ok(())
}

#[test]
fn pmu_record_make_reuse_unique_linear_zero_alloc() -> BenchRes {
    let at = make_atom_table();
    let report = check_scaling(
        "ump1b_record_make_reuse_unique",
        2_000,
        16_000,
        |n| {
            let mut ctx = RtContext::new(256);
            let rec = unsafe {
                ctx.heap
                    .alloc_record(&[(1, Word::int(0)), (2, Word::int(1)), (3, Word::int(2))])
                    .expect("alloc rec")
            };
            UniqueFixture {
                state: RefCell::new((ctx, rec)),
                param: n,
            }
        },
        |fix| {
            let mut guard = fix.state.borrow_mut();
            let (ctx, cur) = &mut *guard;
            for i in 0..fix.param {
                let items = [
                    Word::atom(1),
                    Word::int(i as i64),
                    Word::atom(2),
                    Word::int(i as i64 + 1),
                    Word::atom(3),
                    Word::int(9),
                ];
                *cur = unsafe {
                    zed_jit_record_make_reuse_unique_owned(
                        ctx,
                        &raw const at,
                        cur.tag(),
                        cur.payload(),
                        items.as_ptr(),
                        items.len(),
                    )
                };
            }
            black_box(cur.payload())
        },
    )?;
    assert_linear_zero_alloc(&report)?;
    Ok(())
}

#[test]
fn pmu_atom_wrap_reuse_unique_linear_zero_alloc() -> BenchRes {
    let at = make_atom_table();
    let report = check_scaling(
        "ump1b_atom_wrap_reuse_unique",
        2_000,
        16_000,
        |n| {
            let mut ctx = RtContext::new(256);
            let ap = unsafe {
                ctx.heap
                    .alloc_atom_payload(10, Word::int(0))
                    .expect("alloc ap")
            };
            UniqueFixture {
                state: RefCell::new((ctx, ap)),
                param: n,
            }
        },
        |fix| {
            let mut guard = fix.state.borrow_mut();
            let (ctx, cur) = &mut *guard;
            for i in 0..fix.param {
                let items = [Word::int(i as i64)];
                *cur = unsafe {
                    zed_jit_atom_wrap_reuse_unique_owned(
                        ctx,
                        &raw const at,
                        cur.tag(),
                        cur.payload(),
                        10 + (i as u32 & 7),
                        items.as_ptr(),
                        items.len(),
                    )
                };
            }
            black_box(cur.payload())
        },
    )?;
    assert_linear_zero_alloc(&report)?;
    Ok(())
}

#[test]
fn pmu_tuple_take_and_record_take_unique_o1_zero_alloc() -> BenchRes {
    let at = make_atom_table();
    let tup_report = check_scaling(
        "ump1b_tuple_take_unique_o1",
        16,
        128,
        |arity| {
            let mut ctx = RtContext::new(256);
            let elems: Vec<Word> = (0..arity).map(|i| Word::int(i as i64)).collect();
            let tup = unsafe { ctx.heap.alloc_tuple(&elems).expect("alloc tup") };
            UniqueFixture {
                state: RefCell::new((ctx, tup)),
                param: arity - 1,
            }
        },
        |fix| {
            let mut guard = fix.state.borrow_mut();
            let (ctx, tup) = &mut *guard;
            let mut acc = 0u64;
            for _ in 0..4_000 {
                let v = unsafe {
                    zed_jit_tuple_take_unique_owned(
                        ctx,
                        &raw const at,
                        tup.tag(),
                        tup.payload(),
                        fix.param,
                    )
                };
                acc = acc.wrapping_add(v.payload());
            }
            black_box(acc)
        },
    )?;
    assert_const_zero_alloc(&tup_report)?;

    let rec_report = check_scaling(
        "ump1b_record_take_unique_o1",
        16,
        128,
        |tag_offset| {
            let mut ctx = RtContext::new(256);
            let fields = [
                (tag_offset as u32, Word::int(11)),
                (tag_offset as u32 + 1, Word::int(22)),
                (tag_offset as u32 + 2, Word::int(33)),
            ];
            let rec = unsafe { ctx.heap.alloc_record(&fields).expect("alloc rec") };
            UniqueFixture {
                state: RefCell::new((ctx, rec)),
                param: tag_offset + 1,
            }
        },
        |fix| {
            let mut guard = fix.state.borrow_mut();
            let (ctx, rec) = &mut *guard;
            let mut acc = 0u64;
            for _ in 0..4_000 {
                let v = unsafe {
                    zed_jit_record_take_unique_owned(
                        ctx,
                        &raw const at,
                        rec.tag(),
                        rec.payload(),
                        fix.param as u32,
                    )
                };
                acc = acc.wrapping_add(v.payload());
            }
            black_box(acc)
        },
    )?;
    assert_const_zero_alloc(&rec_report)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> BenchRes {
    let quad = check_scaling(
        "ump1b_neg_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let leaky = check_scaling(
        "ump1b_neg_unexpected_alloc",
        100,
        800,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let bytes_err = leaky.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(bytes_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {bytes_err:?}"
    );
    Ok(())
}
