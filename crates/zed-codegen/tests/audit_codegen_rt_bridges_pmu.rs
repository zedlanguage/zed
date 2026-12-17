//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed-codegen` Slice C1 (`rt_cmp`, `rt_owned`, `rt_type_test` hot paths).

#![forbid(unsafe_code)]
#![expect(
    clippy::expect_used,
    reason = "benchkit closure cannot return Result; fixtures are pre-validated"
)]

use std::cmp::Ordering;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, rt_owned};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn log_report(r: &ScalingReport) {
    eprintln!(
        "[pmu-c1] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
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

fn assert_linear(r: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    log_report(r);
    r.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    r.assert_bytes(bytes)?;
    assert!(
        r.work_ratio < HARD_LIMIT_RATIO && !r.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        r.name,
        r.work_ratio,
        PREFERRED_RATIO,
        r.metric
    );
    if let Some(br) = r.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            r.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn assert_o1(r: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    log_report(r);
    r.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r.assert_bytes(bytes)?;
    Ok(())
}

fn build_int_pvec(
    ctx: &mut RtContext,
    n: usize,
    last_delta: i64,
) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(n);
    for i in 0..n {
        let v = if i + 1 == n {
            (i as i64) + last_delta
        } else {
            i as i64
        };
        elems.push(OwnedWord::from_scalar(Word::int(v))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

fn build_disjoint_interval_set(ctx: &mut RtContext, n: usize) -> Result<OwnedWord, Box<dyn Error>> {
    let pairs: Vec<(i64, i64)> = (0..n as i64).map(|i| (i * 4, i * 4 + 1)).collect();
    Ok(ctx.heap.alloc_interval_set_owned(&pairs)?)
}

fn compile_type_test(raw: Vec<u8>) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let x = ParamSpec {
        name: Some(interner.intern("x")),
        fact: EdgeFact::unknown(),
    };
    let (fid, r, ps) = mb.begin_function(interner.intern("tt"), &[x], true, sp)?;
    let (_, bc) = mb.emit_const(r, ConstVal::Bytes(raw), EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, res) = mb.emit_prim(
        r,
        PrimOp::RangeContains,
        &[bc, ps[0]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(r, &[res])?;
    mb.set_entry(fid);
    let module = mb.finish();
    let rc = plan_module_rc(&module)?;
    Ok((JitModule::compile(&module, &rc, JitConfig::default())?, fid))
}

fn zedty_bytes(root: u32, count: u32, body: &[u8], u32s: &[u32]) -> Vec<u8> {
    let mut b = Vec::from(*b"ZEDTY\x01\x00\x00\x00");
    for v in [root, count] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    b.extend_from_slice(body);
    for &v in u32s {
        b.extend_from_slice(&v.to_le_bytes());
    }
    b
}

fn build_int_tuple(
    ctx: &mut RtContext,
    n: usize,
    last_delta: i64,
) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(n);
    for i in 0..n {
        let v = if i + 1 == n {
            (i as i64) + last_delta
        } else {
            i as i64
        };
        elems.push(OwnedWord::from_scalar(Word::int(v))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    Ok(ctx.heap.alloc_tuple_owned(&refs)?)
}

fn bench_rt_cmp_pvec_order_1x_to_8x() -> BenchRes {
    let mut ctx_s = RtContext::new(256);
    let a_s = build_int_tuple(&mut ctx_s, 1024, 0)?;
    let b_s = build_int_tuple(&mut ctx_s, 1024, 1)?;
    let mut ctx_l = RtContext::new(256);
    let a_l = build_int_tuple(&mut ctx_l, 8192, 0)?;
    let b_l = build_int_tuple(&mut ctx_l, 8192, 1)?;

    let report = check_scaling(
        "c1_rt_cmp_tuple_ieee_order_1024_to_8192",
        1024,
        7,
        |n| n == 1024,
        |&is_small| {
            let (ctx, lhs, rhs) = if is_small {
                (&ctx_s, &a_s, &b_s)
            } else {
                (&ctx_l, &a_l, &b_l)
            };
            let mut acc = 0usize;
            for _ in 0..8 {
                let ord = rt_owned::word_ref_ieee_order(
                    ctx,
                    lhs.as_ref(&ctx.heap).expect("live lhs"),
                    rhs.as_ref(&ctx.heap).expect("live rhs"),
                )
                .expect("order ok");
                if ord == Some(Some(Ordering::Less)) {
                    acc += 1;
                }
            }
            assert_eq!(acc, 8);
            let _ = black_box(acc);
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;

    ctx_s.heap.release(a_s)?;
    ctx_s.heap.release(b_s)?;
    ctx_l.heap.release(a_l)?;
    ctx_l.heap.release(b_l)?;
    assert_eq!(ctx_s.heap.live_objects(), 0);
    assert_eq!(ctx_l.heap.live_objects(), 0);
    Ok(())
}

fn bench_rt_cmp_interval_set_format_1x_to_8x() -> BenchRes {
    let mut ctx_s = RtContext::new(256);
    let is_s = build_disjoint_interval_set(&mut ctx_s, 1024)?;
    let mut ctx_l = RtContext::new(256);
    let is_l = build_disjoint_interval_set(&mut ctx_l, 8192)?;

    let report = check_scaling(
        "c1_rt_cmp_interval_set_canonical_fmt_1024_to_8192",
        1024,
        7,
        |n| n == 1024,
        |&is_small| {
            let (ctx, iset) = if is_small {
                (&ctx_s, &is_s)
            } else {
                (&ctx_l, &is_l)
            };
            let s = rt_owned::format_word_ref_canonical(
                ctx,
                iset.as_ref(&ctx.heap).expect("live iset"),
            )
            .expect("format ok");
            let _ = black_box(s.len());
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;

    ctx_s.heap.release(is_s)?;
    ctx_l.heap.release(is_l)?;
    assert_eq!(ctx_s.heap.live_objects(), 0);
    assert_eq!(ctx_l.heap.live_objects(), 0);
    Ok(())
}

fn bench_rt_type_test_scalar_o1_zero_alloc() -> BenchRes {
    let (jit, fid) = compile_type_test(zedty_bytes(0, 1, &[0, 2], &[]))?;
    let mut ctx = RtContext::new(256);
    let w_int = OwnedWord::from_scalar(Word::int(42))?;

    let report = check_scaling(
        "c1_rt_type_test_scalar_int_o1_zero_alloc",
        1024,
        7,
        |n| n,
        |&n| {
            let _ = black_box(n);
            let mut hits = 0usize;
            for _ in 0..256 {
                let out = jit
                    .call_func_owned(fid, &mut ctx, &[&w_int])
                    .expect("jit scalar type_test");
                if out.as_raw_word().as_bool() == Some(true) {
                    hits += 1;
                }
                ctx.heap.release(out).expect("release scalar");
            }
            let _ = black_box(hits);
        },
    )?;
    assert_o1(&report, BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn bench_rt_type_test_array_linear_1x_to_8x() -> BenchRes {
    let (jit, fid) = compile_type_test(zedty_bytes(1, 2, &[0, 2, 11], &[0]))?;
    let mut ctx_s = RtContext::new(256);
    let arr_s = build_int_pvec(&mut ctx_s, 1024, 0)?;
    let mut ctx_l = RtContext::new(256);
    let arr_l = build_int_pvec(&mut ctx_l, 8192, 0)?;

    let report = check_scaling(
        "c1_rt_type_test_array_pvec_int_1024_to_8192",
        1024,
        7,
        |n| n == 1024,
        |&is_small| {
            let (ctx, arr) = if is_small {
                (&mut ctx_s, &arr_s)
            } else {
                (&mut ctx_l, &arr_l)
            };
            let out = jit
                .call_func_owned(fid, ctx, &[arr])
                .expect("jit array type_test");
            assert_eq!(out.as_raw_word().as_bool(), Some(true));
            ctx.heap.release(out).expect("release bool");
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;

    ctx_s.heap.release(arr_s)?;
    ctx_l.heap.release(arr_l)?;
    assert_eq!(ctx_s.heap.live_objects(), 0);
    assert_eq!(ctx_l.heap.live_objects(), 0);
    Ok(())
}

fn verify_negative_controls() -> BenchRes {
    let quad_res = check_scaling(
        "c1_neg_control_quadratic",
        256,
        5,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            let _ = black_box(s);
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic loop must trigger WorkLimitExceeded, got {quad_res:?}"
    );

    let alloc = check_scaling(
        "c1_neg_control_unexpected_alloc",
        256,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            let _ = black_box(v.iter().sum::<u64>());
        },
    )?;
    assert!(
        matches!(
            alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating workload must trigger UnexpectedAllocation"
    );
    Ok(())
}

#[test]
fn audit_codegen_rt_bridges_pmu_scaling_and_negative_controls() -> BenchRes {
    bench_rt_cmp_pvec_order_1x_to_8x()?;
    bench_rt_cmp_interval_set_format_1x_to_8x()?;
    bench_rt_type_test_scalar_o1_zero_alloc()?;
    bench_rt_type_test_array_linear_1x_to_8x()?;
    verify_negative_controls()?;
    Ok(())
}
