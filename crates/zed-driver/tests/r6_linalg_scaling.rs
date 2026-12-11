//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `R6-02a/linalg-lower`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`):
//! 1. `r6_linalg_lower_ir_tiling_64_to_512`: `O(N)` `plan_tiled_matmul` +
//!    `dump_linalg_kernel_clif` over `64 -> 512` tiled contractions (`MustAllocate`,
//!    `<= 9.0x` work & bytes, returning `black_box(outputs)` so `Drop` executes
//!    strictly outside the PMU window).
//! 2. `r6_linalg_lower_swizzle_cert_64_to_512`: `O(N)` `plan_swizzle_addr_eval` +
//!    `dump_linalg_kernel_clif` over `64 -> 512` GF(2) XOR swizzled layouts
//!    (`MustAllocate`, `<= 9.0x` work & bytes, zero drop noise inside closure).
//! 3. `r6_linalg_lower_tile_stride_zero_alloc_1024_to_8192`: `O(N)` strictly
//!    zero-allocation `check_tile_and_stride_zero_alloc` + `check_non_aliasing_output`
//!    (`ExpectZero` `0 -> 0 B`, `<= 9.0x` work).
//! 4. `r6_linalg_wired_dot_jit_1024_to_8192`: `O(N)` real-`.zed` `dot` compiled
//!    through `compile_source` into a native Cranelift linalg kernel
//!    (`linalg_kernels_lowered >= 1`), measured on pre-built vectors (`MustAllocate`,
//!    `<= 9.0x` work & bytes, zero Perceus RC leaks).
//! 5. Quadratic (`WorkLimitExceeded`) & allocating-in-`ExpectZero` (`UnexpectedAllocation`)
//!    negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::linalg::{
    BufferSpan, DenseMatDesc, ScalarElemType, SwizzleAddrMode, TileConfig,
    check_non_aliasing_output, check_tile_and_stride_zero_alloc, dump_linalg_kernel_clif,
    plan_swizzle_addr_eval, plan_tiled_matmul,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, compile_source};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::layout::{LayoutDim, LayoutSwizzle, SwizzleSpec, ZirLayout};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_alloc(report: &ScalingReport) {
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below 4.0x",
        report.name,
        report.work_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must record heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(!report.above_preferred, "{} above preferred", report.name);
}

fn log_report(rep: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric,
    );
}

struct TiledBenchItem {
    symbol: String,
    a: ZirLayout,
    b: ZirLayout,
    c: ZirLayout,
    tile: TileConfig,
}

struct SwizzleBenchItem {
    symbol: String,
    layout: ZirLayout,
}

struct StrideBenchItem {
    a: DenseMatDesc,
    b: DenseMatDesc,
    c: DenseMatDesc,
    tile: TileConfig,
    inputs: [BufferSpan; 2],
    out: BufferSpan,
}

fn build_tiled_items(n: usize) -> Vec<TiledBenchItem> {
    let mut items = Vec::with_capacity(n);
    for i in 0..n {
        let m = 16 + (i % 7) * 4;
        let k = 16 + ((i * 3) % 5) * 4;
        let p = 16 + ((i * 5) % 6) * 4;
        let a = ZirLayout::row_major(
            &[LayoutDim::from_usize(m), LayoutDim::from_usize(k)],
            &[None, None],
        );
        let b = ZirLayout::row_major(
            &[LayoutDim::from_usize(k), LayoutDim::from_usize(p)],
            &[None, None],
        );
        let c = ZirLayout::row_major(
            &[LayoutDim::from_usize(m), LayoutDim::from_usize(p)],
            &[None, None],
        );
        if let (Ok(a), Ok(b), Ok(c)) = (a, b, c) {
            items.push(TiledBenchItem {
                symbol: format!("tiled_{i}"),
                a,
                b,
                c,
                tile: TileConfig {
                    bm: 8,
                    bn: 8,
                    bk: 8,
                },
            });
        }
    }
    items
}

fn build_swizzle_items(n: usize) -> Vec<SwizzleBenchItem> {
    let mut items = Vec::with_capacity(n);
    let specs = [
        SwizzleSpec::new(2, 0, 2, 6),
        SwizzleSpec::new(3, 0, 3, 6),
        SwizzleSpec::new(2, 1, 2, 6),
    ];
    for i in 0..n {
        if let (Ok(base), Ok(sp)) = (
            ZirLayout::row_major(
                &[LayoutDim::from_usize(8), LayoutDim::from_usize(8)],
                &[None, None],
            ),
            &specs[i % specs.len()],
        ) && let Ok(sw) = LayoutSwizzle::from_spec(*sp)
        {
            items.push(SwizzleBenchItem {
                symbol: format!("sw_{i}"),
                layout: base.with_swizzle(sw),
            });
        }
    }
    items
}

fn build_stride_items(n: usize) -> Vec<StrideBenchItem> {
    let mut items = Vec::with_capacity(n);
    for i in 0..n {
        let m = 8 + (i % 16);
        let k = 8 + ((i * 3) % 16);
        let p = 8 + ((i * 5) % 16);
        let a = DenseMatDesc::row_major(m, k, ScalarElemType::F64);
        let b = DenseMatDesc::col_major(k, p, ScalarElemType::F64);
        let c = DenseMatDesc::strided(m, p, (p + 2) as isize, 1, ScalarElemType::F64);
        let a_bytes = m * k * 8;
        let b_bytes = k * p * 8;
        let c_bytes = m * (p + 2) * 8;
        let base = 0x10_0000usize + (i % 64) * 4096;
        items.push(StrideBenchItem {
            a,
            b,
            c,
            tile: TileConfig {
                bm: 4,
                bn: 4,
                bk: 4,
            },
            inputs: [
                BufferSpan::new(base, a_bytes),
                BufferSpan::new(base + a_bytes + 64, b_bytes),
            ],
            out: BufferSpan::new(base + a_bytes + b_bytes + 128, c_bytes),
        });
    }
    items
}

struct DotBenchCtx {
    rt: RtContext,
    wa: Option<OwnedWord>,
    wb: Option<OwnedWord>,
    base_live: u64,
}

impl Drop for DotBenchCtx {
    fn drop(&mut self) {
        if let Some(w) = self.wa.take() {
            let _ = self.rt.heap.release(w);
        }
        if let Some(w) = self.wb.take() {
            let _ = self.rt.heap.release(w);
        }
    }
}

fn build_dot_bench_ctx(n: usize) -> RefCell<DotBenchCtx> {
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let ea: Vec<OwnedWord> = (0..n)
        .map(|i| OwnedWord::f64((i % 13) as f64 * 0.25))
        .collect();
    let eb: Vec<OwnedWord> = (0..n)
        .map(|i| OwnedWord::f64((i % 7) as f64 * 0.5))
        .collect();
    let ra: Vec<&OwnedWord> = ea.iter().collect();
    let rb: Vec<&OwnedWord> = eb.iter().collect();
    let wa = rt.heap.alloc_pvec_owned(&ra).ok();
    let wb = rt.heap.alloc_pvec_owned(&rb).ok();
    for w in ea.into_iter().chain(eb) {
        let _ = rt.heap.release(w);
    }
    let base_live = rt.heap.live_objects();
    RefCell::new(DotBenchCtx {
        rt,
        wa,
        wb,
        base_live,
    })
}

#[test]
fn r6_linalg_lower_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. `O(N)` tiled GEMM layout certification + Cranelift CLIF SSA lowering (64 -> 512, MustAllocate).
    let rep_tiled = check_scaling_allocating(
        "r6_linalg_lower_ir_tiling_64_to_512",
        64,
        5,
        build_tiled_items,
        |items| {
            let mut results = Vec::with_capacity(items.len());
            for it in items {
                if let Ok(plan) = plan_tiled_matmul(
                    it.symbol.as_str(),
                    &it.a,
                    &it.b,
                    &it.c,
                    ScalarElemType::F64,
                    it.tile,
                    SwizzleAddrMode::LinearStrideStep,
                ) && let Ok(clif) = dump_linalg_kernel_clif(&plan)
                {
                    results.push((plan, clif));
                }
            }
            assert_eq!(results.len(), items.len());
            black_box(results)
        },
    )?;
    log_report(&rep_tiled);
    assert_linear_alloc(&rep_tiled);

    // 2. `O(N)` GF(2) XOR swizzle certification + ExactAffineXor SSA lowering (64 -> 512, MustAllocate).
    let rep_sw = check_scaling_allocating(
        "r6_linalg_lower_swizzle_cert_64_to_512",
        64,
        5,
        build_swizzle_items,
        |items| {
            let mut results = Vec::with_capacity(items.len());
            for it in items {
                if let Ok(plan) = plan_swizzle_addr_eval(
                    it.symbol.as_str(),
                    &it.layout,
                    SwizzleAddrMode::ExactAffineXor,
                ) && let Ok(clif) = dump_linalg_kernel_clif(&plan)
                {
                    results.push((plan, clif));
                }
            }
            assert_eq!(results.len(), items.len());
            black_box(results)
        },
    )?;
    log_report(&rep_sw);
    assert_linear_alloc(&rep_sw);

    // 3. `O(N)` strictly zero-allocation descriptor + tile + aliasing validator (1,024 -> 8,192, ExpectZero).
    let rep_zero = check_scaling(
        "r6_linalg_lower_tile_stride_zero_alloc_1024_to_8192",
        1_024,
        7,
        build_stride_items,
        |items| {
            let mut ok_count = 0usize;
            for it in items {
                if check_tile_and_stride_zero_alloc(&it.a, &it.b, &it.c, it.tile, true).is_ok()
                    && check_non_aliasing_output(&it.inputs, it.out).is_ok()
                {
                    ok_count += 1;
                }
            }
            assert_eq!(ok_count, items.len());
            black_box(ok_count)
        },
    )?;
    log_report(&rep_zero);
    assert!(rep_zero.work_ratio <= PREFERRED_RATIO);
    assert!(
        rep_zero
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(rep_zero.assert_bytes(BytesExpectation::ExpectZero).is_ok());

    // 4. Negative controls: quadratic work must trigger `WorkLimitExceeded`,
    //    and allocating inside `ExpectZero` must trigger `UnexpectedAllocation`.
    let neg_quad = check_scaling(
        "r6_linalg_lower_neg_quadratic_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) & 15);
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
        "r6_linalg_lower_neg_alloc_control",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v)
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating negative control must fail ExpectZero"
    );
    Ok(())
}

#[test]
fn r6_linalg_wired_dot_pmu_scaling_1024_to_8192() -> TestRes {
    // `O(N)` wired real-`.zed` `dot` compiled through `compile_source` + native Cranelift linalg
    // kernel (`linalg_kernels_lowered >= 1`), measured on pre-built vectors (`1,024 -> 8,192`).
    let dot_src = "run_dot(a: [f64], b: [f64]) -> f64 | #dimensionMismatch = dot(a, b);\n";
    let dot_unit = compile_source("scale_dot.zed", dot_src, CompileConfig::default())?;
    assert!(!dot_unit.has_errors());
    let res = dot_unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: dot_unit.atoms,
        },
    )?;
    assert!(jit.opt_stats().linalg_kernels_lowered >= 1);
    let dot_sym = dot_unit.interner.get("run_dot").ok_or("missing run_dot")?;
    let rep_wired = check_scaling(
        "r6_linalg_wired_dot_jit_1024_to_8192",
        1_024,
        7,
        build_dot_bench_ctx,
        |cell| {
            let mut guard = cell.borrow_mut();
            let st = &mut *guard;
            let (Some(wa), Some(wb)) = (st.wa.as_ref(), st.wb.as_ref()) else {
                return black_box(0u64);
            };
            let args = [wa, wb];
            let Ok(out) = jit.call_by_name_owned(dot_sym, &mut st.rt, &args) else {
                return black_box(0u64);
            };
            let bits = out
                .as_ref(&st.rt.heap)
                .ok()
                .and_then(|w| w.as_f64())
                .map_or(0u64, f64::to_bits);
            assert_ne!(bits, 0u64, "wired dot must return non-zero f64");
            let _ = st.rt.heap.release(out);
            assert_eq!(st.rt.heap.live_objects(), st.base_live);
            black_box(bits)
        },
    )?;
    log_report(&rep_wired);
    assert_linear_alloc(&rep_wired);
    Ok(())
}
