//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification suite for Wave Q2
//! (`design/03-core-calculus-and-semantics/03-collections-and-remapping.md` §3.4.1):
//!
//! 1. `topK(k, by: ...)` steady-state JIT execution (`N = 256 -> 2_048`, fixed `k = 5`),
//!    proving $O(n \log k)$ linear scaling in `n` without full $O(n \log n)$ sort.
//! 2. `find` on a finite `Range` (`N = 1_024 -> 8_192`, `BytesExpectation::MustAllocate`
//!    or `ExpectZero`, linear `RetiredInstructions`, `live_objects() == 0`).
//! 3. `minMax` + `foldr` steady-state JIT execution (`N = 256 -> 2_048`, linear
//!    `RetiredInstructions`, `live_objects() == 0`).
//! 4. Three explicit fail-closed negative controls proving `WorkLimitExceeded`,
//!    `UnexpectedAllocation`, and `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SCALE_SMALL_N: usize = 256;
const RANGE_SMALL_N: usize = 1_024;
const SAMPLES: usize = 5;
const NEG_SAMPLES: usize = 3;
const NEG_SMALL_N: usize = 64;
const FIXED_TOPK: usize = 5;
const MIN_LINEAR_WORK: f64 = 3.0;
const HARD_CAP_RATIO: f64 = 10.5;
const SUBLINEAR_CAP: f64 = 1.5;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r10_wave_q2_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn compile_jit(src: &str) -> Result<JitModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?;
    Ok(jit)
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: MIN_LINEAR_WORK,
    })?;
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

#[test]
fn scale_topk_fixed_k_linear_in_n() -> TestRes {
    let make_src = |n: usize| {
        format!(
            "main() -> int = {{\n\
             xs = (0..<{n}).toArray;\n\
             tk = xs.topK({FIXED_TOPK}, by: x -> (x * 73 + 19) mod 100003);\n\
             tk.fold(0, (acc, v) -> acc + v)\n\
             }};\n"
        )
    };
    let jit_s = compile_jit(&make_src(SCALE_SMALL_N))?;
    let jit_l = compile_jit(&make_src(SCALE_SMALL_N * 8))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "wave_q2_topk_fixed_k_256_to_2048",
        SCALE_SMALL_N,
        SAMPLES,
        |n| if n == SCALE_SMALL_N { &jit_s } else { &jit_l },
        |jit| {
            let out = jit.call_entry(&mut rt);
            assert!(out.is_ok(), "JIT topK failed: {:?}", out.err());
            black_box(out)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "RC leak in topK scaling");
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        HARD_CAP_RATIO,
        HARD_CAP_RATIO,
    )
}

#[test]
fn scale_range_find_linear_in_n() -> TestRes {
    let make_src = |n: usize| {
        let target = n - 1;
        format!("main() -> int = (0..<{n}).find(x -> x == {target}) else #none -> -1;\n")
    };
    let jit_s = compile_jit(&make_src(RANGE_SMALL_N))?;
    let jit_l = compile_jit(&make_src(RANGE_SMALL_N * 8))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "wave_q2_range_find_1024_to_8192",
        RANGE_SMALL_N,
        SAMPLES,
        |n| if n == RANGE_SMALL_N { &jit_s } else { &jit_l },
        |jit| {
            let out = jit.call_entry(&mut rt);
            assert!(out.is_ok(), "JIT range find failed: {:?}", out.err());
            black_box(out)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "RC leak in range find scaling");
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scale_minmax_and_foldr_linear_in_n() -> TestRes {
    let make_src = |n: usize| {
        format!(
            "main() -> int = {{\n\
             xs = (0..<{n}).toArray;\n\
             span = match xs.minMax {{ #empty -> 0, (lo, hi) -> hi - lo }};\n\
             fr = xs.foldr(0, (x, acc) -> acc + (x mod 7));\n\
             span + fr\n\
             }};\n"
        )
    };
    let jit_s = compile_jit(&make_src(SCALE_SMALL_N))?;
    let jit_l = compile_jit(&make_src(SCALE_SMALL_N * 8))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "wave_q2_minmax_foldr_256_to_2048",
        SCALE_SMALL_N,
        SAMPLES,
        |n| if n == SCALE_SMALL_N { &jit_s } else { &jit_l },
        |jit| {
            let out = jit.call_entry(&mut rt);
            assert!(out.is_ok(), "JIT minMax/foldr failed: {:?}", out.err());
            black_box(out)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "RC leak in minMax/foldr scaling");
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        HARD_CAP_RATIO,
        HARD_CAP_RATIO,
    )
}

#[test]
fn negative_controls_prove_benchkit_checks_fail_closed() -> TestRes {
    // 1. Quadratic O(n^2) work must trip WorkLimitExceeded on Linear expectation.
    let quad_res = check_scaling(
        "wave_q2_neg_quadratic_64_to_512",
        NEG_SMALL_N,
        NEG_SAMPLES,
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
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_res:?}"
    );

    // 2. Heap allocation inside ExpectZero and linear work against O(1) Sublinear must both fail.
    let alloc_rep = check_scaling(
        "wave_q2_neg_alloc_64_to_512",
        NEG_SMALL_N,
        NEG_SAMPLES,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    log_report(&alloc_rep);
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        alloc_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: SUBLINEAR_CAP,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
