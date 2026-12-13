//! Hardware-PMU `1x -> 8x` scaling suite for Offline Z3 Superoptimization Pass 2
//! (`DomainSummary`-guided `abs`, bounded `shl`/`shr`, and non-negative `div`/`mod`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn benchkit_1x_to_8x_linear_scaling_zero_alloc_and_negative_control() -> TestRes {
    let src = r#"
domain_kernel(i: int[0..=200000], n: int[0..=200000], acc: int[-1000000000..=1000000000]) -> int =
    if i >= n { acc } else {
        ni = if i < 200000 then i + 1 else 200000;
        a = abs(i);
        q = a div 7;
        r = a mod 7;
        s = shl(r, 2) + shr(q, 1);
        next_acc = if acc < 900000000 && acc > -900000000 then acc + s else s;
        domain_kernel(ni, n, next_acc)
    };
main() -> int = domain_kernel(0, 100, 0);
"#;
    let unit = compile_source_with_mode(
        "pass2_scaling.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let sym_k = unit
        .interner
        .get("domain_kernel")
        .ok_or("missing domain_kernel")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let zero_arg = OwnedWord::int(0);
    let small: usize = 4_096;
    let n_s = OwnedWord::int(small as i64);
    let n_l = OwnedWord::int((small * 8) as i64);

    // Warm up outside the measured closure.
    let _ = jit.call_by_name_owned(sym_k, &mut ctx, &[&zero_arg, &n_s, &zero_arg])?;

    let report = check_scaling(
        "z3_pass2_domain_kernel_1x_8x",
        small,
        5,
        |n| n,
        |&n| {
            let n_arg = if n == small { &n_s } else { &n_l };
            let v = jit
                .call_by_name_owned(sym_k, &mut ctx, &[&zero_arg, n_arg, &zero_arg])
                .expect("domain_kernel");
            black_box(v.as_int().expect("int"))
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(report.work_ratio <= PREFERRED_RATIO, "{report:?}");
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Negative control: quadratic 1x -> 8x workload MUST fail Linear scaling check.
    let neg_res = check_scaling(
        "z3_pass2_negative_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(neg_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_res:?}"
    );
    Ok(())
}
