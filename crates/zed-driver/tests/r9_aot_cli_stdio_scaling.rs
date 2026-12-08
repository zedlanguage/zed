//! Pinned hardware-PMU `1x -> 8x` scaling verification suite and negative
//! controls for `R9-05/aot-cli-stdio` (`design/03-06 §6.4`):
//!
//! 1. `O(N)` `alloc_jit_main_args` marshaling of `N = 256 -> 2048` UTF-8 CLI args (`MustAllocate`).
//! 2. `O(N)` `build_kernel_main_args` construction of `N = 256 -> 2048` args (`MustAllocate`).
//! 3. `O(N)` ZIR + `zed-kernel` elaboration of `N = 32 -> 256` sequential `m.stdout <-` / `m.stderr <-` pushes (`MustAllocate`).
//! 4. `O(1)` `stdio_push_port_sym` target classification (`N = 64 -> 512`, `ExpectZero`, `<= 1.5x`).
//! 5. Three negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::elab::stdio_push_port_sym;
use zed_driver::{
    CompileConfig, SyntaxMode, alloc_jit_main_args, build_kernel_main_args,
    compile_source_with_mode,
};
use zed_intern::Interner;
use zed_rt::RtContext;
use zed_syntax::ast::PushTarget;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r9_aot_cli_stdio_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport, min_work: f64, max_work: f64, max_bytes: f64) -> TestRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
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

fn make_arg_strings(n: usize) -> Vec<String> {
    (0..n).map(|i| format!("arg_{i:06}_payload")).collect()
}

fn make_stdio_interner() -> Interner {
    let mut interner = Interner::new();
    for name in ["args", "env", "stderr", "stdin", "stdout", "m"] {
        let _ = interner.intern(name);
    }
    interner
}

fn gen_seq_stdio_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 32 + 96);
    let _ = writeln!(src, "main(m: MainArgs) {{");
    for i in 0..n {
        if i % 2 == 0 {
            let _ = writeln!(src, "    m.stdout <- \"o{i}\";");
        } else {
            let _ = writeln!(src, "    m.stderr <- \"e{i}\";");
        }
    }
    let _ = writeln!(src, "}}");
    src
}

#[test]
fn cli_stdio_workloads_scale_linearly_and_o1_1x_to_8x() -> TestRes {
    // 1. O(1) zero-allocation `stdio_push_port_sym` classification (independent of interner size N).
    let rep_o1 = check_scaling(
        "r9_stdio_push_port_sym_o1_64_to_512",
        64,
        5,
        |n| {
            let mut interner = make_stdio_interner();
            for i in 0..n {
                let _ = interner.intern(&format!("noise_sym_{i}"));
            }
            let m_sym = interner.intern("m");
            let out_sym = interner.intern("stdout");
            let err_sym = interner.intern("stderr");
            let t_out = PushTarget {
                path: vec![m_sym, out_sym],
                port: None,
                keys: Vec::new(),
            };
            let t_err = PushTarget {
                path: vec![m_sym, err_sym],
                port: None,
                keys: Vec::new(),
            };
            (interner, t_out, t_err)
        },
        |(interner, t_out, t_err)| {
            let mut acc = 0usize;
            for _ in 0..256 {
                if let Some(s) = stdio_push_port_sym(black_box(interner), black_box(t_out)) {
                    acc = acc.wrapping_add(s.0 as usize);
                }
                if let Some(s) = stdio_push_port_sym(black_box(interner), black_box(t_err)) {
                    acc = acc.wrapping_add(s.0 as usize);
                }
            }
            black_box(acc);
        },
    )?;
    log_report(&rep_o1);
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 2. O(N) JIT `MainArgs` record marshaling (`N = 256 -> 2048` UTF-8 argv strings).
    let rep_jit_argv = check_scaling(
        "r9_alloc_jit_main_args_256_to_2048",
        256,
        5,
        |n| (make_stdio_interner(), make_arg_strings(n)),
        |(interner, strings)| {
            let refs: Vec<&str> = strings.iter().map(String::as_str).collect();
            let mut rt = RtContext::new(64);
            let rec = alloc_jit_main_args(&mut rt, black_box(interner), black_box(&refs))
                .expect("alloc_jit_main_args must succeed");
            black_box(rt.heap.live_objects());
            rt.heap.release(rec).expect("release must succeed");
            assert_eq!(rt.heap.live_objects(), 0);
        },
    )?;
    assert_linear(&rep_jit_argv, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;

    // 3. O(N) `zed-kernel` `MainArgs` record construction (`N = 256 -> 2048` UTF-8 args).
    let rep_k_argv = check_scaling(
        "r9_build_kernel_main_args_256_to_2048",
        256,
        5,
        make_arg_strings,
        |strings| {
            let refs: Vec<&str> = strings.iter().map(String::as_str).collect();
            let mut interner = make_stdio_interner();
            let val = build_kernel_main_args(&mut interner, black_box(&refs));
            black_box(val);
        },
    )?;
    assert_linear(&rep_k_argv, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;

    // 4. O(N) ZIR + kernel elaboration of `N = 32 -> 256` sequential `m.stdout <-` / `m.stderr <-` pushes.
    let rep_push = check_scaling(
        "r9_seq_stdio_portcall_elab_32_to_256",
        32,
        5,
        gen_seq_stdio_src,
        |src| {
            let unit = compile_source_with_mode(
                "scale_stdio.zed",
                black_box(src),
                CompileConfig::default(),
                SyntaxMode::DotAssign,
            )
            .expect("compile_source_with_mode must succeed");
            assert!(!unit.has_errors());
            black_box(unit.staged.metrics.max_check_executions);
        },
    )?;
    assert_linear(&rep_push, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;
    Ok(())
}

#[test]
fn cli_stdio_scaling_negative_controls_detect_regressions() -> TestRes {
    // Control 1: Quadratic `O(N^2)` loop MUST fail linear work bound.
    let quad = check_scaling(
        "r9_stdio_neg_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // Control 2: Hidden allocation inside `ExpectZero` probe MUST fail `UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "r9_stdio_neg_unexpected_alloc",
        32,
        5,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![7u8; n];
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // Control 3: Linear `O(N)` work MUST fail `Sublinear { max_ratio: 1.5 }`.
    let lin_rep = check_scaling(
        "r9_stdio_neg_sublinear",
        2048,
        5,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64));
            }
            black_box(acc);
        },
    )?;
    assert!(
        matches!(
            lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded"
    );
    Ok(())
}
