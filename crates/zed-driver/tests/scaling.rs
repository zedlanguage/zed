//! End-to-end 1x-vs-8x scaling suite (`R1-09` `scale-suite`) using
//! `zed-benchkit` (`<= 9.0x` preferred target in BOTH `RetiredInstructions`
//! and `CountingAllocator` heap bytes):
//! 1. Full end-to-end compile pipeline (`compile_source` + `JitModule::compile`)
//! 2. Full end-to-end AOT DWARF5 object emission (`compile_source` + `emit_aot_object`)
//! 3. Zero-duplication interleaved Check <-> PE check-count scaling (`max_check_executions <= 1`)
//! 4. Native JIT runtime execution scaling
//! 5. Multi-error diagnostic collection & rendering scaling

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, OptLevel, compile_source, emit_aot_object,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn gen_interleaved_program(n: usize) -> String {
    let mut s = String::with_capacity(n * 110);
    s.push_str("step(v: int) -> int = v + 1;\n");
    for i in 0..n {
        let _ = writeln!(s, "c{i} = step({i});");
        let _ = writeln!(
            s,
            "f{i}(x: int) -> int = if c{i} < 0 {{ x / 0 }} else {{ x + c{i} }};"
        );
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(s, "main() -> int = f{last}(1);");
    s
}

fn gen_multi_error_program(n: usize) -> String {
    let mut s = String::with_capacity(n * 80);
    for i in 0..n {
        let _ = writeln!(s, "bad_{i}(x: int) -> bool = x + {i};");
        let _ = writeln!(s, "ok_{i}(x: int) -> int = x + {i};");
    }
    s
}

fn assert_scaling(rep: &ScalingReport, expected_bytes: BytesExpectation) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(expected_bytes).is_ok(),
        "{} failed bytes expectation {:?}: {rep:?}",
        rep.name,
        expected_bytes
    );
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO,
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

#[test]
fn zed_driver_end_to_end_scaling_suite() -> Result<(), Box<dyn Error>> {
    // 1. Full compile pipeline: SourceMap -> parse -> resolve -> Check<->PE -> ResidualZir -> JIT
    let jit_compile_rep = check_scaling_allocating(
        "driver_full_compile_jit",
        48,
        3,
        |n| (n, gen_interleaved_program(n)),
        |(n, src)| {
            let u = compile_source("scale_jit.zed", src, CompileConfig::default())
                .expect("compile_source must succeed");
            assert!(!u.has_errors());
            assert_eq!(u.metrics().max_check_executions, 1);
            assert_eq!(u.metrics().pruned_nodes, *n);
            let res = u.residual().expect("residual ZIR must be present");
            let m = JitModule::compile(
                &res.residual_module,
                &res.residual_rc_plan,
                JitConfig {
                    opt_level: OptLevel::Fast,
                    enable_proof_opts: true,
                    atoms: u.atoms,
                },
            )
            .expect("JIT compile must succeed");
            m.opt_stats().unboxed_scalars
        },
    )?;
    assert_scaling(&jit_compile_rep, BytesExpectation::MustAllocate);

    // 2. Full compile pipeline -> AOT DWARF5 ELF object emission
    let aot_compile_rep = check_scaling_allocating(
        "driver_full_compile_aot_object",
        48,
        3,
        |n| (n, gen_interleaved_program(n)),
        |(n, src)| {
            let u = compile_source("scale_aot.zed", src, CompileConfig::default())
                .expect("compile_source must succeed");
            assert!(!u.has_errors());
            assert_eq!(u.metrics().max_check_executions, 1);
            assert_eq!(u.metrics().pruned_nodes, *n);
            let mut bcfg = BuildConfig::new("/tmp/unused_scale_aot");
            bcfg.opt_level = OptLevel::Fast;
            bcfg.emit_dwarf = true;
            let emitted = emit_aot_object(&u, &bcfg).expect("emit_aot_object must succeed");
            (emitted.bytes.len(), emitted.debug_summary.line_rows)
        },
    )?;
    assert_scaling(&aot_compile_rep, BytesExpectation::MustAllocate);

    // 3. Explicit zero-duplication check-count scaling (`max_check_executions <= 1`)
    let zero_dup_rep = check_scaling_allocating(
        "driver_zero_dup_check_count",
        48,
        3,
        |n| (n, gen_interleaved_program(n)),
        |(n, src)| {
            let u = compile_source("scale_dup.zed", src, CompileConfig::default())
                .expect("compile_source must succeed");
            assert!(!u.has_errors());
            let m = u.metrics();
            assert_eq!(m.max_check_executions, 1);
            let total_checks: u64 = m.check_executions.iter().map(|&c| u64::from(c)).sum();
            assert!(total_checks >= *n as u64);
            (total_checks, m.pruned_nodes)
        },
    )?;
    assert_scaling(&zero_dup_rep, BytesExpectation::MustAllocate);

    // 4. Native JIT runtime execution scaling (tail-call lowered O(n) accumulator,
    //    10_000 -> 80_000 steps under stack_limit = 64, RtContext built outside timing).
    let rt_src = "sum_down(n: int, acc: int) -> int = if n <= 0 { acc } else { sum_down(n - 1, acc + n) };\n";
    let rt_unit = compile_source("scale_rt.zed", rt_src, CompileConfig::default())?;
    assert!(!rt_unit.has_errors());
    let rt_res = rt_unit.residual().ok_or("missing residual")?;
    let rt_jit = JitModule::compile(
        &rt_res.residual_module,
        &rt_res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: rt_unit.atoms,
        },
    )?;
    let sum_sym = rt_unit.interner.get("sum_down").ok_or("missing sum_down")?;
    let exec_rep = check_scaling_fresh(
        "driver_jit_runtime_exec",
        10_000,
        5,
        |n| (n as i64, RtContext::new(64)),
        |(n, mut rt)| {
            let wn = OwnedWord::int(n);
            let w0 = OwnedWord::int(0);
            let res = rt_jit
                .call_by_name_owned(sum_sym, &mut rt, &[&wn, &w0])
                .expect("sum_down JIT call must succeed");
            let expected = n * (n + 1) / 2;
            assert_eq!(res.as_int(), Some(expected));
            assert_eq!(rt.heap.live_objects(), 0);
            res
        },
    )?;
    assert_scaling(&exec_rep, BytesExpectation::ExpectZero);

    // 5. Multi-error diagnostic pipeline & rendering scaling
    let diag_rep = check_scaling_allocating(
        "driver_diag_render_pipeline",
        48,
        3,
        gen_multi_error_program,
        |src| {
            let u = compile_source("scale_err.zed", src, CompileConfig::default())
                .expect("compile_source must return unit with diagnostics");
            assert!(u.has_errors());
            let plain = u.render_diagnostics(DiagFormat::Plain);
            let json = u.render_diagnostics(DiagFormat::Json);
            (plain.len(), json.len())
        },
    )?;
    assert_scaling(&diag_rep, BytesExpectation::MustAllocate);

    Ok(())
}

#[test]
fn zed_driver_scaling_negative_controls() -> Result<(), Box<dyn Error>> {
    let quad = zed_benchkit::check_scaling(
        "zed_driver_neg_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            std::hint::black_box(acc)
        },
    );
    assert!(matches!(
        quad,
        Err(zed_benchkit::BenchError::WorkLimitExceeded { .. })
    ));
    let alloc = zed_benchkit::check_scaling(
        "zed_driver_neg_unexpected_alloc",
        64,
        2,
        |n| n,
        |&n| std::hint::black_box(vec![1u8; n * 32].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(zed_benchkit::BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
