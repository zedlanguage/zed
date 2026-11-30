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
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_codegen::{JitConfig, JitModule};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, OptLevel, compile_source, emit_aot_object,
};
use zed_rt::{RtContext, Word};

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

fn assert_scaling(rep: &ScalingReport) {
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
    let jit_compile_rep = check_scaling(
        "driver_full_compile_jit",
        16,
        3,
        |n| (n, gen_interleaved_program(n)),
        |(n, src)| {
            let unit = compile_source("scale_jit.zed", src, CompileConfig::default());
            assert!(unit.is_ok());
            if let Ok(u) = unit {
                assert!(!u.has_errors());
                assert_eq!(u.metrics().max_check_executions, 1);
                assert_eq!(u.metrics().pruned_nodes, *n);
                if let Some(res) = u.residual() {
                    let jit = JitModule::compile(
                        &res.residual_module,
                        &res.residual_rc_plan,
                        JitConfig {
                            opt_level: OptLevel::Fast,
                            enable_proof_opts: true,
                            atoms: u.atoms,
                        },
                    );
                    assert!(jit.is_ok());
                    if let Ok(m) = jit {
                        black_box(m.opt_stats().unboxed_scalars);
                    }
                }
            }
        },
    )?;
    assert_scaling(&jit_compile_rep);

    // 2. Full compile pipeline -> AOT DWARF5 ELF object emission
    let aot_compile_rep = check_scaling(
        "driver_full_compile_aot_object",
        16,
        3,
        |n| (n, gen_interleaved_program(n)),
        |(n, src)| {
            let unit = compile_source("scale_aot.zed", src, CompileConfig::default());
            assert!(unit.is_ok());
            if let Ok(u) = unit {
                assert!(!u.has_errors());
                assert_eq!(u.metrics().max_check_executions, 1);
                assert_eq!(u.metrics().pruned_nodes, *n);
                let mut bcfg = BuildConfig::new("/tmp/unused_scale_aot");
                bcfg.opt_level = OptLevel::Fast;
                bcfg.emit_dwarf = true;
                let obj = emit_aot_object(&u, &bcfg);
                assert!(obj.is_ok());
                if let Ok(emitted) = obj {
                    black_box((emitted.bytes.len(), emitted.debug_summary.line_rows));
                }
            }
        },
    )?;
    assert_scaling(&aot_compile_rep);

    // 3. Explicit zero-duplication check-count scaling (`max_check_executions <= 1`)
    let zero_dup_rep = check_scaling(
        "driver_zero_dup_check_count",
        24,
        3,
        |n| (n, gen_interleaved_program(n)),
        |(n, src)| {
            let unit = compile_source("scale_dup.zed", src, CompileConfig::default());
            assert!(unit.is_ok());
            if let Ok(u) = unit {
                assert!(!u.has_errors());
                let m = u.metrics();
                assert_eq!(m.max_check_executions, 1);
                let total_checks: u64 = m.check_executions.iter().map(|&c| u64::from(c)).sum();
                assert!(total_checks >= *n as u64);
                black_box((total_checks, m.pruned_nodes));
            }
        },
    )?;
    assert_scaling(&zero_dup_rep);

    // 4. Native JIT runtime execution scaling (recursive O(n) accumulator with bounded depth)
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
    let exec_rep = check_scaling(
        "driver_jit_runtime_exec",
        200,
        5,
        |n| n as i64,
        |&n| {
            let mut rt = RtContext::new(4_096);
            let res = rt_jit.call_by_name(sum_sym, &mut rt, &[Word::int(n), Word::int(0)]);
            let expected = n * (n + 1) / 2;
            assert_eq!(res, Ok(Word::int(expected)));
            assert_eq!(rt.heap.live_objects(), 0);
            black_box(res.ok());
        },
    )?;
    assert_scaling(&exec_rep);

    // 5. Multi-error diagnostic pipeline & rendering scaling
    let diag_rep = check_scaling(
        "driver_diag_render_pipeline",
        24,
        3,
        gen_multi_error_program,
        |src| {
            let unit = compile_source("scale_err.zed", src, CompileConfig::default());
            assert!(unit.is_ok());
            if let Ok(u) = unit {
                assert!(u.has_errors());
                let plain = u.render_diagnostics(DiagFormat::Plain);
                let json = u.render_diagnostics(DiagFormat::Json);
                black_box((plain.len(), json.len()));
            }
        },
    )?;
    assert_scaling(&diag_rep);

    Ok(())
}
