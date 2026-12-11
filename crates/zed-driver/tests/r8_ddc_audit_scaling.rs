//! Pinned hardware-PMU `1x -> 8x` scaling verification for the Diverse Double-Compiling
//! (DDC), post-link native ELF64 / x86-64 machine-code audit, and TCB verifier pipeline.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_ddc_audit_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn compile_zed_jit_named(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let mut unit =
        compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "bench compile error for {tag}:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let mut fids = Vec::with_capacity(names.len());
    for &nm in names {
        let sym = unit
            .interner
            .get(nm)
            .ok_or_else(|| format!("missing symbol `{nm}`"))?;
        let fid = residual_mod
            .funcs
            .iter_enumerated()
            .find_map(|(id, f)| (f.name == sym).then_some(id))
            .ok_or_else(|| format!("missing residual func `{nm}`"))?;
        fids.push(fid);
    }
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok((jit, fids))
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    eprintln!(
        "[r8_ddc_audit_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
    rep.assert_work(work_exp)?;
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

struct PreparedHeapWord {
    ctx: RtContext,
    word: OwnedWord,
    target_val: i64,
}

impl Drop for PreparedHeapWord {
    fn drop(&mut self) {
        let owned = std::mem::replace(&mut self.word, OwnedWord::int(0));
        let _ = self.ctx.heap.release(owned);
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

const LINEAR_BENCH_BODY: &str = r#"
struct DdcLinearInput {
    n: int,
    code_bytes: Bytes,
    metrics: [int],
}

setup_ddc_linear(n: int) -> DdcLinearInput = {
    code_sim = loop k {
        while k < n;
        initial .b = Bytes(243, 15, 30, 250, 85, 72, 137, 229);
        b' = b ++ Bytes(72, 131, 192, 1, 72, 133, 192, 116, 2, 49, 192);
    };
    fin_code = code_sim.b ++ Bytes(93, 195);
    met_sim = loop i {
        while i < n;
        initial .m: [int] = [];
        m' = m.push(1000 + i * 17);
    };
    DdcLinearInput(n:, code_bytes: fin_code, metrics: met_sim.m)
};

run_ddc_linear(inp: DdcLinearInput) -> int = {
    ca = ddc_audit_x86_64_routine(inp.code_bytes, 0, inp.code_bytes.len);
    cb = ddc_audit_x86_64_routine(inp.code_bytes, 0, inp.code_bytes.len);
    framed = ddc_frame_tcb_bundle(
        ca.ok && cb.ok && ca.insn_count == cb.insn_count,
        936000,
        ca.insn_count,
        31,
        inp.metrics,
    );
    if ca.ok && cb.ok && ca.insn_count == cb.insn_count { framed.len } else { -1 }
};

main() -> int = 0;
"#;

const O1_BENCH_BODY: &str = r#"
struct DdcO1Pack {
    pa: DdcDigestIndex,
    pb: DdcDigestIndex,
    env: DdcHermeticEnv,
}

setup_ddc_o1(n: int) -> DdcO1Pack = DdcO1Pack(
    pa: ddc_build_digest_index(n),
    pb: ddc_build_digest_index(n),
    env: DdcHermeticEnv(
        path_is_nonexistent: true,
        env_cleared: true,
        source_date_epoch: 0,
        elf_bytes: 936000,
        compiler_sym_leaks: 0,
        host_rpath_count: 0,
        debug_bytes: 0,
        unexpected_dt_needed: 0,
    ),
);

run_ddc_o1(p: DdcO1Pack, idx: int) -> int = {
    cmp = ddc_o1_compare_stage2_digests(p.pa, p.pb, idx);
    hc = ddc_verify_hermetic_env(p.env);
    if cmp == 0 && hc == 0 { 0 } else { 1 }
};

main() -> int = 0;
"#;

fn bench_linear_postlink_and_bundle(elf_src: &str, ddc_src: &str) -> BenchRes {
    let src = format!("{elf_src}\n{ddc_src}\n{LINEAR_BENCH_BODY}");
    let (jit, fids) = compile_zed_jit_named(
        "ddc_linear_bench",
        &src,
        &["setup_ddc_linear", "run_ddc_linear"],
    )?;
    let (f_setup, f_run) = (fids[0], fids[1]);
    let make_input = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let nw = OwnedWord::int(n as i64);
        let word = jit.call_func_owned(f_setup, &mut ctx, &[&nw])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            target_val: 21 + (n as i64) * 4,
        })
    };
    let mut small = make_input(256)?;
    let mut large = make_input(2048)?;
    let rep = check_scaling(
        "r8_ddc_postlink_x86_and_bundle_linear",
        256,
        3,
        |n| n == 2048,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let val = match jit.call_func_owned(f_run, &mut st.ctx, &[&st.word]) {
                Ok(out) => {
                    let v = out.as_int().unwrap_or(-1);
                    let _ = st.ctx.heap.release(out);
                    v
                }
                Err(_) => -1,
            };
            assert_eq!(val, st.target_val);
            val
        },
    )?;
    drop(small);
    drop(large);
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

fn bench_o1_digest_and_env(ddc_src: &str) -> BenchRes {
    let src = format!("{ddc_src}\n{O1_BENCH_BODY}");
    let (jit, fids) = compile_zed_jit_named("ddc_o1_bench", &src, &["setup_ddc_o1", "run_ddc_o1"])?;
    let (f_setup, f_run) = (fids[0], fids[1]);
    let make_o1 = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let nw = OwnedWord::int(n as i64);
        let word = jit.call_func_owned(f_setup, &mut ctx, &[&nw])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            target_val: (n as i64) - 1,
        })
    };
    let mut small = make_o1(256)?;
    let mut large = make_o1(2048)?;
    let rep = check_scaling(
        "r8_ddc_stage2_digest_and_env_o1_zero_alloc",
        256,
        3,
        |n| n == 2048,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let idx = OwnedWord::int(st.target_val);
            let val = match jit.call_func_owned(f_run, &mut st.ctx, &[&st.word, &idx]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, 0);
            val
        },
    )?;
    drop(small);
    drop(large);
    assert_report(
        &rep,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    )
}

fn run_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_ddc_neg_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add((x ^ y).wrapping_mul(5));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[r8_ddc_audit_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    let alloc_rep = check_scaling(
        "r8_ddc_neg_alloc_zero",
        32,
        2,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            v.iter().sum::<u64>()
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[r8_ddc_audit_scaling] ExpectZero negative control rejected cleanly");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    let lin_rep = check_scaling(
        "r8_ddc_neg_sublinear",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            xs.iter()
                .fold(0u64, |a, &x| a.wrapping_add(x.wrapping_mul(3)))
        },
    )?;
    match lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }) {
        Err(BenchError::SublinearLimitExceeded { work_ratio, .. }) => {
            eprintln!(
                "[r8_ddc_audit_scaling] Sublinear negative control rejected at {work_ratio:.2}x"
            );
        }
        other => return Err(format!("expected SublinearLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn r8_ddc_hardware_pmu_scaling_and_negative_controls() -> BenchRes {
    let elf_src = read_rel("zed/bootstrap/ddc/elf_audit.zed")?;
    let ddc_src = read_rel("zed/bootstrap/ddc.zed")?;
    bench_linear_postlink_and_bundle(&elf_src, &ddc_src)?;
    bench_o1_digest_and_env(&ddc_src)?;
    run_negative_controls()
}
