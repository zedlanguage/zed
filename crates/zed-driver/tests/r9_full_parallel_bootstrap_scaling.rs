//! Pinned hardware-PMU `1x -> 8x` scaling verification for the full parallel
//! Rust-vs-Zed parity verifier, RFC-8259 JSON renderer, and `O(1)` 256-bit slot lookup.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features -p zed-driver --test r9_full_parallel_bootstrap_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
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
    let mut unit = compile_source(tag, src, CompileConfig::default())?;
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
        "[r9_full_parallel_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
struct FpfLinearInput {
    anchor: FpfDigest256,
    recs: [FpfParityRecord],
}

setup_fpf_linear(n: int) -> FpfLinearInput = {
    local anc = FpfDigest256(d0: 101, d1: 202, d2: 303, d3: 404);
    local lp = loop i {
        while i < n;
        initial acc: [FpfParityRecord] = [];
        local dr = FpfDigest256(d0: i + 11, d1: i + 23, d2: i + 37, d3: i + 53);
        local dz = FpfDigest256(d0: i + 71, d1: i + 89, d2: i + 97, d3: i + 109);
        acc' = acc.push(FpfParityRecord(crate_id: i mod 22, rust_digest: dr, zed_digest: dz, ported_ok: true, gap_count: 0));
    };
    FpfLinearInput(anchor: anc, recs: lp.acc)
};

run_fpf_linear(inp: FpfLinearInput) -> int = {
    local res = fpf_verify_parity_batch(inp.recs, inp.anchor);
    local dflt = FpfParityRecord(crate_id: 0, rust_digest: inp.anchor, zed_digest: inp.anchor, ported_ok: true, gap_count: 0);
    local lp = loop i {
        while i < inp.recs.len;
        initial bytes_tot = 0;
        local r = inp.recs[i] else #outOfBounds -> dflt;
        local js = fp_render_full_fixpoint_json(FpfFullVerdict(
            ok: res[0], error_code: res[1], all_22_crates_accounted: true, zero_unported_gap: true,
            post_r8_01_subsystems_ported: true, chain_linked: true, hygiene_clean: true,
            fixpoint_equal: true, path_invariant: true, corpus_complete: true, scaling_valid: true,
            rust_prod_files: 2295, zed_total_files: 261, libzed_files: 45, stage2_elf_bytes: 612000,
            corpus_passed: 31, scale_1c_us: 100000, scale_16c_us: 25000,
            rust_tree_digest: r.rust_digest, zed_tree_digest: r.zed_digest,
            stage0_digest: inp.anchor, stage1_digest: r.rust_digest, stage2_digest: r.zed_digest,
            stage3_digest: r.zed_digest, seal_digest: res[2],
        ));
        bytes_tot' = bytes_tot + js.len;
    };
    if res[0] && res[1] == 0 { lp.bytes_tot } else { -1 }
};

main() -> int = 0;
"#;

const O1_BENCH_BODY: &str = r#"
struct FpfO1Pack {
    tbl: FpfParityIndex,
    exp: FpfDigest256,
    exp_crate: int,
}

setup_fpf_o1(n: int) -> FpfO1Pack = {
    local t = fpf_build_parity_index(n);
    local idx = n - 1;
    local e = FpfDigest256(
        d0: t.w0[idx] else #outOfBounds -> 0,
        d1: t.w1[idx] else #outOfBounds -> 0,
        d2: t.w2[idx] else #outOfBounds -> 0,
        d3: t.w3[idx] else #outOfBounds -> 0,
    );
    FpfO1Pack(tbl: t, exp: e, exp_crate: t.crate_ids[idx] else #outOfBounds -> 0)
};

run_fpf_o1(p: FpfO1Pack, idx: int) -> int =
    fp_o1_verify_parity_slot(p.tbl, idx, p.exp, p.exp_crate);

main() -> int = 0;
"#;

fn bench_linear_parity_and_json(fpf_src: &str) -> BenchRes {
    let src = format!("{fpf_src}\n{LINEAR_BENCH_BODY}");
    let (jit, fids) = compile_zed_jit_named(
        "fpf_linear_bench",
        &src,
        &["setup_fpf_linear", "run_fpf_linear"],
    )?;
    let (f_setup, f_run) = (fids[0], fids[1]);
    let make_input = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let nw = OwnedWord::int(n as i64);
        let word = jit.call_func_owned(f_setup, &mut ctx, &[&nw])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            target_val: n as i64,
        })
    };
    let mut small = make_input(32)?;
    let mut large = make_input(256)?;
    let rep = check_scaling(
        "r9_full_parallel_parity_and_json_linear",
        32,
        3,
        |n| n == 256,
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
            assert!(val > st.target_val * 500);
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

fn bench_o1_256bit_parity_slot(fpf_src: &str) -> BenchRes {
    let src = format!("{fpf_src}\n{O1_BENCH_BODY}");
    let (jit, fids) = compile_zed_jit_named("fpf_o1_bench", &src, &["setup_fpf_o1", "run_fpf_o1"])?;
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
        "r9_full_parallel_o1_256bit_parity_slot_zero_alloc",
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
        "r9_full_parallel_neg_quadratic",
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
            eprintln!(
                "[r9_full_parallel_scaling] quadratic negative control rejected at {ratio:.2}x"
            );
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    let alloc_rep = check_scaling(
        "r9_full_parallel_neg_alloc_zero",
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
            eprintln!("[r9_full_parallel_scaling] ExpectZero negative control rejected cleanly");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    let lin_rep = check_scaling(
        "r9_full_parallel_neg_sublinear",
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
                "[r9_full_parallel_scaling] Sublinear negative control rejected at {work_ratio:.2}x"
            );
        }
        other => return Err(format!("expected SublinearLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn r9_full_parallel_hardware_pmu_scaling_and_negative_controls() -> BenchRes {
    let fpf_src = read_rel("zed/bootstrap_full/fixpoint_full.zed")?;
    bench_linear_parity_and_json(&fpf_src)?;
    bench_o1_256bit_parity_slot(&fpf_src)?;
    run_negative_controls()
}
