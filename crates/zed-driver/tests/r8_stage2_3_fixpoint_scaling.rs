//! Pinned hardware-PMU `1x -> 8x` scaling verification for the hermetic
//! `stage1 -> stage2 -> stage3` self-hosting fixpoint pipeline.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_stage2_3_fixpoint_scaling -- --test-threads=1 --nocapture`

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
        "[r8_stage2_3_fixpoint_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
struct FpLinearInput {
    n: int,
    prog_bytes: Bytes,
}

local push_dec(buf0: [int], v: int) -> [int] =
    if v == 0 { buf0.push(48) }
    else {
        local d = loop {
            initial r = v;
            initial rev: [int] = [];
            while r > 0;
            rev' = rev.push(48 + (r mod 10));
            r' = r div 10;
        };
        local out = loop {
            initial i = d.rev.len - 1;
            initial b = buf0;
            while i >= 0;
            b' = b.push(d.rev[i] else #outOfBounds -> 48);
            i' = i - 1;
        };
        out.b
    };

local ints_to_bytes(xs: [int]) -> Bytes = {
    local sim = loop i {
        while i < xs.len;
        initial b = Bytes();
        b' = b ++ Bytes((xs[i] else #outOfBounds -> 0) mod 256);
    };
    sim.b
};

setup_fp_linear(n: int) -> FpLinearInput = {
    local hdr = [109, 97, 105, 110, 40, 41, 45, 62, 105, 110, 116, 61, 123, 108, 111, 99, 97, 108, 32, 118, 48, 61, 49, 59];
    local body = loop k {
        while k < n - 1;
        initial buf = hdr;
        local b1 = push_dec(buf ++ [108, 111, 99, 97, 108, 32, 118], k + 1);
        local b2 = push_dec(b1 ++ [61, 118], k);
        buf' = b2 ++ [43, 49, 59];
    };
    local fin = push_dec(body.buf.push(118), n - 1) ++ [125, 59];
    FpLinearInput(n: n, prog_bytes: ints_to_bytes(fin))
};

local run_stage_pass(prog: Bytes) -> (bool, int, Bytes) = {
    local fe = s1_frontend_compile(prog);
    if !fe.ok { (false, -1, Bytes()) }
    else {
        local z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        local z1 = s1_opt_zir(z0);
        local obls = s1_verify_zir_cert(z1);
        local cg = s1_codegen_clif_and_elf(z1, 0, 0);
        local ev = s1_eval_zir(z1);
        local framed = fp_frame_stage_bundle(obls > 0 && cg.ok && ev[0], cg.artifact_bytes, [ev[1]], z1.nodes.len, obls);
        local dig = s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(framed));
        (obls > 0 && cg.ok && ev[0] && dig.len == 64, ev[1], dig)
    }
};

run_fp_linear(inp: FpLinearInput) -> int = {
    local s2 = run_stage_pass(inp.prog_bytes);
    local s3 = run_stage_pass(inp.prog_bytes);
    if s2[0] && s3[0] && s2[1] == inp.n && s3[1] == inp.n && s2[2] == s3[2] { s3[1] } else { -1 }
};

main() -> int = 0;
"#;

const O1_BENCH_BODY: &str = r#"
struct FpO1Pack {
    s2: FixpointDigestIndex,
    s3: FixpointDigestIndex,
    env: FixpointHermeticEnv,
}

setup_fp_o1(n: int) -> FpO1Pack = FpO1Pack(
    s2: fp_build_digest_index(n),
    s3: fp_build_digest_index(n),
    env: FixpointHermeticEnv(
        path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0,
        elf_bytes: 850000, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0,
    ),
);

bench_fp_o1(pack: FpO1Pack, idx: int) -> int = {
    local cmp = fp_o1_compare_stage_digests(pack.s2, pack.s3, idx);
    local hc = fp_verify_hermetic_env(pack.env);
    if cmp == 0 && hc == 0 { 0 } else { 1 }
};

main() -> int = 0;
"#;

fn bench_linear_fixpoint_pipeline(
    manifest_src: &str,
    frontend_src: &str,
    backend_src: &str,
    fixpoint_src: &str,
) -> BenchRes {
    let lin_src = format!(
        "{manifest_src}\n{frontend_src}\n{backend_src}\n{fixpoint_src}\n{LINEAR_BENCH_BODY}"
    );
    let (lin_jit, fids) = compile_zed_jit_named(
        "r8_fixpoint_linear_bench",
        &lin_src,
        &["setup_fp_linear", "run_fp_linear"],
    )?;
    let (f_setup, f_run) = (fids[0], fids[1]);
    let make_lin = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let n_arg = OwnedWord::int(n as i64);
        let word = lin_jit.call_func_owned(f_setup, &mut ctx, &[&n_arg])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            target_val: n as i64,
        })
    };
    let mut small = make_lin(48)?;
    let mut large = make_lin(384)?;
    let rep = check_scaling(
        "r8_fixpoint_stage2_stage3_linear",
        48,
        3,
        |n| n == 384,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let before = st.ctx.heap.live_objects();
            let val = match lin_jit.call_func_owned(f_run, &mut st.ctx, &[&st.word]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, st.target_val);
            assert_eq!(st.ctx.heap.live_objects(), before);
            val
        },
    )?;
    drop(small);
    drop(large);
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

fn bench_o1_digest_compare(fixpoint_src: &str) -> BenchRes {
    let o1_src = format!("{fixpoint_src}\n{O1_BENCH_BODY}");
    let (o1_jit, fids) = compile_zed_jit_named(
        "r8_fixpoint_o1_bench",
        &o1_src,
        &["setup_fp_o1", "bench_fp_o1"],
    )?;
    let (f_setup, f_run) = (fids[0], fids[1]);
    let make_o1 = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let n_arg = OwnedWord::int(n as i64);
        let word = o1_jit.call_func_owned(f_setup, &mut ctx, &[&n_arg])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            target_val: (n as i64) - 1,
        })
    };
    let mut small = make_o1(256)?;
    let mut large = make_o1(2048)?;
    let rep = check_scaling(
        "r8_fixpoint_digest_compare_o1_zero_alloc",
        256,
        3,
        |n| n == 2048,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let idx = OwnedWord::int(st.target_val);
            let val = match o1_jit.call_func_owned(f_run, &mut st.ctx, &[&st.word, &idx]) {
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
        "r8_fixpoint_neg_quadratic",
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
                "[r8_stage2_3_fixpoint_scaling] quadratic negative control rejected at {ratio:.2}x"
            );
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    let alloc_rep = check_scaling(
        "r8_fixpoint_neg_alloc_zero",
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
            eprintln!(
                "[r8_stage2_3_fixpoint_scaling] ExpectZero negative control rejected cleanly"
            );
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    let lin_rep = check_scaling(
        "r8_fixpoint_neg_sublinear",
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
                "[r8_stage2_3_fixpoint_scaling] Sublinear negative control rejected at {work_ratio:.2}x"
            );
        }
        other => return Err(format!("expected SublinearLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn r8_fixpoint_hardware_pmu_scaling_and_negative_controls() -> BenchRes {
    let manifest_src = read_rel("zed/bootstrap/stage1/manifest.zed")?;
    let frontend_src = read_rel("zed/bootstrap/stage1/frontend.zed")?;
    let backend_src = read_rel("zed/bootstrap/stage1/backend.zed")?;
    let fixpoint_src = read_rel("zed/bootstrap/fixpoint.zed")?;
    bench_linear_fixpoint_pipeline(&manifest_src, &frontend_src, &backend_src, &fixpoint_src)?;
    bench_o1_digest_compare(&fixpoint_src)?;
    run_negative_controls()
}
