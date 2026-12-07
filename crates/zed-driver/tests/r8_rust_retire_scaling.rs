//! Pinned hardware-PMU `1x -> 8x` scaling verification for the `Zed0` release-chain
//! manifest verifier, RFC-8259 JSON renderer, and `O(1)` 256-bit seal slot lookup.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_rust_retire_scaling -- --test-threads=1 --nocapture`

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
        "[r8_rust_retire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
struct BmLinearInput {
    anchor: BmDigest256,
    links: [Zed0ChainLink],
    rtag: Bytes,
    ztag: Bytes,
}

setup_bm_linear(n: int) -> BmLinearInput = {
    local anc = BmDigest256(d0: 101, d1: 202, d2: 303, d3: 404);
    local art = BmDigest256(d0: 505, d1: 606, d2: 707, d3: 808);
    local sim = loop i {
        while i < n;
        initial prev = anc;
        initial acc: [Zed0ChainLink] = [];
        local nxt = bm_seal_combine(prev, BmDigest256(d0: i + 11, d1: i + 23, d2: i + 37, d3: i + 53));
        local lk = Zed0ChainLink(
            stage_id: i + 1, elf_bytes: 937824, elf_digest: nxt, artifact_digest: art,
            parent_digest: prev, compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, hermetic_ok: true,
        );
        acc' = acc.push(lk);
        prev' = nxt;
    };
    BmLinearInput(
        anchor: anc,
        links: sim.acc,
        rtag: Bytes(114, 117, 115, 116, 45, 98, 111, 111, 116, 115, 116, 114, 97, 112, 45, 118, 48, 46, 49),
        ztag: Bytes(122, 101, 100, 48, 45, 118, 48, 46, 49),
    )
};

run_bm_linear(inp: BmLinearInput) -> int = {
    local res = bm_verify_chain_batch(inp.links, inp.anchor);
    local sim = loop i {
        while i < inp.links.len;
        initial bytes_tot = 0;
        local d = (inp.links[i] else #outOfBounds -> Zed0ChainLink(
            stage_id: 0, elf_bytes: 0, elf_digest: inp.anchor, artifact_digest: inp.anchor,
            parent_digest: inp.anchor, compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, hermetic_ok: true,
        )).elf_digest;
        local js = bm_render_zed0_manifest_json(Zed0SealVerdict(
            ok: res[0], error_code: res[1], fixpoint_equal: true, ddc_equal: true,
            chain_linked: true, hygiene_clean: true, tags_valid: true, rust_retired: true,
            stage2_elf_bytes: 937824, compiler_units: 25, libzed_core_count: 14,
            corpus_passed: 31, postlink_tcb_routines: 5, seal_digest: res[2],
            stage0_digest: inp.anchor, stage1_digest: d, stage2_digest: d,
            stage3_digest: d, ddc_stage2_b_digest: d, rust_tag: inp.rtag, zed0_tag: inp.ztag,
        ));
        bytes_tot' = bytes_tot + js.len;
    };
    if res[0] && res[1] == 0 { sim.bytes_tot } else { -1 }
};

main() -> int = 0;
"#;

const O1_BENCH_BODY: &str = r#"
struct BmO1Pack {
    tbl: BmSealIndex,
    exp: BmDigest256,
    exp_bytes: int,
}

setup_bm_o1(n: int) -> BmO1Pack = {
    local t = bm_build_seal_index(n);
    local idx = n - 1;
    local e = BmDigest256(
        d0: t.w0[idx] else #outOfBounds -> 0,
        d1: t.w1[idx] else #outOfBounds -> 0,
        d2: t.w2[idx] else #outOfBounds -> 0,
        d3: t.w3[idx] else #outOfBounds -> 0,
    );
    BmO1Pack(tbl: t, exp: e, exp_bytes: t.elf_bytes[idx] else #outOfBounds -> 0)
};

run_bm_o1(p: BmO1Pack, idx: int) -> int =
    bm_o1_verify_seal_slot(p.tbl, idx, p.exp, p.exp_bytes);

main() -> int = 0;
"#;

fn bench_linear_chain_and_json(manifest_src: &str) -> BenchRes {
    let src = format!("{manifest_src}\n{LINEAR_BENCH_BODY}");
    let (jit, fids) = compile_zed_jit_named(
        "bm_linear_bench",
        &src,
        &["setup_bm_linear", "run_bm_linear"],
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
        "r8_rust_retire_chain_verify_and_json_linear",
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

fn bench_o1_256bit_seal_slot(manifest_src: &str) -> BenchRes {
    let src = format!("{manifest_src}\n{O1_BENCH_BODY}");
    let (jit, fids) = compile_zed_jit_named("bm_o1_bench", &src, &["setup_bm_o1", "run_bm_o1"])?;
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
        "r8_rust_retire_o1_256bit_seal_slot_zero_alloc",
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
        "r8_rust_retire_neg_quadratic",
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
                "[r8_rust_retire_scaling] quadratic negative control rejected at {ratio:.2}x"
            );
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    let alloc_rep = check_scaling(
        "r8_rust_retire_neg_alloc_zero",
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
            eprintln!("[r8_rust_retire_scaling] ExpectZero negative control rejected cleanly");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    let lin_rep = check_scaling(
        "r8_rust_retire_neg_sublinear",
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
                "[r8_rust_retire_scaling] Sublinear negative control rejected at {work_ratio:.2}x"
            );
        }
        other => return Err(format!("expected SublinearLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn r8_rust_retire_hardware_pmu_scaling_and_negative_controls() -> BenchRes {
    let manifest_src = read_rel("zed/bootstrap/manifest.zed")?;
    bench_linear_chain_and_json(&manifest_src)?;
    bench_o1_256bit_seal_slot(&manifest_src)?;
    run_negative_controls()
}
