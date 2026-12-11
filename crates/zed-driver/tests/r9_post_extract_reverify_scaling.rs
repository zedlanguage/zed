//! Pinned hardware-PMU `1x -> 8x` scaling verification and negative controls for
//! `R9-00/post-extract-reverify` (`zed/bootstrap/post_extract_verify.zed`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features -p zed-driver --test r9_post_extract_reverify_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct PreparedHeapWord {
    ctx: RtContext,
    word: OwnedWord,
    target_val: i64,
}

impl Drop for PreparedHeapWord {
    fn drop(&mut self) {
        let owned = std::mem::replace(&mut self.word, OwnedWord::int(0));
        let _ = self.ctx.heap.release(owned);
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "PreparedHeapWord leaked RC heap objects during scaling teardown"
        );
    }
}

fn read_pev_source() -> Result<String, Box<dyn Error>> {
    let p =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/bootstrap/post_extract_verify.zed");
    Ok(fs::read_to_string(p)?)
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
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_post_extract_reverify_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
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

const LINEAR_BENCH_BODY: &str = r#"
struct PevLinearInput {
    units: [PevCorpusUnit],
}

setup_pev_linear(n: int) -> PevLinearInput = {
    lp = loop i {
        while i < n;
        initial .acc: [PevCorpusUnit] = [];
        d = PevDigest256(
            d0: i * 17 + 11, d1: i * 31 + 23, d2: i * 47 + 37, d3: i * 61 + 53,
        );
        acc' = acc.push(PevCorpusUnit(
            corpus_num: i + 1, rust_ok: true, self_ok: true,
            rust_bytes: 512 + (i mod 256) * 8, self_bytes: 512 + (i mod 256) * 8,
            rust_decls: 4 + (i mod 12), self_decls: 4 + (i mod 12),
            rust_digest: d, self_digest: d,
        ));
    };
    PevLinearInput(units: lp.acc)
};

run_pev_linear(inp: PevLinearInput) -> int = {
    res = pev_verify_corpus_batch(inp.units, inp.units.len);
    dflt = PevCorpusUnit(
        corpus_num: 1, rust_ok: true, self_ok: true, rust_bytes: 512, self_bytes: 512,
        rust_decls: 4, self_decls: 4, rust_digest: res[3], self_digest: res[3],
    );
    lp = loop i {
        while i < inp.units.len;
        initial .tot = 0;
        u = inp.units[i] else #outOfBounds -> dflt;
        js = pev_render_json(PevReport(
            ok: res[0], error_code: res[1], loc_reduction_bps: 5067,
            flat_libzed_files: 0, domain_count: 8, fixpoint_equal: true,
            cross_dir_equal: true, corpus_matched: res[2],
            rust_speedup_x1000: 6200, self_speedup_x1000: 5900,
            parity_16c_bps: 9800, stage2_elf_bytes: 724000,
            stage2_digest: u.rust_digest, corpus_digest: res[3],
        ));
        tot' = tot + js.len;
    };
    if res[0] && res[1] == 0 { lp.tot } else { -1 }
};

main() -> int = 0;
"#;

const O1_BENCH_BODY: &str = r#"
struct PevO1Pack {
    tbl: PevDigestIndex,
    exp: PevDigest256,
    exp_dom: int,
}

setup_pev_o1(n: int) -> PevO1Pack = {
    t = pev_build_digest_index(n);
    idx = n - 1;
    e = PevDigest256(
        d0: t.w0[idx] else #outOfBounds -> 0,
        d1: t.w1[idx] else #outOfBounds -> 0,
        d2: t.w2[idx] else #outOfBounds -> 0,
        d3: t.w3[idx] else #outOfBounds -> 0,
    );
    PevO1Pack(tbl: t, exp: e, exp_dom: t.dom_ids[idx] else #outOfBounds -> 0)
};

run_pev_o1(p: PevO1Pack, idx: int) -> int =
    pev_o1_probe_equiv(p.tbl, idx, p.exp, p.exp_dom);

main() -> int = 0;
"#;

#[test]
fn r9_pev_linear_corpus_verify_and_json_pmu_scaling() -> BenchRes {
    let pev_src = read_pev_source()?;
    let src = format!("{pev_src}\n{LINEAR_BENCH_BODY}");
    let (jit, fids) = compile_zed_jit_named(
        "pev_linear_bench",
        &src,
        &["setup_pev_linear", "run_pev_linear"],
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
        "r9_pev_corpus_verify_and_json_32_to_256",
        32,
        3,
        |n| n == 256,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let out = jit.call_func_owned(f_run, &mut st.ctx, &[&st.word]);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(-1);
                    let _ = st.ctx.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            assert!(val > 0, "linear PEV verifier returned {val}");
            black_box(val)
        },
    )?;
    let _ = (small.target_val, large.target_val);
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r9_pev_o1_digest_equiv_probe_expect_zero_pmu_scaling() -> BenchRes {
    let pev_src = read_pev_source()?;
    let src = format!("{pev_src}\n{O1_BENCH_BODY}");
    let (jit, fids) = compile_zed_jit_named("pev_o1_bench", &src, &["setup_pev_o1", "run_pev_o1"])?;
    let (f_setup, f_run) = (fids[0], fids[1]);
    let make_input = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let nw = OwnedWord::int(n as i64);
        let word = jit.call_func_owned(f_setup, &mut ctx, &[&nw])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            target_val: (n - 1) as i64,
        })
    };
    let mut small = make_input(256)?;
    let mut large = make_input(2048)?;
    let rep = check_scaling(
        "r9_pev_o1_256bit_probe_256_to_2048",
        256,
        7,
        |n| n == 2048,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let idx_w = OwnedWord::int(st.target_val);
            let out = jit.call_func_owned(f_run, &mut st.ctx, &[&st.word, &idx_w]);
            let val = match out {
                Ok(w) => w.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, 0, "O(1) digest equivalence probe returned {val}");
            black_box(val)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn r9_pev_negative_controls_3_of_3() -> BenchRes {
    let quad = check_scaling(
        "r9_pev_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "r9_pev_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_pev_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
