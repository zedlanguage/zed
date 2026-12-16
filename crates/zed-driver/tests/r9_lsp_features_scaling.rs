//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-01a/lsp-features`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles the pure-Zed LSP feature handlers (`zed/tooling/lsp_handlers.zed` +
//! `zed/tooling/lsp_handlers/*.zed`) via Cranelift JIT once outside measured closures,
//! pre-allocates `1x -> 8x` handles on `RtHeap` (`live_objects() == 0` verified on every
//! call and `Drop`, zero interior mutability, asserting `val > 0` on EVERY driver), and proves:
//! 1. `O(N)` semantic token delta encoding + stream verification + `--duplicates` alpha-hash
//!    grouping (`256 -> 2048`, `MustAllocate`, `<= 9.0x` work & bytes);
//! 2. `O(N)` batch watch-probe purity check + deterministic evaluation (`64 -> 512`,
//!    `MustAllocate`, `<= 9.0x` work & bytes);
//! 3. `O(1)` zero-allocation `--by-hash` flat index lookup (`2,048 -> 16,384`, `<= 1.5x`
//!    work, `ExpectZero` `0 -> 0 B`);
//! 4. `O(log N)` production sealed hover + definition (`2,048 -> 16,384`,
//!    `<= 2.0x` work, `MustAllocate` `<= 1.5x` bytes) + unsealed `O(N)` negative control;
//! 5. Negative controls proving quadratic (`WorkLimitExceeded`), unsealed `lsp_handle_hover`
//!    (`SublinearLimitExceeded`), and allocating under `ExpectZero` (`UnexpectedAllocation`) fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HANDLER_SUBMODULES: &[&str] = &[
    "lsp_handlers/hover_inlay.zed",
    "lsp_handlers/tokens_nav.zed",
    "lsp_handlers/watch_probes.zed",
    "lsp_handlers/semantic_query.zed",
];

struct CompiledLspHarness {
    jit: JitModule,
    fn_build_batch: FuncId,
    fn_bench_tok_dup: FuncId,
    fn_bench_watch: FuncId,
    fn_build_hash_idx: FuncId,
    fn_bench_by_hash: FuncId,
    fn_build_spans_raw: FuncId,
    fn_build_spans: FuncId,
    fn_build_defs: FuncId,
    fn_bench_hov_def: FuncId,
    fn_bench_hov_unsealed: FuncId,
    fn_ident_hash: FuncId,
}

struct OwnedPair {
    ctx: RtContext,
    a: Option<OwnedWord>,
    b: Option<OwnedWord>,
    c: Option<OwnedWord>,
}

impl Drop for OwnedPair {
    fn drop(&mut self) {
        if let Some(w) = self.c.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.b.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.a.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedPair leaked RtHeap");
    }
}

fn tooling_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tooling")
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing residual function `{name}`").into())
}

fn compile_harness() -> Result<CompiledLspHarness, Box<dyn Error>> {
    let mut src = String::new();
    for rel in HANDLER_SUBMODULES {
        src.push_str(&fs::read_to_string(tooling_dir().join(rel))?);
        src.push('\n');
    }
    src.push_str(&fs::read_to_string(tooling_dir().join("lsp_handlers.zed"))?);
    src.push_str(
        r#"

bench_build_batch(n: int) -> LhBatchFixture = lh_build_batch_fixture(n);
bench_tok_dup(fix: LhBatchFixture) -> int = lh_bench_tokens_and_dups_linear(fix);
bench_watch(src: Bytes, vh: Vec(int), vv: Vec(int)) -> int = lh_bench_watch_probes_linear(src, vh, vv);
bench_build_hidx(n: int) -> AlphaHashIndex = sq_build_synthetic_hash_index(n);
bench_by_hash(idx: AlphaHashIndex, seed: int) -> int = lh_bench_by_hash_o1_zero_alloc(idx, seed);
bench_build_spans_raw(n: int) -> SpanFactIndex = hov_build_synthetic_index(n);
bench_build_spans(n: int) -> SealedSpanIndex | #badIndex = hov_seal_index(hov_build_synthetic_index(n));
bench_build_defs(n: int) -> SealedDefIndex | #badIndex = def_seal_index(def_build_synthetic_index(n));
bench_hov_def(spans: SealedSpanIndex | #badIndex, defs: SealedDefIndex | #badIndex, seed: int) -> int =
    match spans {
        #badIndex -> -1,
        s -> match defs {
            #badIndex -> -1,
            d -> lh_bench_hover_def_sealed(s, d, seed),
        },
    };
bench_hov_unsealed(spans: SpanFactIndex, seed: int) -> int = lh_bench_hover_unsealed(spans, seed);
bench_ident_hash(bs: Bytes) -> int = wp_ident_key(bs, 0, bs.len);
main() -> int = 0;
"#,
    );
    let mut unit = compile_source_with_mode(
        "r9_lsp_features_scaling",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let fn_build_batch = find_func(&unit, "bench_build_batch")?;
    let fn_bench_tok_dup = find_func(&unit, "bench_tok_dup")?;
    let fn_bench_watch = find_func(&unit, "bench_watch")?;
    let fn_build_hash_idx = find_func(&unit, "bench_build_hidx")?;
    let fn_bench_by_hash = find_func(&unit, "bench_by_hash")?;
    let fn_build_spans_raw = find_func(&unit, "bench_build_spans_raw")?;
    let fn_build_spans = find_func(&unit, "bench_build_spans")?;
    let fn_build_defs = find_func(&unit, "bench_build_defs")?;
    let fn_bench_hov_def = find_func(&unit, "bench_hov_def")?;
    let fn_bench_hov_unsealed = find_func(&unit, "bench_hov_unsealed")?;
    let fn_ident_hash = find_func(&unit, "bench_ident_hash")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok(CompiledLspHarness {
        jit,
        fn_build_batch,
        fn_bench_tok_dup,
        fn_bench_watch,
        fn_build_hash_idx,
        fn_bench_by_hash,
        fn_build_spans_raw,
        fn_build_spans,
        fn_build_defs,
        fn_bench_hov_def,
        fn_bench_hov_unsealed,
        fn_ident_hash,
    })
}

fn call_i64_checked(
    jit: &JitModule,
    func: FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> i64 {
    let live_before = ctx.heap.live_objects();
    let out = jit.call_func_owned(func, ctx, args).ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(owned) = out {
        let _ = ctx.heap.release(owned);
    }
    assert!(val > 0, "scaling driver returned non-positive value {val}");
    assert_eq!(ctx.heap.live_objects(), live_before, "RtHeap leak detected");
    black_box(val)
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r9_lsp_features_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(
        !rep.above_preferred,
        "{} work {:.2}x > preferred {:.1}x",
        rep.name, rep.work_ratio, PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn assert_sublinear(rep: &ScalingReport, max_ratio: f64) -> BenchRes {
    eprintln!(
        "[r9_lsp_features_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn make_watch_src(n_probes: usize) -> Vec<u8> {
    let mut out = String::with_capacity(n_probes * 48 + 64);
    out.push_str("f(x, y) = x + y;\n");
    for i in 0..n_probes {
        if i % 8 == 0 {
            out.push_str("s = \"\"\"\n//> 999\n\"\"\";\n/*\n//> 888\n*/\n");
        }
        let _ = writeln!(out, "//> (x + {}) * 2 - y", (i % 9) + 1);
    }
    out.into_bytes()
}

fn build_watch_pair(h: &CompiledLspHarness, n: usize) -> Result<OwnedPair, Box<dyn Error>> {
    let mut ctx = RtContext::default();
    let x_bs = ctx.heap.alloc_bytes_owned(b"x")?;
    let y_bs = ctx.heap.alloc_bytes_owned(b"y")?;
    let hx_w = h.jit.call_func_owned(h.fn_ident_hash, &mut ctx, &[&x_bs])?;
    let hy_w = h.jit.call_func_owned(h.fn_ident_hash, &mut ctx, &[&y_bs])?;
    ctx.heap.release(x_bs)?;
    ctx.heap.release(y_bs)?;
    let vh = ctx.heap.alloc_pvec_owned(&[&hx_w, &hy_w])?;
    ctx.heap.release(hx_w)?;
    ctx.heap.release(hy_w)?;
    let v0 = OwnedWord::int(41);
    let v1 = OwnedWord::int(13);
    let vv = ctx.heap.alloc_pvec_owned(&[&v0, &v1])?;
    let src = ctx.heap.alloc_bytes_owned(&make_watch_src(n))?;
    Ok(OwnedPair {
        ctx,
        a: Some(src),
        b: Some(vh),
        c: Some(vv),
    })
}

fn bench_tokens_and_dups_linear(h: &CompiledLspHarness) -> BenchRes {
    let build_one = |n: i64| -> Result<OwnedPair, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let arg = OwnedWord::int(n);
        let fix = h.jit.call_func_owned(h.fn_build_batch, &mut ctx, &[&arg])?;
        Ok(OwnedPair {
            ctx,
            a: Some(fix),
            b: None,
            c: None,
        })
    };
    let mut small = build_one(256)?;
    let mut large = build_one(2048)?;
    let rep = check_scaling(
        "r9_lsp_sem_tokens_and_dups_256_to_2048",
        256,
        8,
        |n| n > 256,
        |&is_large| {
            let p = if is_large { &mut large } else { &mut small };
            let Some(fix) = p.a.as_ref() else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_bench_tok_dup, &mut p.ctx, &[fix])
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn bench_watch_probes_linear(h: &CompiledLspHarness) -> BenchRes {
    let mut small = build_watch_pair(h, 64)?;
    let mut large = build_watch_pair(h, 512)?;
    let rep = check_scaling(
        "r9_lsp_watch_probes_purity_eval_64_to_512",
        64,
        8,
        |n| n > 64,
        |&is_large| {
            let p = if is_large { &mut large } else { &mut small };
            let (Some(s), Some(vh), Some(vv)) = (p.a.as_ref(), p.b.as_ref(), p.c.as_ref()) else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_bench_watch, &mut p.ctx, &[s, vh, vv])
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn bench_by_hash_o1_zero_alloc(h: &CompiledLspHarness) -> BenchRes {
    let build_one = |n: i64| -> Result<OwnedPair, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let arg = OwnedWord::int(n);
        let idx = h
            .jit
            .call_func_owned(h.fn_build_hash_idx, &mut ctx, &[&arg])?;
        Ok(OwnedPair {
            ctx,
            a: Some(idx),
            b: None,
            c: None,
        })
    };
    let mut small = build_one(2048)?;
    let mut large = build_one(16384)?;
    let rep = check_scaling(
        "r9_lsp_by_hash_o1_zero_alloc_2048_to_16384",
        2048,
        8,
        |n| (n > 2048, OwnedWord::int(n as i64)),
        |(is_large, seed)| {
            let p = if *is_large { &mut large } else { &mut small };
            let Some(idx) = p.a.as_ref() else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_bench_by_hash, &mut p.ctx, &[idx, seed])
        },
    )?;
    assert_sublinear(&rep, 1.5)
}

fn bench_hover_def_sealed(h: &CompiledLspHarness) -> BenchRes {
    let build_one = |n: i64| -> Result<OwnedPair, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let arg = OwnedWord::int(n);
        let spans = h.jit.call_func_owned(h.fn_build_spans, &mut ctx, &[&arg])?;
        let defs = h.jit.call_func_owned(h.fn_build_defs, &mut ctx, &[&arg])?;
        Ok(OwnedPair {
            ctx,
            a: Some(spans),
            b: Some(defs),
            c: None,
        })
    };
    let mut small = build_one(2048)?;
    let mut large = build_one(16384)?;
    let rep = check_scaling(
        "r9_lsp_hover_def_sealed_2048_to_16384",
        2048,
        8,
        |n| (n > 2048, OwnedWord::int(n as i64)),
        |(is_large, seed)| {
            let p = if *is_large { &mut large } else { &mut small };
            let (Some(sp), Some(df)) = (p.a.as_ref(), p.b.as_ref()) else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_bench_hov_def, &mut p.ctx, &[sp, df, seed])
        },
    )?;
    eprintln!(
        "[r9_lsp_features_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep
        .bytes_ratio
        .ok_or("missing bytes_ratio for sealed hover/def")?;
    assert!(br <= 1.5, "sealed hover/def bytes {br:.2}x > 1.5x");
    Ok(())
}

fn bench_hover_unsealed_neg(h: &CompiledLspHarness) -> BenchRes {
    let build_raw = |n: i64| -> Result<OwnedPair, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let arg = OwnedWord::int(n);
        let spans = h
            .jit
            .call_func_owned(h.fn_build_spans_raw, &mut ctx, &[&arg])?;
        Ok(OwnedPair {
            ctx,
            a: Some(spans),
            b: None,
            c: None,
        })
    };
    let mut small = build_raw(512)?;
    let mut large = build_raw(4096)?;
    let rep = check_scaling(
        "neg_ctrl_unsealed_hover_512_to_4096",
        512,
        5,
        |n| (n > 512, OwnedWord::int(n as i64)),
        |(is_large, seed)| {
            let p = if *is_large { &mut large } else { &mut small };
            let Some(sp) = p.a.as_ref() else {
                return black_box(0i64);
            };
            call_i64_checked(&h.jit, h.fn_bench_hov_unsealed, &mut p.ctx, &[sp, seed])
        },
    )?;
    assert!(
        matches!(
            rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "unsealed hover must exceed 2.0x, got {:.2}x",
        rep.work_ratio
    );
    Ok(())
}

fn verify_negative_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_lsp_features",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r9_lsp_features",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn r9_lsp_features_all_scaling_and_negative_controls() -> BenchRes {
    let h = compile_harness()?;
    bench_tokens_and_dups_linear(&h)?;
    bench_watch_probes_linear(&h)?;
    bench_by_hash_o1_zero_alloc(&h)?;
    bench_hover_def_sealed(&h)?;
    bench_hover_unsealed_neg(&h)?;
    verify_negative_controls()
}
