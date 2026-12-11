//! Hardware-PMU `1x -> 8x` scaling benchmarks for P24 Pure-Zed formatter (`P0-2`, `P1-7`):
//! - `format.zed`: `1,024 -> 8,192` declarations (`Linear`, `<= 9.0x` preferred, `MustAllocate`);
//! - `format/doc.zed`: `32,768 -> 262,144` doc items rendered via `fdoc_render` (`Linear`, `MustAllocate`);
//! - Deterministic negative controls (`WorkLimitExceeded` and `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(p)?)
}

fn strip_main(src: &str) -> String {
    match src.rfind("\nmain(") {
        Some(idx) => src[..idx].to_owned(),
        None => src.to_owned(),
    }
}

struct CompiledBench {
    jit: JitModule,
    build_sym: SymId,
    run_sym: SymId,
}

impl CompiledBench {
    fn compile(tag: &str, src: &str, build_fn: &str, run_fn: &str) -> Result<Self, Box<dyn Error>> {
        let mut unit =
            compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{tag}:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let build_sym = unit
            .interner
            .get(build_fn)
            .ok_or_else(|| format!("missing `{build_fn}`"))?;
        let run_sym = unit
            .interner
            .get(run_fn)
            .ok_or_else(|| format!("missing `{run_fn}`"))?;
        let elab = unit.elaborated().ok_or("missing elaborated")?;
        let module = elab.module.clone();
        let rc_plan = elab.rc_plan.clone();
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &module,
            &rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )?;
        Ok(Self {
            jit,
            build_sym,
            run_sym,
        })
    }

    fn build_fixture(&self, ctx: &mut RtContext, n: i64) -> Result<OwnedWord, Box<dyn Error>> {
        let arg = OwnedWord::from_scalar(Word::int(n))?;
        Ok(self.jit.call_by_name_owned(self.build_sym, ctx, &[&arg])?)
    }
}

fn call_i64(b: &CompiledBench, ctx: &mut RtContext, fx: &OwnedWord) -> i64 {
    let out = b.jit.call_by_name_owned(b.run_sym, ctx, &[fx]).ok();
    let v = out
        .as_ref()
        .and_then(|w| w.as_ref(&ctx.heap).ok())
        .and_then(|r| r.as_int())
        .unwrap_or(-1);
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    black_box(v)
}

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r9_port_fmt_regress_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio <= LINEAR_CAP, "work {:.2}x", rep.work_ratio);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= LINEAR_CAP, "bytes {br:.2}x");
    }
    Ok(())
}

fn verify_fmt_neg_controls(r_fmt: &ScalingReport) -> BenchRes {
    let neg_q = check_scaling(
        "p24_fmt_neg_ctrl_quadratic",
        96,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(neg_q, Err(BenchError::WorkLimitExceeded { .. })));
    assert!(matches!(
        r_fmt.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

fn bench_fmt_canonical_prebuild(ctx: &mut RtContext) -> Result<ScalingReport, Box<dyn Error>> {
    let fmt_src = format!(
        "{}\n{}\n",
        strip_main(&load_zed("zed/bootstrap_full/compiler/format.zed")?),
        r#"
fmt_build_decls(n: int) -> Vec(int) =
    loop i {
        initial .s: Vec(int) = [];
        while i < n;
        s' = s.push(102).push(40).push(41).push(32).push(45).push(62).push(32)
              .push(105).push(110).push(116).push(32).push(61).push(32).push(49).push(59).push(10);
    }.s;
fmt_run_canonical(src: Vec(int)) -> int = {
    r = fmt_format_canonical(src);
    if r.status == 0 { r.out.len } else { -1 }
};
main() -> int = 0;
"#
    );
    let b_fmt = CompiledBench::compile(
        "p24_fmt_scale.zed",
        &fmt_src,
        "fmt_build_decls",
        "fmt_run_canonical",
    )?;
    let fx_sm = b_fmt.build_fixture(ctx, 1_024)?;
    let fx_lg = b_fmt.build_fixture(ctx, 8_192)?;
    assert!(call_i64(&b_fmt, ctx, &fx_sm) > 0);
    let r_fmt = check_scaling(
        "p24_format_canonical_1024_to_8192_decls",
        1_024,
        3,
        |n| n == 1_024,
        |&is_sm| call_i64(&b_fmt, ctx, if is_sm { &fx_sm } else { &fx_lg }),
    )?;
    ctx.heap.release(fx_sm)?;
    ctx.heap.release(fx_lg)?;
    assert_linear(&r_fmt)?;
    Ok(r_fmt)
}

fn bench_fdoc_render_prebuild(ctx: &mut RtContext) -> BenchRes {
    let doc_src = format!(
        "{}\n{}\n",
        strip_main(&load_zed("zed/bootstrap_full/compiler/format/doc.zed")?),
        r#"
struct FdocFx { arena: FdocArena, root: int }
fdoc_build_large(n: int) -> FdocFx = {
    a0 = fdoc_new_arena();
    tx = fdoc_text_bytes(a0, [97, 98]);
    items = loop i {
        initial .v: Vec(int) = [];
        while i < n;
        v' = v.push(tx.id).push(fdoc_hardline_id());
    }.v;
    cat = fdoc_concat(tx.arena, items);
    FdocFx(arena: cat.arena, root: cat.id)
};
fdoc_run_render(fx: FdocFx) -> int = fdoc_render(fx.arena, fx.root, 80).len;
main() -> int = 0;
"#
    );
    let b_doc = CompiledBench::compile(
        "p24_doc_scale.zed",
        &doc_src,
        "fdoc_build_large",
        "fdoc_run_render",
    )?;
    let fx_sm = b_doc.build_fixture(ctx, 32_768)?;
    let fx_lg = b_doc.build_fixture(ctx, 262_144)?;
    assert_eq!(call_i64(&b_doc, ctx, &fx_sm), 32_768 * 3);
    let r_doc = check_scaling(
        "p24_fdoc_render_32768_to_262144_items",
        32_768,
        3,
        |n| n == 32_768,
        |&is_sm| call_i64(&b_doc, ctx, if is_sm { &fx_sm } else { &fx_lg }),
    )?;
    ctx.heap.release(fx_sm)?;
    ctx.heap.release(fx_lg)?;
    assert_linear(&r_doc)
}

#[test]
fn p24_formatter_unbounded_decls_and_doc_render_pmu_scaling() -> BenchRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let r_fmt = bench_fmt_canonical_prebuild(&mut ctx)?;
    bench_fdoc_render_prebuild(&mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    verify_fmt_neg_controls(&r_fmt)
}
