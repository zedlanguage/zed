//! Hardware-PMU `1x -> 8x` scaling benchmarks for PB23 W5 (`toml.zed`, `text_configs.zed`, `csv_tsv.zed`):
//! `toml_keys`, `toml_tables`, `yaml_anchors`, `ini_keys`, `csv_rows`, `tsv_rows` at `2,000 -> 16,000`,
//! plus quadratic `WorkLimitExceeded` negative control (`live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct Lib {
    jit: JitModule,
    interner: Interner,
}

impl Lib {
    fn compile(rel: &str) -> Result<Self, Box<dyn Error>> {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/lib")
            .join(rel);
        let raw = fs::read_to_string(&p)?;
        let src = if raw.starts_with("import ") || raw.contains("\nimport ") {
            let pkg = zed_driver::PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..zed_driver::PackageConfig::default()
            };
            let ws = zed_driver::load_workspace_from_file(&p, &pkg)?;
            assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
            zed_driver::link_workspace_to_source(&ws)
        } else {
            raw
        };
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            &src,
            zed_check::intrinsics::IntrinsicCheckConfig::default(),
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(staged.parsed.errors.is_empty() && staged.resolved.errors.is_empty());
        assert!(!staged.typed.has_errors());
        let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
        let atoms = AtomTable::from_interner(&mut interner);
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, interner })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bs.len());
    for &b in bs {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn run_pair(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    ctx: &mut RtContext,
    sm: &OwnedWord,
    lg: &OwnedWord,
    extra: &[&OwnedWord],
) -> BenchRes {
    let rep = check_scaling(
        name,
        2_000,
        3,
        |n| n == 2_000,
        |&is_sm| {
            let mut args = Vec::with_capacity(1 + extra.len());
            args.push(if is_sm { sm } else { lg });
            args.extend_from_slice(extra);
            let out = jit.call_by_name_owned(sym, ctx, &args).ok();
            let raw = out.as_ref().map_or(0u64, |w| {
                w.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload())
            });
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            black_box(raw)
        },
    )?;
    assert_linear(&rep)
}

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r9_b23_text_configs_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio <= LINEAR_CAP, "work {:.2}x", rep.work_ratio);
    Ok(())
}

fn mk_kv_bytes(n: usize) -> Vec<u8> {
    let mut s = String::with_capacity(n * 12);
    for i in 0..n {
        s.push_str(&format!("k{i} = 1\n"));
    }
    s.into_bytes()
}

fn bench_toml(ctx: &mut RtContext) -> BenchRes {
    let toml = Lib::compile("formats/toml.zed")?;
    let s_toml = toml.sym("tcfg_parse_toml")?;
    let (tk_s, tk_l) = (
        alloc_bytes(ctx, &mk_kv_bytes(2_000))?,
        alloc_bytes(ctx, &mk_kv_bytes(16_000))?,
    );
    run_pair(
        "toml_keys_2000_to_16000",
        &toml.jit,
        s_toml,
        ctx,
        &tk_s,
        &tk_l,
        &[],
    )?;
    ctx.heap.release(tk_s)?;
    ctx.heap.release(tk_l)?;

    let mk_tbls = |n: usize| -> Vec<u8> {
        let mut s = String::with_capacity(n * 10);
        for i in 0..n {
            s.push_str(&format!("[t{i}]\n"));
        }
        s.into_bytes()
    };
    let (tt_s, tt_l) = (
        alloc_bytes(ctx, &mk_tbls(2_000))?,
        alloc_bytes(ctx, &mk_tbls(16_000))?,
    );
    run_pair(
        "toml_tables_2000_to_16000",
        &toml.jit,
        s_toml,
        ctx,
        &tt_s,
        &tt_l,
        &[],
    )?;
    ctx.heap.release(tt_s)?;
    ctx.heap.release(tt_l)?;
    Ok(())
}

fn bench_yaml_and_ini(ctx: &mut RtContext) -> BenchRes {
    let tcfg = Lib::compile("formats/text_configs.zed")?;
    let (s_yaml, s_ini) = (
        tcfg.sym("tcfg_parse_yaml_safe")?,
        tcfg.sym("tcfg_parse_ini")?,
    );
    let mk_yaml = |n: usize| -> Vec<u8> {
        let mut s = String::with_capacity(n * 28);
        for i in 0..n {
            s.push_str(&format!("a{i}: &x{i} 1\n"));
        }
        for i in 0..n {
            s.push_str(&format!("b{i}: *x{i}\n"));
        }
        s.into_bytes()
    };
    let (ya_s, ya_l) = (
        alloc_bytes(ctx, &mk_yaml(2_000))?,
        alloc_bytes(ctx, &mk_yaml(16_000))?,
    );
    let (lim_a, lim_n) = (OwnedWord::int(100_000), OwnedWord::int(200_000));
    run_pair(
        "yaml_anchors_2000_to_16000",
        &tcfg.jit,
        s_yaml,
        ctx,
        &ya_s,
        &ya_l,
        &[&lim_a, &lim_n],
    )?;
    ctx.heap.release(ya_s)?;
    ctx.heap.release(ya_l)?;

    let (ik_s, ik_l) = (
        alloc_bytes(ctx, &mk_kv_bytes(2_000))?,
        alloc_bytes(ctx, &mk_kv_bytes(16_000))?,
    );
    run_pair(
        "ini_keys_2000_to_16000",
        &tcfg.jit,
        s_ini,
        ctx,
        &ik_s,
        &ik_l,
        &[],
    )?;
    ctx.heap.release(ik_s)?;
    ctx.heap.release(ik_l)?;
    Ok(())
}

fn bench_toml_and_yaml(ctx: &mut RtContext) -> BenchRes {
    bench_toml(ctx)?;
    bench_yaml_and_ini(ctx)
}

#[test]
fn pb23_w5_text_configs_and_csv_tsv_pmu_scaling() -> BenchRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    bench_toml_and_yaml(&mut ctx)?;

    let csv = Lib::compile("formats/csv_tsv.zed")?;
    let s_csv = csv.sym("csvt_decode_table")?;
    let (m0, m2, tab, com) = (
        OwnedWord::int(0),
        OwnedWord::int(2),
        OwnedWord::int(9),
        OwnedWord::int(44),
    );
    let mk_rows = |n: usize, sep: char| -> Vec<u8> {
        let mut s = String::with_capacity(n * 14);
        for i in 0..n {
            s.push_str(&format!("r{i}{sep}val{sep}{i}\n"));
        }
        s.into_bytes()
    };
    let (cs_s, cs_l) = (
        alloc_bytes(&mut ctx, &mk_rows(2_000, ','))?,
        alloc_bytes(&mut ctx, &mk_rows(16_000, ','))?,
    );
    run_pair(
        "csv_rows_2000_to_16000",
        &csv.jit,
        s_csv,
        &mut ctx,
        &cs_s,
        &cs_l,
        &[&m2, &com],
    )?;
    ctx.heap.release(cs_s)?;
    ctx.heap.release(cs_l)?;

    let (ts_s, ts_l) = (
        alloc_bytes(&mut ctx, &mk_rows(2_000, '\t'))?,
        alloc_bytes(&mut ctx, &mk_rows(16_000, '\t'))?,
    );
    run_pair(
        "tsv_rows_2000_to_16000",
        &csv.jit,
        s_csv,
        &mut ctx,
        &ts_s,
        &ts_l,
        &[&m0, &tab],
    )?;
    ctx.heap.release(ts_s)?;
    ctx.heap.release(ts_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Negative control: quadratic scan over keys must fail `WorkLimitExceeded`.
    let neg_q = check_scaling(
        "w5_neg_ctrl_quadratic_key_scan",
        96,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..i {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(neg_q, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
