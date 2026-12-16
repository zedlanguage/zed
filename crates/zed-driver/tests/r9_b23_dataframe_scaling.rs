//! Hardware-PMU `1x -> 8x` scaling benchmark for PB23 W7 (`dataframe/groupby_join.zed` & `frame.zed`):
//! - `df_sort_merge_path`: wide-span keys `i * 1000003 mod 2^40` (`4,096 -> 32,768`, 3 doublings)
//!   exercising the unbounded merge-sort fallback -> `Sublinear { max_ratio: 12.0 }`, `live_objects() == 0`;
//! - Negative control: Rust insertion sort on identical scale MUST fail `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn load_zed_lib(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/lib")
        .join(rel);
    let raw = fs::read_to_string(&p)?;
    if raw.starts_with("import ") || raw.contains("\nimport ") {
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&p, &pkg)?;
        assert!(!ws.has_errors(), "{rel}: {:?}", ws.diagnostics);
        return Ok(link_workspace_to_source(&ws));
    }
    Ok(raw)
}

fn strip_main(src: &str) -> String {
    match src.rfind("\nmain(") {
        Some(idx) => src[..idx].to_owned(),
        None => src.to_owned(),
    }
}

fn compile_bench(src: &str, fn_name: &str) -> Result<(JitModule, SymId), Box<dyn Error>> {
    let mut unit = compile_source_with_mode(
        "df_merge_scale.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}`"))?;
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
    Ok((jit, sym))
}

fn alloc_ints(ctx: &mut RtContext, xs: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(xs.len());
    for &x in xs {
        elems.push(OwnedWord::from_scalar(Word::int(x))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_b23_dataframe_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
}

fn verify_insertion_sort_neg_ctrl() -> BenchRes {
    let neg_ins = check_scaling(
        "df_neg_ctrl_insertion_sort",
        256,
        3,
        |n| (0..n as u64).rev().collect::<Vec<u64>>(),
        |src_v| {
            let mut a = src_v.clone();
            for i in 1..a.len() {
                let key = a[i];
                let mut j = i;
                while j > 0 && a[j - 1] > key {
                    a[j] = a[j - 1];
                    j -= 1;
                }
                a[j] = key;
            }
            black_box(a[0])
        },
    );
    match neg_ins {
        Err(BenchError::WorkLimitExceeded { .. }) => Ok(()),
        Ok(r) => {
            assert!(matches!(
                r.assert_work(WorkExpectation::Sublinear {
                    max_ratio: HARD_LIMIT_RATIO
                }),
                Err(BenchError::SublinearLimitExceeded { .. })
            ));
            Ok(())
        }
        Err(other) => Err(format!("unexpected negative control error: {other:?}").into()),
    }
}

#[test]
fn pb23_w7_df_sort_merge_path_pmu_scaling_and_neg_ctrl() -> BenchRes {
    let src = format!(
        "{}\n{}",
        strip_main(&load_zed_lib("dataframe/frame.zed")?),
        r#"
bench_sort_merge(k1: Vec(int), zs: Vec(int), ones: Vec(int)) -> int = {
    perm = fr_sort_values_2k(k1, ones, zs, ones, true, true, false);
    perm.len + (perm[0] else #outOfBounds -> 0)
};
main() -> int = 0;
"#
    );
    let (jit, sym) = compile_bench(&src, "bench_sort_merge")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mk_fixture = |c: &mut RtContext,
                      n: usize|
     -> Result<(OwnedWord, OwnedWord, OwnedWord), Box<dyn Error>> {
        let mask: i64 = (1i64 << 40) - 1;
        let ks: Vec<i64> = (0..n as i64)
            .map(|i| (i.wrapping_mul(1_000_003)) & mask)
            .collect();
        Ok((
            alloc_ints(c, &ks)?,
            alloc_ints(c, &vec![0i64; n])?,
            alloc_ints(c, &vec![1i64; n])?,
        ))
    };
    let (k_sm, z_sm, o_sm) = mk_fixture(&mut ctx, 4_096)?;
    let (k_lg, z_lg, o_lg) = mk_fixture(&mut ctx, 32_768)?;

    let rep = check_scaling(
        "df_sort_merge_path_4096_to_32768",
        4_096,
        3,
        |n| n == 4_096,
        |&is_sm| {
            let args = if is_sm {
                [&k_sm, &z_sm, &o_sm]
            } else {
                [&k_lg, &z_lg, &o_lg]
            };
            let out = jit.call_by_name_owned(sym, &mut ctx, &args).ok();
            let v = out
                .as_ref()
                .and_then(|w| w.as_ref(&ctx.heap).ok())
                .and_then(|r| r.as_int())
                .unwrap_or(-1);
            if let Some(w) = out {
                let _ = ctx.heap.release(w);
            }
            black_box(v)
        },
    )?;
    for w in [k_sm, z_sm, o_sm, k_lg, z_lg, o_lg] {
        ctx.heap.release(w)?;
    }
    log_rep(&rep);
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: HARD_LIMIT_RATIO,
    })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    verify_insertion_sort_neg_ctrl()
}
