//! Idiomatic refactor audit for `zed/lib/dataframe/{json_num,io_delim,json_rows}.zed`:
//! zero bare magic numbers, `OVER_500 = 0`, 4-way differential parity (`< 1 MB` stripped AOT ELF,
//! `0` compiler symbols/DWARF/RPATH, `live_objects() == 0`, `unique_poison_trips() == 0`), and
//! Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, format_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TARGET_FILES: [&str; 3] = [
    "zed/lib/dataframe/json_num.zed",
    "zed/lib/dataframe/io_delim.zed",
    "zed/lib/dataframe/json_rows.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_df_id_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn link_df_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = TempDirGuard::new(tag)?;
    let df_dst = dir.0.join("dataframe");
    fs::create_dir_all(&df_dst)?;
    let lib_src = repo_root().join("zed/lib");
    fs::copy(lib_src.join("zed.manifest"), dir.0.join("zed.manifest"))?;
    fs::copy(lib_src.join("dataframe.zed"), dir.0.join("dataframe.zed"))?;
    for ent in fs::read_dir(lib_src.join("dataframe"))? {
        let ent = ent?;
        let p = ent.path();
        if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, df_dst.join(ent.file_name()))?;
        }
    }
    let entry = dir.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way_and_clean_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    for tier in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(tier, expected, "[{tag}] 4-way canonical mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join(format!("{tag}_aot"))))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    eprintln!(
        "[4way+elf] {tag}: canonical={} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

struct JitBench {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitBench {
    fn compile(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source_with_mode(
            label,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        self.jit
            .func_by_name(sym)
            .ok_or_else(|| format!("missing FuncId `{name}`").into())
    }

    fn build(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> Result<OwnedWord, Box<dyn Error>> {
        let arg = OwnedWord::int(n);
        self.jit
            .call_func_owned(fid, ctx, &[&arg])
            .map_err(|e| format!("setup failed: {e:?}").into())
    }

    fn call_n(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
        let arg = OwnedWord::int(black_box(n));
        self.take_int(self.jit.call_func_owned(fid, ctx, &[&arg]).ok(), ctx)
    }

    fn call_w(&self, fid: FuncId, ctx: &mut RtContext, inp: &OwnedWord) -> i64 {
        self.take_int(self.jit.call_func_owned(fid, ctx, &[inp]).ok(), ctx)
    }

    fn take_int(&self, res: Option<OwnedWord>, ctx: &mut RtContext) -> i64 {
        let Some(w) = res else { return 0 };
        let val = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(w);
        val
    }
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    cap: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").ok().as_deref() == Some("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(wexp)?;
    rep.assert_bytes(bexp)?;
    assert!(
        rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap,
        "{}: exceeded cap {cap:.2}x",
        rep.name
    );
    Ok(())
}

fn run_alloc_pmu(u: &JitBench, (mk_fn, run_fn, tag): (&str, &str, &str), n1: usize) -> TestRes {
    let (f_mk, f_run) = (u.fid(mk_fn)?, u.fid(run_fn)?);
    let mut check_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let check_in = u.build(f_mk, &mut check_ctx, n1 as i64)?;
    let _ = u.call_w(f_run, &mut check_ctx, &check_in);
    check_ctx.heap.release(check_in)?;
    assert_eq!(check_ctx.heap.live_objects(), 0);
    assert_eq!(check_ctx.heap.unique_poison_trips(), 0);
    let rep = check_scaling_fresh(
        tag,
        n1,
        5,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let inp = u
                .build(f_mk, &mut c, n as i64)
                .unwrap_or_else(|_| OwnedWord::int(0));
            (c, inp)
        },
        |(mut c, inp)| {
            let v = u.call_w(f_run, &mut c, &inp);
            let _ = c.heap.release(inp);
            black_box(v)
        },
    )?;
    assert_pmu(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn test_01_hygiene_zero_magic_numbers_loc_and_format() -> TestRes {
    for rel in TARGET_FILES {
        let src = fs::read_to_string(repo_root().join(rel))?;
        assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
        assert!(!src.contains(".filter("), "{rel}: uses banned `.filter(`");
        let fmt = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: not formatted with `zedc fmt`");
        let mut in_body = false;
        for (idx, line) in src.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("struct ")
                || (trimmed.contains('(') && trimmed.contains("->") && !trimmed.starts_with("//"))
            {
                in_body = true;
            }
            if in_body && !trimmed.starts_with("//") {
                assert!(
                    !trimmed.contains("is int["),
                    "{rel}:{}: raw `is int[...]` in body",
                    idx + 1
                );
            }
        }
    }
    Ok(())
}

#[test]
fn test_02_four_way_json_num_and_json_rows_parity_and_elf() -> TestRes {
    let src = link_df_driver(
        "idiom_df_json",
        r#"
import dataframe.{df_read_json, df_read_ndjson};
import dataframe.json_num.{df_is_id_cont, df_is_id_start, df_parse_json5_val};

main() -> int {
  j1 = [
    239, 187, 191, 47, 47, 32, 99, 13, 10, 91, 123, 34, 97, 92, 110, 34, 58, 32, 48, 120, 49, 48,
    44, 32, 98, 58, 32, 45, 50, 46, 53, 101, 49, 125, 44, 47, 42, 120, 42, 47, 123, 98, 58, 32,
    78, 97, 78, 44, 32, 39, 97, 92, 110, 39, 58, 32, 45, 73, 110, 102, 105, 110, 105, 116, 121,
    125, 93,
  ];
  t1 = df_read_json(j1, 2);
  sub = df_parse_json5_val(
    [50, 46, 50, 50, 53, 48, 55, 51, 56, 53, 56, 53, 48, 55, 50, 48, 49, 49, 101, 45, 51, 48, 56],
    0, 23,
  );
  bad = df_read_json([91, 123, 97, 58, 49, 125, 44, 123, 122, 58, 50, 125, 93], 1);
  nd = [123, 97, 58, 49, 44, 98, 58, 50, 125, 10, 123, 98, 58, 52, 44, 97, 58, 51, 125];
  t2 = df_read_ndjson(nd, 2);
  ok1 = t1.status == 0 && t1.n_rows == 2 && t1.n_cols == 2 && (t1.fv[0] else #outOfBounds -> 0.0) == 16.0
    && (t1.fv[1] else #outOfBounds -> 0.0) == -25.0 && (t1.valid[2] else #outOfBounds -> 1) == 0
    && (t1.valid[3] else #outOfBounds -> 1) == 0;
  ok2 = sub.ok == 1 && sub.is_null == 0 && sub.val > 0.0 && bad.status == -2;
  ok3 = t2.status == 0 && t2.n_rows == 2 && (t2.fv[2] else #outOfBounds -> 0.0) == 3.0
    && (t2.fv[3] else #outOfBounds -> 0.0) == 4.0 && df_is_id_cont(57) && !df_is_id_start(57);
  if ok1 && ok2 && ok3 then 4101 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("idiom_df_json", &src, "int:4101")
}

#[test]
fn test_03_four_way_io_delim_parity_and_elf() -> TestRes {
    let src = link_df_driver(
        "idiom_df_delim",
        r#"
import dataframe.io_tensor.{iot_read_delim, iot_to_delim_i};

main() -> int {
  csv = [
    239, 187, 191, 99, 48, 44, 99, 49, 13, 10, 48, 120, 49, 48, 44, 45, 50, 46, 53, 101, 49, 13,
    10, 110, 117, 108, 108, 44, 78, 97, 78, 10,
  ];
  t1 = iot_read_delim(csv, 44, true);
  w = iot_to_delim_i(2, 2, [10, -20, 30, 0], [1, 1, 1, 0], 9, true);
  t2 = iot_read_delim(w, 9, true);
  e1 = iot_read_delim(csv, 59, true);
  e2 = iot_read_delim([49, 44, 50, 10, 51, 10], 44, false);
  ok1 = t1.status == 0 && t1.n_rows == 2 && t1.n_cols == 2 && (t1.fv[0] else #outOfBounds -> 0.0) == 16.0
    && (t1.fv[1] else #outOfBounds -> 0.0) == -25.0 && (t1.valid[2] else #outOfBounds -> 1) == 0
    && (t1.valid[3] else #outOfBounds -> 1) == 0;
  ok2 = t2.status == 0 && t2.n_rows == 2 && (t2.fv[0] else #outOfBounds -> 0.0) == 10.0
    && (t2.fv[1] else #outOfBounds -> 0.0) == -20.0 && (t2.valid[3] else #outOfBounds -> 1) == 0;
  ok3 = e1.status == -1 && e2.status == -2;
  if ok1 && ok2 && ok3 then 4102 else 0
}
"#,
    )?;
    assert_4way_and_clean_elf("idiom_df_delim", &src, "int:4102")
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let df_src = link_df_driver(
        "pmu_df_json",
        r#"
import dataframe.{df_read_ndjson};
import dataframe.json_num.{df_hash_slot, df_is_id_cont, df_is_ws, df_norm_json5};

bench_o1_classify(n: int) -> int {
  b = n mod 128;
  loop i {
    initial .acc = 0;
    while i < 256;
    c = (b + i) mod 128;
    acc' = acc + df_hash_slot(c, 63) + if df_is_ws(c) || df_is_id_cont(c) then 1 else 0;
  }.acc
}
mk_ndjson(n: int) -> Vec(int) {
  row = [123, 97, 58, 49, 50, 46, 53, 44, 98, 58, 45, 55, 125, 10];
  loop r {
    initial .out: Vec(int) = [];
    while r < n;
    out' = loop j { initial .o = out; while j < row.len; o' = o.push(row[j] else #outOfBounds -> 10); }.o;
  }.out
}
run_norm_json5(bs: Vec(int)) -> int = df_norm_json5(bs).out.len;
run_read_ndjson(bs: Vec(int)) -> int = df_read_ndjson(bs, 2).n_rows;
"#,
    )?;
    let u_df = JitBench::compile("pmu_df_json", &df_src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = u_df.fid("bench_o1_classify")?;
    let r_o1 = check_scaling(
        "df_json_classify_o1",
        64,
        5,
        |n| n as i64,
        |&n| u_df.call_n(f_o1, &mut ctx, n),
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;
    run_alloc_pmu(
        &u_df,
        ("mk_ndjson", "run_norm_json5", "df_norm_json5_o_n"),
        64,
    )?;
    run_alloc_pmu(
        &u_df,
        ("mk_ndjson", "run_read_ndjson", "df_read_ndjson_o_n"),
        64,
    )?;

    let io_src = link_df_driver(
        "pmu_df_delim",
        r#"
import dataframe.io_tensor.{iot_read_delim};

mk_csv(n: int) -> Vec(int) {
  row = [49, 50, 46, 53, 44, 45, 55, 10];
  loop r {
    initial .out: Vec(int) = [];
    while r < n;
    out' = loop j { initial .o = out; while j < row.len; o' = o.push(row[j] else #outOfBounds -> 10); }.o;
  }.out
}
run_read_csv(bs: Vec(int)) -> int = iot_read_delim(bs, 44, false).n_rows;
"#,
    )?;
    let u_io = JitBench::compile("pmu_df_delim", &io_src)?;
    run_alloc_pmu(&u_io, ("mk_csv", "run_read_csv", "iot_read_delim_o_n"), 64)
}

#[test]
fn test_05_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quad_o_n2",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc: i64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling_allocating(
        "neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as i64)
        },
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    let lin = check_scaling(
        "neg_linear_not_o1",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc: i64 = 0;
            for i in 0..(n * 16) {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
