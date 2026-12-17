//! Pre-v0.0.1 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) and Core-0
//! Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for `zed/lib/dataframe/**`,
//! `zed/lib/ml/llama/**`, `zed/lib/{codec_wire,net}.zed`, and `zed/prelude/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, assert_bytes_ratio, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, link_workspace_to_source,
    load_workspace_from_file, prepare_source_with_prelude, verify_differential,
    verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct JitUnit {
    jit: JitModule,
    interner: Interner,
}

impl JitUnit {
    fn compile_lib(rel: &str, extra: &str) -> Result<Self, Box<dyn Error>> {
        let mut src = load_lib_source(rel)?;
        if !extra.is_empty() {
            src.push('\n');
            src.push_str(extra);
        }
        Self::compile_source(rel, &src)
    }

    fn compile_source(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let prep = prepare_source_with_prelude(src, true);
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            &prep.source,
            zed_check::intrinsics::IntrinsicCheckConfig {
                allow_intrinsic_decls: true,
                trusted_prelude_start: None,
            },
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            staged.parsed.errors.is_empty()
                && staged.resolved.errors.is_empty()
                && !staged.typed.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?} typed={:?}",
            staged.parsed.errors,
            staged.resolved.errors,
            staged.typed.has_errors()
        );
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
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }

    fn call_i64_1(&self, sym: SymId, ctx: &mut RtContext, n: i64) -> i64 {
        let mut out = 0_i64;
        if let Ok(a) = OwnedWord::from_scalar(Word::int(n)) {
            if let Ok(w) = self.jit.call_by_name_owned(sym, ctx, &[&a]) {
                out = w
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int())
                    .unwrap_or(0);
                let _ = ctx.heap.release(w);
            }
            let _ = ctx.heap.release(a);
        }
        out
    }
}

fn load_lib_source(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/lib")
        .join(rel);
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    assert!(
        !ws.has_errors(),
        "workspace errors in {rel}: {:?}",
        ws.diagnostics
    );
    let linked = link_workspace_to_source(&ws);
    let mut out = String::with_capacity(linked.len());
    for line in linked.lines() {
        if !line.trim_start().starts_with("main() -> int =") {
            out.push_str(line);
            out.push('\n');
        }
    }
    Ok(out)
}

fn assert_four_way_dot(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] Pre-PE mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] Post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn test_01_four_way_dataframe_facade_parity() -> TestRes {
    let mut src = load_lib_source("dataframe.zed")?;
    src.push_str(
        r#"
main() -> int {
  plan = df_validate_pipeline(
    [10, 20, 30],
    [DF_DTYPE[#int64], DF_DTYPE[#float64], DF_DTYPE[#bool]],
    [5, 5, 5],
    DF_JOIN[#left],
    4,
    DF_FMT[#json],
  );
  d_bool = df_dtype_info(DF_DTYPE_BOOL());
  hdr_ok = df_wire_magic_ok([90, 68, 70, 49, 1]);
  raw = [
    91, 123, 97, 58, 49, 44, 98, 58, 48, 120, 49, 48, 125, 44,
    123, 98, 58, 50, 44, 97, 58, 51, 125, 93,
  ];
  tbl = df_read_json(raw, 2);
  js = df_write_json_i(1, 2, [7, 9], [1, 1]);
  if plan.status == 0 && d_bool.width_bytes == 1 && hdr_ok
    && tbl.status == 0 && tbl.n_rows == 2 && tbl.n_cols == 2 && js.len() > 0 then 101 else 0
}
"#,
    );
    assert_four_way_dot("audit_df_facade", &src, "int:101")
}

#[test]
fn test_02_four_way_dataframe_column_and_groupby_parity() -> TestRes {
    let mut src_col = load_lib_source("dataframe/column.zed")?;
    src_col.push_str(
        r#"
main() -> int {
  ci = col_make_int(COL_DTYPE[#int64], [1, 0, 1], [1, 1, 1]);
  cb = col_astype(ci, COL_DTYPE[#bool]);
  cf = col_astype(cb, COL_DTYPE[#float64]);
  c2 = col_make_f64([2.0, 4.0, 0.0], [1, 1, 1]);
  c_div = col_binop_f(cf, c2, COL_OP[#div]);
  c_mul = col_binop_f(cf, c2, COL_OP[#mul]);
  if cb.status == 0 && cb.dtype == COL_DTYPE_BOOL() && cf.status == 0
    && c_div.status == 0 && !col_mask_is_valid(c_div.mask, 2)
    && c_mul.status == 0 then 202 else 0
}
"#,
    );
    assert_four_way_dot("audit_df_column", &src_col, "int:202")?;

    let mut src_gj = load_lib_source("dataframe/groupby_join.zed")?;
    src_gj.push_str(
        r#"
main() -> int {
  g = gj_groupby_agg([1, 1, 2], [0, 0, 0], [1, 1, 1], [10.0, 20.0, 5.0], [1, 1, 1]);
  j_in = gj_merge([1, 2], [0, 0], [1, 1], [2, 3], [0, 0], [1, 1], GJ_JOIN_INNER());
  j_anti = gj_merge([1, 2], [0, 0], [1, 1], [2, 3], [0, 0], [1, 1], GJ_JOIN_ANTI());
  if g.status == 0 && g.n_groups == 2 && j_in.status == 0
    && j_in.len == 1 && j_anti.status == 0 && j_anti.len == 1 then 203 else 0
}
"#,
    );
    assert_four_way_dot("audit_df_groupby_join", &src_gj, "int:203")
}

#[test]
fn test_03_four_way_llama_soundness_and_quant_parity() -> TestRes {
    let mut src = load_lib_source("ml/llama/audit_test.zed")?;
    src.push_str(
        r#"
main() -> int {
  ok = test_audit_round_clamp_inf_and_gqa_bounds();
  if ok then 303 else 0
}
"#,
    );
    assert_four_way_dot("audit_llama_soundness", &src, "int:303")
}

#[test]
fn test_04_four_way_prelude_core_codec_and_lib_net_parity() -> TestRes {
    let prelude_src = r#"
main() -> int {
  b_ok = popcount(0xF0F0) == 8 && clz(1) == 63 && ctz(8) == 3;
  c_ok = codec_class_rank(codec_class_meet(#canonicalCodec, #codec)) == 1
    && invertibility_rank(#bijective) == 3;
  u32_c = bin_u32(#little);
  t_l = lines();
  t_e = escaped();
  cp_ok = text_escape_needed(9) && !text_escape_needed(65) && text_tsv_forbidden_strict(9);
  if b_ok && c_ok && u32_c.steps.len() == 1
    && t_l.steps.len() == 1 && t_e.steps.len() == 1 && cp_ok then 404 else 0
}
"#;
    let rep = verify_differential(
        "audit_prelude_core_codec",
        prelude_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, "int:404");
    assert_eq!(rep.jit_pre_pe_canonical, "int:404");
    assert_eq!(rep.jit_post_pe_canonical, "int:404");
    assert_eq!(rep.aot_canonical, "int:404");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let mut cw_src = load_lib_source("codec_wire.zed")?;
    cw_src.push_str(
        r#"
main() -> int {
  ok_js = [91, 49, 44, 123, 34, 97, 34, 58, 116, 114, 117, 101, 125, 93];
  st = json_validate_bytes(ok_js, 4);
  bad_d = json_validate_bytes(ok_js, 1);
  ok1 = if st is JsonStats then st.values == 4 && st.max_observed_depth == 2 else false;
  ok2 = bad_d is #jsonDepthExceeded;
  if ok1 && ok2 then 405 else 0
}
"#,
    );
    assert_four_way_dot("audit_codec_wire", &cw_src, "int:405")?;

    let mut net_src = load_lib_source("net.zed")?;
    net_src.push_str(
        r#"
main() -> int {
  req = [
    71, 69, 84, 32, 47, 32, 72, 84, 84, 80, 47, 49, 46, 49, 13, 10,
    72, 111, 115, 116, 58, 32, 97, 46, 116, 101, 115, 116, 13, 10, 13, 10,
  ];
  r = http_parse_request(req);
  ok1 = if r is HttpRequest then r.header_count == 1 else false;
  bad = [71, 69, 84, 32, 47, 32, 72, 84, 84, 80, 47, 49, 46, 49, 10];
  ok2 = http_parse_request(bad) is #httpCrlfInjection;
  if ok1 && ok2 then 406 else 0
}
"#,
    );
    assert_four_way_dot("audit_net_http", &net_src, "int:406")
}

fn alloc_int_vec(ctx: &mut RtContext, xs: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(xs.len());
    for &x in xs {
        elems.push(OwnedWord::from_scalar(Word::int(x))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for e in elems {
        ctx.heap.release(e)?;
    }
    Ok(arr)
}

#[test]
fn test_05_pmu_dataframe_and_llama_and_prelude_scaling_plus_negative_controls() -> TestRes {
    let df_unit = JitUnit::compile_lib(
        "dataframe.zed",
        r#"
bench_df_validate_n(names: Vec(int), dtypes: Vec(int), lens: Vec(int)) -> int {
  p = df_validate_pipeline(names, dtypes, lens, DF_JOIN[#inner], 4, DF_FMT[#csv]);
  p.digest
}
bench_df_dtype_o1(iters: int) -> int = loop i {
  initial .acc = 0;
  while i < iters;
  acc' = acc + (if df_dtype_valid(i mod 6) then 1 else 0);
}.acc;
"#,
    )?;
    let sym_val = df_unit.sym("bench_df_validate_n")?;
    let sym_o1 = df_unit.sym("bench_df_dtype_o1")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (n1, n8) = (64_i64, 512_i64);
    let names1 = alloc_int_vec(&mut ctx, &(0..n1).collect::<Vec<_>>())?;
    let dtypes1 = alloc_int_vec(&mut ctx, &(0..n1).map(|i| i % 6).collect::<Vec<_>>())?;
    let lens1 = alloc_int_vec(&mut ctx, &vec![100_i64; n1 as usize])?;
    let names8 = alloc_int_vec(&mut ctx, &(0..n8).collect::<Vec<_>>())?;
    let dtypes8 = alloc_int_vec(&mut ctx, &(0..n8).map(|i| i % 6).collect::<Vec<_>>())?;
    let lens8 = alloc_int_vec(&mut ctx, &vec![100_i64; n8 as usize])?;

    let df_rep = check_scaling_allocating(
        "df_validate_pipeline_linear_64_to_512",
        n1 as usize,
        3,
        |n| n,
        |&n| {
            let args: [&OwnedWord; 3] = if n == n1 as usize {
                [&names1, &dtypes1, &lens1]
            } else {
                [&names8, &dtypes8, &lens8]
            };
            let mut out = 0_i64;
            if let Ok(w) = df_unit.jit.call_by_name_owned(sym_val, &mut ctx, &args) {
                out = w
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int())
                    .unwrap_or(0);
                let _ = ctx.heap.release(w);
            }
            out
        },
    )?;
    eprintln!(
        "[PMU] df_validate_pipeline ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes={:?}",
        df_rep.metric, df_rep.work_ratio, df_rep.work_small, df_rep.work_large, df_rep.bytes_ratio
    );
    for h in [names1, dtypes1, lens1, names8, dtypes8, lens8] {
        ctx.heap.release(h)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    let df_z_rep = check_scaling(
        "df_dtype_valid_zero_alloc_256_to_2048",
        256,
        3,
        |n| n as i64,
        |&n| df_unit.call_i64_1(sym_o1, &mut ctx, n),
    )?;
    assert_bytes_ratio(&df_z_rep, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] df_dtype_valid_zero_alloc ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes=0",
        df_z_rep.metric, df_z_rep.work_ratio, df_z_rep.work_small, df_z_rep.work_large
    );
    assert_eq!(ctx.heap.live_objects(), 0);

    let llama_unit = JitUnit::compile_lib(
        "ml/llama/num.zed",
        r#"
bench_llama_num_fill_round(n: int) -> int {
  k = if n > 0 then n else 0;
  xs = fill_int(k, round_clamp_int(3.7, -127, 127));
  xs.len
}
"#,
    )?;
    let sym_pad = llama_unit.sym("bench_llama_num_fill_round")?;
    let llama_rep = check_scaling_allocating(
        "llama_num_fill_round_linear_256_to_2048",
        256,
        3,
        |n| n as i64,
        |&n| llama_unit.call_i64_1(sym_pad, &mut ctx, n),
    )?;
    eprintln!(
        "[PMU] llama_num_fill_round ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes={:?}",
        llama_rep.metric,
        llama_rep.work_ratio,
        llama_rep.work_small,
        llama_rep.work_large,
        llama_rep.bytes_ratio
    );
    assert_eq!(ctx.heap.live_objects(), 0);

    let pre_unit = JitUnit::compile_source(
        "prelude_bitops_bench",
        r#"
bench_prelude_bitops(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = acc + popcount(i * 17 + 3) + clz(i + 1) + ctz(i + 1);
}.acc;
"#,
    )?;
    let sym_pre = pre_unit.sym("bench_prelude_bitops")?;
    let pre_rep = check_scaling(
        "prelude_bitops_zero_alloc_256_to_2048",
        256,
        3,
        |n| n as i64,
        |&n| pre_unit.call_i64_1(sym_pre, &mut ctx, n),
    )?;
    assert_bytes_ratio(&pre_rep, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] prelude_bitops_zero_alloc ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes=0",
        pre_rep.metric, pre_rep.work_ratio, pre_rep.work_small, pre_rep.work_large
    );
    assert_eq!(ctx.heap.live_objects(), 0);

    let neg_work = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                for j in 0..n {
                    acc = black_box(acc)
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(i ^ j ^ 1);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    eprintln!("[PMU] neg_ctrl_quadratic_work caught: {neg_work:?}");

    let neg_alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        32,
        3,
        |n| n as u64,
        |&n| {
            let v: Vec<u64> = (0..n).collect();
            black_box(v.len())
        },
    )?;
    let neg_alloc = assert_bytes_ratio(&neg_alloc_rep, BytesExpectation::ExpectZero);
    assert!(matches!(
        neg_alloc,
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    eprintln!("[PMU] neg_ctrl_unexpected_alloc caught: {neg_alloc:?}");
    Ok(())
}
