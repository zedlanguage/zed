//! End-to-end verification of Zed's Pure-Zed Pandas-Style DataFrame Library (`R9-02c/dataframe`):
//! 1. All six Pure-Zed modules (`<= 500` LOC) parse, format idempotently, pass `zed-check`
//!    (`CheckConfig::UNIFORM_BLOCKS`, 0 warnings), and compose collision-free.
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//!    ELF < 1 MB`, `0` compiler symbols, `0` host rpaths, `live_objects() == 0`) on all six modules.
//! 3. Live native JIT cross-verification vs Rust oracles (columns, Kleene logic, Neumaier stats,
//!    O(1) schemas, multi-key sort/groupby/6-mode joins/concat, two-stack SWAG rolling & circular
//!    deque, pivot/melt/explode, Postel JSON5-to-strict-RFC8259/CSV/TSV/ZDF1/tagged codecs, OLS).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source, format_source, inspect_elf64, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const MODULES: [(&str, &str); 6] = [
    ("dataframe", "zed/lib/dataframe.zed"),
    ("column", "zed/lib/dataframe/column.zed"),
    ("frame", "zed/lib/dataframe/frame.zed"),
    ("groupby_join", "zed/lib/dataframe/groupby_join.zed"),
    ("window_reshape", "zed/lib/dataframe/window_reshape.zed"),
    ("io_tensor", "zed/lib/dataframe/io_tensor.zed"),
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_df_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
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

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "[{name}] parse errors: {:?}",
        parsed.errors
    );
    let fmt1 = format_source(name, src)?;
    let fmt2 = format_source(name, &fmt1.formatted)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{name}] formatter not idempotent"
    );
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] zed-check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

struct JitHarness {
    unit: CompiledUnit,
    jit: JitModule,
    ctx: RtContext,
}

impl JitHarness {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_checked_default(name, src)?;
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            unit,
            jit,
            ctx: RtContext::new(DEFAULT_STACK_LIMIT),
        })
    }

    fn int(&mut self, fn_name: &str, args: &[OwnedWord]) -> Result<i64, Box<dyn Error>> {
        let sym = self.unit.interner.get(fn_name).ok_or(fn_name)?;
        let refs: Vec<&OwnedWord> = args.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut self.ctx, &refs)?;
        let val = out
            .as_ref(&self.ctx.heap)?
            .as_word()
            .as_int()
            .ok_or(fn_name)?;
        self.ctx.heap.release(out)?;
        assert_eq!(self.ctx.heap.live_objects(), 0, "heap leak `{fn_name}`");
        Ok(val)
    }

    fn seq<T>(
        &mut self,
        fn_name: &str,
        args: &[OwnedWord],
        mut decode: impl FnMut(zed_rt::WordRef<'_>) -> Option<T>,
    ) -> Result<Vec<T>, Box<dyn Error>> {
        let sym = self.unit.interner.get(fn_name).ok_or(fn_name)?;
        let refs: Vec<&OwnedWord> = args.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut self.ctx, &refs)?;
        let vals = {
            let wref = out.as_ref(&self.ctx.heap)?;
            let items = match self.ctx.heap.inspect_obj_tag(wref)? {
                ObjTag::PVecRoot => self.ctx.heap.inspect_pvec_items(wref)?,
                ObjTag::Array => self.ctx.heap.inspect_array_items(wref)?,
                ObjTag::PamSeq => self.ctx.heap.inspect_pam_seq_items(wref)?,
                other => return Err(format!("bad seq tag {other:?} in `{fn_name}`").into()),
            };
            items
                .into_iter()
                .map(|w| decode(w).ok_or_else(|| format!("bad elem in `{fn_name}`").into()))
                .collect::<Result<Vec<T>, Box<dyn Error>>>()?
        };
        self.ctx.heap.release(out)?;
        assert_eq!(self.ctx.heap.live_objects(), 0, "heap leak `{fn_name}`");
        Ok(vals)
    }

    fn ints(&mut self, fn_name: &str, args: &[OwnedWord]) -> Result<Vec<i64>, Box<dyn Error>> {
        self.seq(fn_name, args, |w| w.as_word().as_int())
    }

    fn floats(&mut self, fn_name: &str, args: &[OwnedWord]) -> Result<Vec<f64>, Box<dyn Error>> {
        self.seq(fn_name, args, |w| w.as_f64())
    }
}

fn bytes_lit(s: &str) -> String {
    s.bytes()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

fn assert_close(label: &str, got: f64, expected: f64, tol: f64) {
    assert!(
        (got - expected).abs() <= tol,
        "[{label}] mismatch: got={got:.12}, expected={expected:.12}, tol={tol}"
    );
}

fn verify_four_way_and_elf_audit(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked_default(&format!("{tag}.zed"), src)?;
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical
        ],
        [&rep.aot_canonical; 3],
        "[{tag}] 4-way mismatch"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF >= 1 MB"
    );

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.aot_canonical);
    eprintln!(
        "[r9_dataframe] 4-way `{tag}`={} aot={} B",
        rep.aot_canonical, linked.size_bytes
    );
    Ok(rep.aot_canonical)
}

#[test]
fn r9_dataframe_modules_parse_format_check_and_compose() -> TestRes {
    let mut combined = String::new();
    for (name, rel) in MODULES {
        let src = read_zed_file(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "[{rel}] {loc} LOC exceeds 500-LOC limit");
        let _unit = compile_checked_default(name, &src)?;
        combined.push_str(&strip_main(&src));
        combined.push_str("\n\n");
    }
    combined.push_str(
        "main() -> int = df_self_check() + col_self_check() + fr_self_check() \
         + gj_self_check() + wr_self_check() + iot_self_check();\n",
    );
    let mut h = JitHarness::compile("dataframe_all_composed.zed", &combined)?;
    let total = h.int("main", &[])?;
    assert!(total > 100_000, "unexpected sum {total}");
    Ok(())
}

#[test]
fn r9_dataframe_four_way_parity_and_aot_elf_audit() -> TestRes {
    for (name, rel) in MODULES {
        let src = read_zed_file(rel)?;
        let out = verify_four_way_and_elf_audit(&format!("df_{name}"), &src)?;
        let raw = out.strip_prefix("int:").unwrap_or(&out);
        let val: i64 = raw.parse()?;
        assert!(val >= 20_000, "[{name}] self-check returned {val}");
    }
    Ok(())
}

#[test]
fn r9_dataframe_column_and_frame_semantics_vs_rust_oracle() -> TestRes {
    let src = format!(
        "{}\n\n{}\n\n{}",
        strip_main(&read_zed_file("zed/lib/dataframe/column.zed")?),
        strip_main(&read_zed_file("zed/lib/dataframe/frame.zed")?),
        r#"
harness_col_kleene() -> Vec(int) {
    // 9 Kleene (AND, OR) pairs across (0=false, 1=true, 2=null) plus 3 NOT results.
    local ts: Vec(int) = [0, 1, 2];
    local out = loop i {
        initial res: Vec(int) = [];
        while i < 9;
        local a = col_gi(ts, i div 3, 2);
        local b = col_gi(ts, i mod 3, 2);
        res' = res.push(col_kleene_and(a, b)).push(col_kleene_or(a, b));
    }.res;
    out.push(col_kleene_not(0)).push(col_kleene_not(1)).push(col_kleene_not(2))
}

harness_col_casts_and_nulls() -> Vec(int) {
    // Exact Int64 -> Float64 OK; >53-bit Int64 -> Float64 rejected (-2);
    // fractional Float64 -> Int64 rejected (-2); non-bool Int64 -> Bool rejected (-2);
    // -0.0 sign test; NullMask bitset count & lookup.
    local c_int = col_make_int(0, [42, -7, 0], [1, 1, 0]);
    local ok_f = col_astype(c_int, 1);
    local c_big = col_make_int(0, [9007199254740993], [1]);
    local bad_big = col_astype(c_big, 1);
    local c_flt = col_make_f64([2.0, 2.5], [1, 1]);
    local bad_frac = col_astype(c_flt, 0);
    local c_flt_exact = col_make_f64([3.0, -4.0], [1, 1]);
    local ok_i = col_astype(c_flt_exact, 0);
    local bad_bool = col_astype(col_make_int(0, [0, 2], [1, 1]), 2);
    local ok_bool = col_astype(col_make_int(0, [0, 1], [1, 1]), 2);
    local nz = if col_is_neg_zero(-0.0) && !col_is_neg_zero(0.0) { 1 } else { 0 };
    local mk = col_mask_from_flags([1, 0, 1, 1, 0, 1]);
    local mk_ok = if col_mask_valid_count(mk, 6) == 4 && col_mask_is_valid(mk, 0) && !col_mask_is_valid(mk, 1) && col_mask_is_valid(mk, 5) { 1 } else { 0 };
    local c_f3 = col_make_f64([1.5, 0.0, 3.5], [1, 0, 1]);
    local filled = col_fillna_f(c_f3, 9.0);
    local dropped = col_dropna(c_f3);
    local c_nu = col_make_int(0, [10, 20, 10, 30, 20], [1, 1, 0, 1, 1]);
    [
        ok_f.status, bad_big.status, bad_frac.status, ok_i.status,
        bad_bool.status, ok_bool.status, nz, mk_ok,
        col_mask_valid_count(filled.mask, filled.len), dropped.len,
        col_nunique_i(c_nu),
    ]
}

harness_col_stats() -> Vec(f64) {
    local canc = col_neumaier_sum_f([10000000000000000.0, 1.0, -10000000000000000.0, 2.0]);
    local st = col_reduce_stats_f(col_make_f64([10.0, 20.0, 0.0, 30.0, 40.0, 50.0], [1, 1, 0, 1, 1, 1]), 1);
    local q10 = col_quantile_sorted([10.0, 20.0, 30.0, 40.0, 50.0], 0.1) else #domainError -> -1.0;
    local ds = fr_describe_f([10.0, 20.0, 0.0, 30.0, 40.0, 50.0], [1, 1, 0, 1, 1, 1]);
    local inf_s = col_neumaier_sum_f([1.0 / 0.0, 1.0]);
    local inf_d = fr_describe_f([1.0 / 0.0, 1.0], [1, 1]);
    local inf_ok = if inf_s > 0.0 && (inf_s - inf_s) != 0.0 && inf_d.mean > 0.0 && (inf_d.mean - inf_d.mean) != 0.0 { 1.0 } else { 0.0 };
    [canc, st.sum, st.mean, st.var, st.std, st.min_v, st.max_v, st.median, q10, ds.q25, ds.q50, ds.q75, inf_ok]
}

harness_frame_ops() -> Vec(int) {
    local names = loop i { initial o: Vec(int) = []; while i < 64; o' = o.push(100 + i * 7); }.o;
    local dts = loop i { initial o: Vec(int) = []; while i < 64; o' = o.push(i mod 6); }.o;
    local lens = loop i { initial o: Vec(int) = []; while i < 64; o' = o.push(10); }.o;
    local sc = fr_make_schema(names, dts, lens);
    local hits = loop i {
        initial ok = 1;
        while i < 64;
        ok' = if ok != 0 && fr_col_lookup_o1(sc.index, 100 + i * 7) == i { 1 } else { 0 };
    }.ok;
    local miss = fr_col_lookup_o1(sc.index, 999999);
    local sel = fr_select(sc, [100, 107]);
    local drp1 = fr_drop(sel, 100);
    local drp0 = fr_drop(drp1, 107);
    local bad_drop = fr_drop(sel, 777);
    local ren_dup = fr_rename(sel, 100, 107);
    local upd = fr_with_col(sel, 100, 5, 10);
    local bad_add = fr_with_col(sel, 999, 0, 9);
    // Stable multi-key sort with na_first=true and na_first=false.
    local p_last = fr_sort_values_2k([2, 1, 9, 1], [1, 1, 0, 1], [30, 50, 10, 20], [1, 1, 1, 1], true, true, false);
    local p_first = fr_sort_values_2k([2, 1, 9, 1], [1, 1, 0, 1], [30, 50, 10, 20], [1, 1, 1, 1], true, true, true);
    local ded = fr_drop_duplicates_i([5, 2, 5, 3, 2], [1, 1, 1, 1, 1]);
    local top2 = fr_nlargest_indices([4, 9, 1, 7], [1, 1, 1, 1], 2);
    local bad_vc = fr_value_counts_i([1, 2], [1]).vals.len + fr_nlargest_indices([1, 2], [1], 1).len + fr_nsmallest_indices([1, 2], [1], 1).len;
    [
        sc.status, hits, miss, sel.col_count, drp1.col_count, drp0.status, drp0.col_count,
        bad_drop.status, ren_dup.status, upd.status, fr_gi(upd.dtypes, 0, -1), bad_add.status,
        fr_gi(p_last, 0, -1), fr_gi(p_last, 1, -1), fr_gi(p_last, 2, -1), fr_gi(p_last, 3, -1),
        fr_gi(p_first, 0, -1), fr_gi(p_first, 1, -1), fr_gi(p_first, 2, -1), fr_gi(p_first, 3, -1),
        ded.len, fr_gi(ded, 0, -1), fr_gi(ded, 1, -1), fr_gi(ded, 2, -1),
        fr_gi(top2, 0, -1), fr_gi(top2, 1, -1), bad_vc,
    ]
}

main() -> int = col_self_check() + fr_self_check();
"#
    );
    let mut h = JitHarness::compile("r9_df_col_frame_oracle.zed", &src)?;

    // 1. Kleene 3-valued logic oracle across all 9 (AND, OR) pairs + 3 NOT cases (0=false, 1=true, 2=null).
    let kleene_got = h.ints("harness_col_kleene", &[])?;
    let kleene_exp = vec![
        0, 0, 0, 1, 0, 2, 0, 1, 1, 1, 2, 1, 0, 2, 2, 1, 2, 2, 1, 0, 2,
    ];
    assert_eq!(kleene_got, kleene_exp, "Kleene truth table mismatch");

    let casts = h.ints("harness_col_casts_and_nulls", &[])?;
    assert_eq!(casts, vec![0, -2, -2, 0, -2, 0, 1, 1, 3, 2, 3]);

    let st = h.floats("harness_col_stats", &[])?;
    let xs = [10.0_f64, 20.0, 30.0, 40.0, 50.0];
    let mean = xs.iter().sum::<f64>() / xs.len() as f64;
    let var = xs.iter().map(|v| (v - mean).powi(2)).sum::<f64>() / (xs.len() - 1) as f64;
    let exp = [
        3.0,
        150.0,
        mean,
        var,
        var.sqrt(),
        10.0,
        50.0,
        30.0,
        14.0,
        20.0,
        30.0,
        40.0,
        1.0,
    ];
    assert_eq!(st.len(), exp.len());
    for (idx, (&g, &e)) in st.iter().zip(exp.iter()).enumerate() {
        assert_close(&format!("col_stats[{idx}]"), g, e, 1e-9);
    }

    let fr = h.ints("harness_frame_ops", &[])?;
    assert_eq!(
        fr,
        vec![
            0, 1, -1, 2, 1, 0, 0, -3, -2, 0, 5, -1, 3, 1, 0, 2, 2, 3, 1, 0, 3, 0, 1, 3, 1, 3, 0
        ]
    );
    Ok(())
}

#[test]
fn r9_dataframe_groupby_joins_and_concat_vs_rust_oracle() -> TestRes {
    let src = format!(
        "{}\n\n{}",
        strip_main(&read_zed_file("zed/lib/dataframe/groupby_join.zed")?),
        r#"
harness_groupby_ints() -> Vec(int) {
    // Rows with multi-key (k1, k2), null keys (excluded), and null values (excluded from aggs).
    local k1: Vec(int) = [2, 1, 1, 9, 2, 1, 1];
    local k2: Vec(int) = [0, 1, 1, 0, 0, 2, 1];
    local kv: Vec(int) = [1, 1, 1, 0, 1, 1, 1];
    local fv: Vec(f64) = [10.0, 20.0, 40.0, 999.0, 30.0, 7.0, 20.0];
    local vv: Vec(int) = [1, 1, 1, 1, 1, 1, 1];
    local g = gj_groupby_agg(k1, k2, kv, fv, vv);
    local out = loop i {
        initial o: Vec(int) = [g.status, g.n_groups];
        while i < g.n_groups;
        o' = o.push(gj_gi(g.g_k1, i, 0)).push(gj_gi(g.g_k2, i, 0)).push(gj_gi(g.g_count, i, 0)).push(gj_gi(g.g_nunique, i, 0));
    }.o;
    out
}

harness_groupby_floats() -> Vec(f64) {
    local k1: Vec(int) = [2, 1, 1, 9, 2, 1, 1];
    local k2: Vec(int) = [0, 1, 1, 0, 0, 2, 1];
    local kv: Vec(int) = [1, 1, 1, 0, 1, 1, 1];
    local fv: Vec(f64) = [10.0, 20.0, 40.0, 999.0, 30.0, 7.0, 20.0];
    local vv: Vec(int) = [1, 1, 1, 1, 1, 1, 1];
    local g = gj_groupby_agg(k1, k2, kv, fv, vv);
    loop i {
        initial o: Vec(f64) = [];
        while i < g.n_groups;
        o' = o.push(gj_gf(g.g_sum, i, 0.0))
            .push(gj_gf(g.g_mean, i, 0.0))
            .push(gj_gf(g.g_min, i, 0.0))
            .push(gj_gf(g.g_max, i, 0.0))
            .push(gj_gf(g.g_var, i, 0.0))
            .push(gj_gf(g.g_std, i, 0.0))
            .push(gj_gf(g.g_median, i, 0.0))
            .push(gj_gf(g.g_first, i, 0.0))
            .push(gj_gf(g.g_last, i, 0.0));
    }.o
}

harness_join_mode(mode: int) -> Vec(int) {
    // Left:  [(1,0)@0, (2,0)@1, (2,0)@2, NULL@3]
    // Right: [(2,0)@0, (2,0)@1, (3,0)@2, NULL@3]  -> SQL/pandas NULL != NULL!
    local j = gj_merge([1, 2, 2, 2], [0, 0, 0, 0], [1, 1, 1, 0], [2, 2, 3, 2], [0, 0, 0, 0], [1, 1, 1, 0], mode);
    loop i {
        initial o: Vec(int) = [j.status, j.len];
        while i < j.len;
        o' = o.push(gj_gi(j.left_idx, i, -9)).push(gj_gi(j.right_idx, i, -9));
    }.o
}

harness_concat_checks() -> Vec(int) {
    local vo = gj_concat_schema([10, 20], [0, 1], 3, [20, 30], [1, 2], 4, 0, true);
    local vi = gj_concat_schema([10, 20], [0, 1], 3, [20, 30], [1, 2], 4, 0, false);
    local v_bad = gj_concat_schema([10, 20], [0, 1], 3, [20, 30], [3, 2], 4, 0, true);
    local v_dup_r = gj_concat_schema([10, 20], [0, 1], 3, [30, 30], [1, 1], 4, 0, true);
    local v_dup_l = gj_concat_schema([10, 10], [0, 1], 3, [20, 30], [1, 2], 4, 0, true);
    local h_ok = gj_concat_schema([10, 20], [0, 1], 5, [30], [2], 5, 1, true);
    local h_dup_r = gj_concat_schema([10, 20], [0, 1], 5, [20], [1], 5, 1, true);
    local h_dup_l = gj_concat_schema([10, 10], [0, 1], 5, [30], [2], 5, 1, true);
    local h_rows = gj_concat_schema([10], [0], 5, [30], [2], 4, 1, true);
    local g_inf = gj_groupby_agg([1, 1], [0, 0], [1, 1], [1.0 / 0.0, 1.0], [1, 1]);
    local gs = gj_gf(g_inf.g_sum, 0, 0.0);
    local inf_ok = if gs > 0.0 && (gs - gs) != 0.0 { 1 } else { 0 };
    [vo.status, vo.out_rows, vo.out_cols, vi.status, vi.out_cols, v_bad.status, v_dup_r.status, v_dup_l.status, h_ok.status, h_ok.out_cols, h_dup_r.status, h_dup_l.status, h_rows.status, inf_ok]
}

main() -> int = gj_self_check();
"#
    );
    let mut h = JitHarness::compile("r9_df_gj_oracle.zed", &src)?;

    let mut oracle_groups: BTreeMap<(i64, i64), Vec<f64>> = BTreeMap::new();
    for (k, v) in [
        (Some((2, 0)), 10.0_f64),
        (Some((1, 1)), 20.0),
        (Some((1, 1)), 40.0),
        (None, 999.0),
        (Some((2, 0)), 30.0),
        (Some((1, 2)), 7.0),
        (Some((1, 1)), 20.0),
    ] {
        if let Some(key) = k {
            oracle_groups.entry(key).or_default().push(v);
        }
    }
    let got_i = h.ints("harness_groupby_ints", &[])?;
    let got_f = h.floats("harness_groupby_floats", &[])?;
    assert_eq!(got_i[0], 0);
    assert_eq!(got_i[1] as usize, oracle_groups.len());
    for (g_idx, (&(k1, k2), vs)) in oracle_groups.iter().enumerate() {
        let off_i = 2 + g_idx * 4;
        assert_eq!(got_i[off_i], k1);
        assert_eq!(got_i[off_i + 1], k2);
        assert_eq!(got_i[off_i + 2] as usize, vs.len());
        let mut sorted = vs.clone();
        sorted.sort_by(f64::total_cmp);
        let mut nunique = 0i64;
        for j in 0..sorted.len() {
            if j == 0 || sorted[j] != sorted[j - 1] {
                nunique += 1;
            }
        }
        assert_eq!(got_i[off_i + 3], nunique);

        let sum: f64 = vs.iter().sum();
        let mean = sum / vs.len() as f64;
        let var = if vs.len() > 1 {
            vs.iter().map(|v| (v - mean).powi(2)).sum::<f64>() / (vs.len() - 1) as f64
        } else {
            0.0
        };
        let med = if sorted.len() % 2 == 1 {
            sorted[sorted.len() / 2]
        } else {
            0.5 * (sorted[sorted.len() / 2 - 1] + sorted[sorted.len() / 2])
        };
        let exp = [
            sum,
            mean,
            sorted[0],
            sorted[sorted.len() - 1],
            var,
            var.sqrt(),
            med,
            vs[0],
            vs[vs.len() - 1],
        ];
        for (m, &e) in exp.iter().enumerate() {
            assert_close(&format!("gb[{g_idx}][{m}]"), got_f[g_idx * 9 + m], e, 1e-9);
        }
    }

    // 2. Cross-verify all 6 relational join modes (`NULL != NULL`) against Rust oracle.
    let left_keys = [Some(1i64), Some(2), Some(2), None];
    let right_keys = [Some(2i64), Some(2), Some(3), None];
    for mode in 0..=5_i64 {
        let got = h.ints("harness_join_mode", &[OwnedWord::int(mode)])?;
        assert_eq!(got[0], 0, "join mode {mode} failed");
        let mut got_pairs: Vec<(i64, i64)> = (0..got[1] as usize)
            .map(|i| (got[2 + i * 2], got[2 + i * 2 + 1]))
            .collect();
        got_pairs.sort_unstable();

        let mut exp_pairs: Vec<(i64, i64)> = Vec::new();
        for (li, lk) in left_keys.iter().enumerate() {
            let mut matched = false;
            if let Some(lkv) = lk {
                for (ri, rk) in right_keys.iter().enumerate() {
                    if *rk == Some(*lkv) {
                        matched = true;
                        if matches!(mode, 0..=3) {
                            exp_pairs.push((li as i64, ri as i64));
                        }
                    }
                }
            }
            if matched && mode == 4 {
                exp_pairs.push((li as i64, -1));
            }
            if !matched && matches!(mode, 1 | 3 | 5) {
                exp_pairs.push((li as i64, -1));
            }
        }
        if matches!(mode, 2 | 3) {
            for (ri, rk) in right_keys.iter().enumerate() {
                let matched = rk.is_some_and(|rkv| left_keys.contains(&Some(rkv)));
                if !matched {
                    exp_pairs.push((-1, ri as i64));
                }
            }
        }
        exp_pairs.sort_unstable();
        assert_eq!(got_pairs, exp_pairs, "join mode {mode} mismatch");
    }

    let cc = h.ints("harness_concat_checks", &[])?;
    assert_eq!(cc, vec![0, 7, 3, 0, 1, -3, -2, -2, 0, 3, -2, -2, -1, 1]);
    Ok(())
}

#[test]
fn r9_dataframe_windows_and_reshaping_vs_rust_oracle() -> TestRes {
    let src = format!(
        "{}\n\n{}",
        strip_main(&read_zed_file("zed/lib/dataframe/window_reshape.zed")?),
        r#"
harness_rolling_f(w: int) -> Vec(f64) {
    // Includes negatives, plateaus, interior nulls, and an all-null 3-wide region at indices 5..7.
    local fv: Vec(f64) = [3.0, -2.0, 5.0, 0.0, 4.0, 0.0, 0.0, 0.0, 7.0, 1.0];
    local vv: Vec(int) = [1, 1, 1, 0, 1, 0, 0, 0, 1, 1];
    local rs = wr_rolling_sum_mean_std(fv, vv, w);
    local rm = wr_rolling_minmax_deque(fv, vv, w);
    loop i {
        initial o: Vec(f64) = [];
        while i < fv.len;
        o' = o.push(wr_gf(rs.sum, i, 0.0))
            .push(wr_gf(rs.mean, i, 0.0))
            .push(wr_gf(rs.std, i, 0.0))
            .push(wr_gf(rm.min_v, i, 0.0))
            .push(wr_gf(rm.max_v, i, 0.0));
    }.o
}

harness_rolling_v(w: int) -> Vec(int) {
    local fv: Vec(f64) = [3.0, -2.0, 5.0, 0.0, 4.0, 0.0, 0.0, 0.0, 7.0, 1.0];
    local vv: Vec(int) = [1, 1, 1, 0, 1, 0, 0, 0, 1, 1];
    local rs = wr_rolling_sum_mean_std(fv, vv, w);
    local rm = wr_rolling_minmax_deque(fv, vv, w);
    local bad0 = wr_rolling_sum_mean_std(fv, vv, 0);
    local badn = wr_rolling_minmax_deque(fv, vv, -3);
    local out = loop i {
        initial o: Vec(int) = [rs.status, rm.status, bad0.status, badn.status];
        while i < fv.len;
        o' = o.push(wr_gi(rs.valid, i, -1)).push(wr_gi(rm.valid, i, -1));
    }.o;
    out
}

harness_series_transforms() -> Vec(f64) {
    local fv: Vec(f64) = [2.0, 0.0, 4.0, 8.0];
    local vv: Vec(int) = [1, 1, 1, 1];
    local ew = wr_ewm_mean(fv, vv, 0.5);
    local sh_p = wr_shift(fv, vv, 1);
    local sh_n = wr_shift(fv, vv, -1);
    local df = wr_diff(fv, vv, 1);
    local pc = wr_pct_change(fv, vv, 1);
    local cs = wr_cumscan(fv, vv, 0);
    local cp = wr_cumscan([2.0, 3.0, 4.0, 5.0], vv, 1);
    local cn = wr_cumscan([4.0, 2.0, 5.0, 1.0], vv, 2);
    local cx = wr_cumscan([4.0, 2.0, 5.0, 1.0], vv, 3);
    [
        wr_gf(ew.fv, 3, 0.0), wr_gf(sh_p.fv, 2, 0.0), wr_gf(sh_n.fv, 1, 0.0),
        wr_gf(df.fv, 3, 0.0), wr_gf(pc.fv, 3, 0.0), wr_int_to_f64(wr_gi(pc.valid, 2, -1)),
        wr_gf(cs.fv, 3, 0.0), wr_gf(cp.fv, 3, 0.0), wr_gf(cn.fv, 3, 0.0), wr_gf(cx.fv, 3, 0.0),
    ]
}

harness_pivot_melt_explode() -> Vec(int) {
    local pv_m = wr_pivot_table([10, 10, 20, 20], [1, 2, 1, 1], [4.0, 6.0, 10.0, 20.0], [1, 1, 1, 1], 1);
    local ml = wr_melt([100, 200], [1.0, 2.0, 3.0, 4.0], 2);
    local ex = wr_explode([7, 8, 9], [0, 2, 2, 3], [11, 12, 13]);
    local ex_oob = wr_explode([7], [0, 100], [11]);
    local ex_dec = wr_explode([7, 8], [0, 5, 2], [1, 2, 3, 4, 5]);
    local nan_v = 0.0 / 0.0;
    local sh_nan = wr_shift([nan_v, 2.0], [1, 1], 1);
    local df_nan = wr_diff([nan_v, 2.0], [1, 1], 1);
    local pc_nan = wr_pct_change([nan_v, 2.0], [1, 1], 1);
    local pv_nan = wr_pivot_table([1, 1], [1, 1], [nan_v, 5.0], [1, 1], 0);
    [
        pv_m.status, pv_m.n_rows, pv_m.n_cols,
        wr_gi(pv_m.cell_valid, 2, 0), wr_gi(pv_m.cell_valid, 3, 1),
        wr_gi(pv_m.keypath_rows, 2, 0), wr_gi(pv_m.keypath_cols, 2, 0),
        ml.status, ml.len, wr_gi(ml.id_vals, 2, 0), wr_gi(ml.var_cols, 2, -1),
        ex.status, ex.len, wr_gi(ex.row_ids, 2, 0), wr_gi(ex.valid, 2, 1), wr_gi(ex.elem_vals, 3, 0),
        ex_oob.status, ex_dec.status, wr_gi(sh_nan.valid, 1, 1), wr_gi(df_nan.valid, 1, 1), wr_gi(pc_nan.valid, 1, 1),
        if wr_gf(pv_nan.cells, 0, 0.0) == 5.0 { 1 } else { 0 },
    ]
}

harness_swag_cancellation() -> Vec(f64) {
    // 1e17 leaves the window -> Chan two-stack SWAG preserves exact sum/mean/std!
    local rs = wr_rolling_sum_mean_std([100000000000000000.0, 1.0, 2.0, 3.0], [1, 1, 1, 1], 2);
    [wr_gf(rs.sum, 2, 0.0), wr_gf(rs.mean, 2, 0.0), wr_gf(rs.std, 2, 0.0), wr_gf(rs.sum, 3, 0.0), wr_gf(rs.mean, 3, 0.0), wr_gf(rs.std, 3, 0.0)]
}

main() -> int = wr_self_check();
"#
    );
    let mut h = JitHarness::compile("r9_df_wr_oracle.zed", &src)?;

    // 1. Cross-verify sliding rolling(W=3) and rolling(W=5) against exact Rust window oracle!
    let series: [Option<f64>; 10] = [
        Some(3.0),
        Some(-2.0),
        Some(5.0),
        None,
        Some(4.0),
        None,
        None,
        None,
        Some(7.0),
        Some(1.0),
    ];
    for w in [3usize, 5usize, 1_000_000_000usize] {
        let got_f = h.floats("harness_rolling_f", &[OwnedWord::int(w as i64)])?;
        let got_v = h.ints("harness_rolling_v", &[OwnedWord::int(w as i64)])?;
        assert_eq!(&got_v[0..4], &[0, 0, -1, -1]);
        for i in 0..series.len() {
            let win: Vec<f64> = if i + 1 >= w {
                series[(i + 1 - w)..=i].iter().flatten().copied().collect()
            } else {
                Vec::new()
            };
            let exp_valid = i64::from(!win.is_empty());
            assert_eq!(got_v[4 + i * 2], exp_valid, "w={w} rs.valid[{i}]");
            assert_eq!(got_v[4 + i * 2 + 1], exp_valid, "w={w} rm.valid[{i}]");
            if !win.is_empty() {
                let s: f64 = win.iter().sum();
                let m = s / win.len() as f64;
                let sd = if win.len() > 1 {
                    (win.iter().map(|x| (x - m).powi(2)).sum::<f64>() / (win.len() - 1) as f64)
                        .sqrt()
                } else {
                    0.0
                };
                let mn = win.iter().copied().fold(f64::INFINITY, f64::min);
                let mx = win.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                assert_close(&format!("w={w} sum[{i}]"), got_f[i * 5], s, 1e-9);
                assert_close(&format!("w={w} mean[{i}]"), got_f[i * 5 + 1], m, 1e-9);
                assert_close(&format!("w={w} std[{i}]"), got_f[i * 5 + 2], sd, 1e-9);
                assert_close(&format!("w={w} min[{i}]"), got_f[i * 5 + 3], mn, 1e-9);
                assert_close(&format!("w={w} max[{i}]"), got_f[i * 5 + 4], mx, 1e-9);
            }
        }
    }

    // 2. EWM, shift (+/-), diff, pct_change (div-by-zero -> null!), cum* prefix scans.
    let tr = h.floats("harness_series_transforms", &[])?;
    let exp_ewm = 0.5 * 8.0 + 0.5 * (0.5 * 4.0 + 0.5 * (0.5 * 0.0 + 0.5 * 2.0));
    let exp_tr = [exp_ewm, 0.0, 4.0, 4.0, 1.0, 0.0, 14.0, 120.0, 1.0, 5.0];
    for (idx, (&g, &e)) in tr.iter().zip(exp_tr.iter()).enumerate() {
        assert_close(&format!("series_transform[{idx}]"), g, e, 1e-9);
    }

    let pm = h.ints("harness_pivot_melt_explode", &[])?;
    assert_eq!(
        pm,
        vec![
            0, 2, 2, 1, 0, 20, 1, 0, 4, 100, 1, 0, 4, 8, 0, 13, -1, -1, 0, 0, 0, 1
        ]
    );
    let sw = h.floats("harness_swag_cancellation", &[])?;
    let s2 = 0.5_f64.sqrt();
    for (i, (&g, &e)) in sw
        .iter()
        .zip([3.0, 1.5, s2, 5.0, 2.5, s2].iter())
        .enumerate()
    {
        assert_close(&format!("swag_cancel[{i}]"), g, e, 1e-12);
    }
    Ok(())
}

#[test]
fn r9_dataframe_io_codecs_and_matrix_ols_vs_rust_oracle() -> TestRes {
    let json5_arr_bytes = bytes_lit(
        "\u{FEFF}// hdr\r\n[\r\n  /* r0 */ { \"a:b,c}d\": 1e3, 'e\\'f:g': 1.5e-2, _c2: +5.e-1, },\r  { _c2: Infinity, \"a:b,c}d\": 0x10, 'e\\'f:g': .5e2, },\r\n]\n",
    );
    let json5_ndj_bytes = bytes_lit(
        "\u{FEFF}// ndj\r\n{ \"a:b,c}d\": 2E+4, $c1: 5.e-1, }\r\n/* mid */\r\n{ $c1: null, \"a:b,c}d\": -0x10, }\r",
    );
    let bom_crlf_tsv = bytes_lit("\u{FEFF}\n\na\tb\r\n1e3\t2.5e-1\r-16\t\r\n");
    let bad_inf_json = bytes_lit("[{ a: Infantry }]");
    let bad_inf2_json = bytes_lit("[{ a: +I123456y }]");
    let bad_key1_json = bytes_lit("[{ : 1 }]");
    let bad_key2_ndj = bytes_lit("{ 123!@#: 1 }\n");
    let bad_inf_csv = bytes_lit("a\nInf9999y\n");
    let esc_key_json = bytes_lit("[{\"a\\nb\": 1, \"anb\": 2}, {\"anb\": 20, \"a\\nb\": 10}]");
    let src = format!(
        "{}\n\n{}\n\nharness_postel_json5_f() -> Vec(f64) {{\n\
         local j5 = df_read_json([{json5_arr_bytes}], 3);\n\
         local n5 = df_read_ndjson([{json5_ndj_bytes}], 2);\n\
         local tv = iot_read_delim([{bom_crlf_tsv}], 9, true);\n\
         local ek = df_read_json([{esc_key_json}], 2);\n\
         [df_gf(j5.fv, 0, 0.0), df_gf(j5.fv, 1, 0.0), df_gf(j5.fv, 2, 0.0), df_gf(j5.fv, 3, 0.0), df_gf(j5.fv, 4, 0.0), \
          df_gf(n5.fv, 0, 0.0), df_gf(n5.fv, 1, 0.0), df_gf(n5.fv, 2, 0.0), \
          iot_gf(tv.fv, 0, 0.0), iot_gf(tv.fv, 1, 0.0), iot_gf(tv.fv, 2, 0.0), df_gf(ek.fv, 2, 0.0), df_gf(ek.fv, 3, 0.0)]\n\
         }}\n\
         harness_postel_json5_meta() -> Vec(int) {{\n\
         local j5 = df_read_json([{json5_arr_bytes}], 3);\n\
         local n5 = df_read_ndjson([{json5_ndj_bytes}], 2);\n\
         local tv = iot_read_delim([{bom_crlf_tsv}], 9, true);\n\
         local ek = df_read_json([{esc_key_json}], 2);\n\
         local bad_cmt = df_read_json([91, 47, 42, 123, 97, 58, 49, 125, 93], 1);\n\
         local bi1 = df_read_json([{bad_inf_json}], 1); local bi2 = df_read_json([{bad_inf2_json}], 1);\n\
         local bk1 = df_read_json([{bad_key1_json}], 1); local bk2 = df_read_ndjson([{bad_key2_ndj}], 1);\n\
         local bi3 = iot_read_delim([{bad_inf_csv}], 44, true);\n\
         [j5.status, j5.n_rows, df_gi(j5.valid, 5, 1), n5.status, n5.n_rows, df_gi(n5.valid, 3, 1), tv.status, tv.n_rows, iot_gi(tv.valid, 3, 1), bad_cmt.status, bi1.status, bi2.status, bk1.status, bk2.status, bi3.status, ek.status]\n\
         }}\n\
         harness_strict_json_emit() -> Vec(int) = df_write_json_i(2, 2, [16, 5, -16, 0], [1, 1, 1, 0]);\n\
         harness_strict_ndjson_emit() -> Vec(int) = df_write_ndjson_i(2, 2, [16, 5, -16, 0], [1, 1, 1, 0]);\n\
         harness_strict_tsv_emit() -> Vec(int) = iot_to_delim_i(2, 2, [16, 5, -16, 0], [1, 1, 1, 0], 9, true);\n\n{}",
        strip_main(&read_zed_file("zed/lib/dataframe.zed")?),
        strip_main(&read_zed_file("zed/lib/dataframe/io_tensor.zed")?),
        r#"
harness_io_codecs() -> Vec(int) {
    // CSV with header, quoted number, null, NaN; ragged row rejected (-2).
    // "a,b\n\"12.5\",null\n-3.25,NaN\n"
    local csv_ok = iot_read_delim([97, 44, 98, 10, 34, 49, 50, 46, 53, 34, 44, 110, 117, 108, 108, 10, 45, 51, 46, 50, 53, 44, 78, 97, 78, 10], 44, true);
    // Ragged row: "a,b\n1,2,3\n"
    local csv_rag = iot_read_delim([97, 44, 98, 10, 49, 44, 50, 44, 51, 10], 44, true);
    // TSV round-trip.
    local tsv_b = iot_to_delim_i(2, 2, [-10, 25, 0, 40], [1, 1, 0, 1], 9, true);
    local tsv_t = iot_read_delim(tsv_b, 9, true);
    // NDJSON round-trip & malformed rejection.
    local ndj_b = df_write_ndjson_i(2, 2, [7, 0, -4, 9], [1, 0, 1, 1]);
    local ndj_t = df_read_ndjson(ndj_b, 2);
    local ndj_bad = df_read_ndjson([123, 34, 99, 48, 34, 58, 49, 125, 10], 2);
    // Lossless 64-bit ZDF1 wire round-trip (including extreme signed 64-bit ints!) & 1-bit flip rejection.
    local extreme: Vec(int) = [-9223372036854775807, 9223372036854775807, -5000000000, 0];
    local wire = iot_to_columnar_wire(2, 2, [0, 0], extreme, [1, 1, 1, 0]);
    local tw = iot_read_columnar_wire(wire);
    local flipped = wire.set(16, bitXor(iot_gi(wire, 16, 0), 1)) else #outOfBounds -> wire;
    local tw_bad = iot_read_columnar_wire(flipped);
    // Tagged row-table fail-closed checks (dtype conflict, str tag 4, bad bool 2, >53-bit int, NaN float -> valid=0).
    local tg_ok = iot_import_tagged_table([2, 3, 0, 3], [5, 0, 0, 0], [0.0, 2.5, 0.0, 0.0 / 0.0], 2, 2);
    local tg_bad = iot_import_tagged_table([2, 3, 3, 3], [5, 0, 0, 0], [0.0, 2.5, 1.0, 4.5], 2, 2);
    local tg_str = iot_import_tagged_table([4], [0], [0.0], 1, 1);
    local tg_bool = iot_import_tagged_table([1], [2], [0.0], 1, 1);
    local tg_big = iot_import_tagged_table([2], [9007199254740993], [0.0], 1, 1);
    // ZDF1 wire adversarial checks: u32 overflow header, out-of-range byte 256, invalid dtype 9.
    local w_ovf = iot_read_columnar_wire([90, 68, 70, 49, 1, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0]);
    local w_byte = iot_read_columnar_wire(wire.set(13, 256) else #outOfBounds -> wire);
    local w_dt = iot_to_columnar_wire(1, 1, [9], [1], [1]);
    local plan_ok = df_validate_pipeline([1, 2, 3], [0, 1, 5], [10, 10, 10], DF_JOIN_OUTER(), 32, DF_FMT_COLUMNAR_WIRE());
    local plan_dup = df_validate_pipeline([1, 2, 1], [0, 1, 5], [10, 10, 10], DF_JOIN_OUTER(), 32, DF_FMT_COLUMNAR_WIRE());
    [
        csv_ok.status, csv_ok.n_rows, csv_ok.n_cols, iot_gi(csv_ok.valid, 0, 0), iot_gi(csv_ok.valid, 1, 1), iot_gi(csv_ok.valid, 3, 1),
        csv_rag.status, tsv_t.status, tsv_t.n_rows, ndj_t.status, ndj_bad.status,
        tw.status, if iot_gi(tw.iv, 0, 0) == -9223372036854775807 { 1 } else { 0 },
        if iot_gi(tw.iv, 1, 0) == 9223372036854775807 { 1 } else { 0 },
        if iot_gi(tw.iv, 2, 0) == -5000000000 { 1 } else { 0 },
        tw_bad.status, if df_wire_magic_ok(wire) { 1 } else { 0 },
        tg_ok.status, iot_gi(tg_ok.valid, 3, 1), tg_bad.status, tg_str.status, tg_bool.status, tg_big.status,
        w_ovf.status, w_byte.status, w_dt.len, plan_ok.status, plan_dup.status,
    ]
}

harness_matrix_and_ols() -> Vec(f64) {
    // 2x3 * 3x2 matmul + zscore + cov + corr + 3-feature OLS (`y = 1.5 + 2.0*x1 - 0.5*x2`).
    local a = iot_df_to_matrix([1.0, 2.0, 3.0, 4.0, 5.0, 6.0], [1, 1, 1, 1, 1, 1], 2, 3);
    local b = iot_df_to_matrix([7.0, 8.0, 9.0, 10.0, 11.0, 12.0], [1, 1, 1, 1, 1, 1], 3, 2);
    local mm = iot_matmul(a, b);
    local xm = iot_df_to_matrix(
        [1.0, 0.0, 1.0,  1.0, 1.0, 0.0,  1.0, 2.0, 1.0,  1.0, 3.0, 4.0,  1.0, 4.0, 2.0],
        [1, 1, 1,  1, 1, 1,  1, 1, 1,  1, 1, 1,  1, 1, 1],
        5, 3
    );
    local y: Vec(f64) = [1.0, 3.5, 5.0, 5.5, 8.5];
    local ols = iot_ols_fit(xm, y);
    local bad_m = iot_df_to_matrix([1.0, 0.0], [1, 0], 1, 2);
    local feat = iot_df_to_matrix([1.0, 2.0,  2.0, 5.0,  3.0, 4.0,  4.0, 9.0], [1, 1, 1, 1, 1, 1, 1, 1], 4, 2);
    local zs = iot_zscore(feat);
    local cv = iot_cov_or_corr(feat, false);
    local cr = iot_cov_or_corr(feat, true);
    local sing = iot_ols_fit(iot_df_to_matrix([1.0, 2.0, 2.0, 4.0, 3.0, 6.0], [1, 1, 1, 1, 1, 1], 3, 2), [1.0, 2.0, 3.0]);
    local y_nan = iot_ols_fit(xm, [1.0, 0.0 / 0.0, 5.0, 5.5, 8.5]);
    local y_inf = iot_ols_fit(xm, [1.0, 1.0 / 0.0, 5.0, 5.5, 8.5]);
    local c_ols = iot_ols_fit(iot_df_to_matrix([1.0, 2.0, 3.0], [1, 1, 1], 3, 1), [5.0, 5.0, 5.0]);
    [
        iot_gf(mm.data, 0, 0.0), iot_gf(mm.data, 1, 0.0), iot_gf(mm.data, 2, 0.0), iot_gf(mm.data, 3, 0.0),
        iot_gf(ols.beta, 0, 0.0), iot_gf(ols.beta, 1, 0.0), iot_gf(ols.beta, 2, 0.0), ols.r2,
        iot_int_to_f64(bad_m.status), iot_int_to_f64(sing.status), iot_int_to_f64(y_nan.status), iot_int_to_f64(y_inf.status), c_ols.r2,
        iot_gf(zs.data, 0, 0.0) + iot_gf(zs.data, 2, 0.0) + iot_gf(zs.data, 4, 0.0) + iot_gf(zs.data, 6, 0.0),
        iot_gf(cv.data, 0, 0.0), iot_gf(cv.data, 1, 0.0), iot_gf(cr.data, 0, 0.0), iot_gf(cr.data, 3, 0.0),
    ]
}

main() -> int = df_self_check() + iot_self_check();
"#
    );
    let mut h = JitHarness::compile("r9_df_iot_oracle.zed", &src)?;

    let io_got = h.ints("harness_io_codecs", &[])?;
    assert_eq!(
        io_got,
        vec![
            0, 2, 2, 1, 0, 0, -2, 0, 2, 0, -2, 0, 1, 1, 1, -1, 1, 0, 0, -2, -2, -2, -2, -1, -1, 0,
            0, -2
        ]
    );

    let mat_got = h.floats("harness_matrix_and_ols", &[])?;
    assert_eq!(mat_got.len(), 18);
    let exp = [
        58.0,
        64.0,
        139.0,
        154.0,
        1.5,
        2.0,
        -0.5,
        1.0,
        -1.0,
        -3.0,
        -3.0,
        -3.0,
        0.0,
        0.0,
        5.0 / 3.0,
        10.0 / 3.0,
        1.0,
        1.0,
    ];
    for (idx, (&g, &e)) in mat_got.iter().zip(exp.iter()).enumerate() {
        assert_close(&format!("matrix_ols[{idx}]"), g, e, 1e-9);
    }

    let p_meta = h.ints("harness_postel_json5_meta", &[])?;
    assert_eq!(
        p_meta,
        vec![0, 2, 0, 0, 2, 0, 0, 2, 0, -1, -1, -1, -1, -1, -2, 0]
    );
    let p_f = h.floats("harness_postel_json5_f", &[])?;
    for (i, (&g, &e)) in p_f
        .iter()
        .zip(
            [
                1000.0, 0.015, 0.5, 16.0, 50.0, 20000.0, 0.5, -16.0, 1000.0, 0.25, -16.0, 10.0,
                20.0,
            ]
            .iter(),
        )
        .enumerate()
    {
        assert_close(&format!("postel_json5[{i}]"), g, e, 1e-9);
    }
    let to_utf8 = |xs: Vec<i64>| -> Result<String, Box<dyn Error>> {
        let bs: Result<Vec<u8>, _> = xs.into_iter().map(u8::try_from).collect();
        Ok(String::from_utf8(bs?)?)
    };
    let strict_json = to_utf8(h.ints("harness_strict_json_emit", &[])?)?;
    assert_eq!(
        strict_json,
        "[{\"c0\":16,\"c1\":5},{\"c0\":-16,\"c1\":null}]\n"
    );
    assert!(
        !strict_json.contains('\r')
            && !strict_json.contains("/*")
            && !strict_json.contains("//")
            && !strict_json.contains(",}")
            && !strict_json.contains(",]")
    );
    let strict_ndj = to_utf8(h.ints("harness_strict_ndjson_emit", &[])?)?;
    assert_eq!(
        strict_ndj,
        "{\"c0\":16,\"c1\":5}\n{\"c0\":-16,\"c1\":null}\n"
    );
    let strict_tsv = to_utf8(h.ints("harness_strict_tsv_emit", &[])?)?;
    assert_eq!(strict_tsv, "c0\tc1\n16\t5\n-16\t\n");
    Ok(())
}
