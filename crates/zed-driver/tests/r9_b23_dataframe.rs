//! PB23 W7 `#1077` regressions for `dataframe.zed` and `dataframe/*.zed`:
//! - `P1-7`: wide-span merge-sort groupby (`[3e9, 1e9, 2e9, 1e9]`), 10,000-row xorshift
//!   sort/groupby/join oracle vs Rust `BTreeMap`/`sort_by_key`, and source assertion that
//!   `pass < 30` does not appear in any dataframe file;
//! - `NEW-P1-3`: RFC 8259 §4 key-name binding in `df_read_json` & `df_read_ndjson`
//!   (reordered keys, duplicate keys, missing keys, unknown keys);
//! - `NEW-P1-4`: exact IEEE-754 `f64` bit patterns (`0.3`, `0.1`, `9007199254740993`, `1e23`,
//!   `2.2250738585072011e-308`) in BOTH `dataframe.zed` & `dataframe/io_tensor.zed`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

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

struct JitLib {
    jit: JitModule,
    interner: Interner,
}

impl JitLib {
    fn compile(tag: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let mut unit =
            compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{tag}:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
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
            interner: unit.interner,
        })
    }

    fn call(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        Ok(self.jit.call_by_name_owned(sym, ctx, args)?)
    }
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

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let xs: Vec<i64> = bs.iter().map(|&b| i64::from(b)).collect();
    alloc_ints(ctx, &xs)
}

fn take_ints(ctx: &mut RtContext, w: OwnedWord) -> Result<Vec<i64>, Box<dyn Error>> {
    let items = match ctx.heap.inspect_obj_tag(w.as_ref(&ctx.heap)?)? {
        ObjTag::Array => ctx.heap.inspect_array_items(w.as_ref(&ctx.heap)?)?,
        ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
            ctx.heap.inspect_pvec_items(w.as_ref(&ctx.heap)?)?
        }
        ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(w.as_ref(&ctx.heap)?)?,
        other => return Err(format!("expected list, got {other:?}").into()),
    };
    let res: Result<Vec<i64>, Box<dyn Error>> = items
        .into_iter()
        .map(|it| it.as_int().ok_or_else(|| "non-int".into()))
        .collect();
    ctx.heap.release(w)?;
    res
}

fn take_f64s(ctx: &mut RtContext, w: OwnedWord) -> Result<Vec<f64>, Box<dyn Error>> {
    let items = match ctx.heap.inspect_obj_tag(w.as_ref(&ctx.heap)?)? {
        ObjTag::Array => ctx.heap.inspect_array_items(w.as_ref(&ctx.heap)?)?,
        ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
            ctx.heap.inspect_pvec_items(w.as_ref(&ctx.heap)?)?
        }
        ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(w.as_ref(&ctx.heap)?)?,
        other => return Err(format!("expected list, got {other:?}").into()),
    };
    let res: Result<Vec<f64>, Box<dyn Error>> = items
        .into_iter()
        .map(|it| it.as_f64().ok_or_else(|| "non-f64".into()))
        .collect();
    ctx.heap.release(w)?;
    res
}

fn verify_10k_wide_span_oracle(lib: &JitLib, ctx: &mut RtContext) -> TestRes {
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut keys = Vec::with_capacity(10_000);
    for _ in 0..10_000 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        keys.push((state & ((1u64 << 40) - 1)) as i64);
    }
    let mut rust_counts: BTreeMap<i64, i64> = BTreeMap::new();
    for &k in &keys {
        *rust_counts.entry(k).or_insert(0) += 1;
    }
    let mut rust_perm: Vec<i64> = (0..keys.len() as i64).collect();
    rust_perm.sort_by_key(|&i| (keys[i as usize], i));

    let wk = alloc_ints(ctx, &keys)?;
    let r_perm = lib.call(ctx, "run_sort_wide", &[&wk])?;
    let got_perm = take_ints(ctx, r_perm)?;
    assert_eq!(
        got_perm, rust_perm,
        "10k wide-span sort_values oracle mismatch"
    );

    let r_gb = lib.call(ctx, "run_gb_wide", &[&wk])?;
    let got_gb = take_ints(ctx, r_gb)?;
    assert_eq!(got_gb[0], 0);
    assert_eq!(got_gb[1] as usize, rust_counts.len());
    for (idx, (&ek, &ec)) in rust_counts.iter().enumerate() {
        assert_eq!(got_gb[2 + idx * 2], ek);
        assert_eq!(got_gb[2 + idx * 2 + 1], ec);
    }

    let rkeys: Vec<i64> = keys.iter().step_by(4).copied().collect();
    let expected_join_len: i64 = rkeys
        .iter()
        .map(|k| rust_counts.get(k).copied().unwrap_or(0))
        .sum();
    let wrk = alloc_ints(ctx, &rkeys)?;
    let r_join = lib.call(ctx, "run_join_wide", &[&wk, &wrk])?;
    let got_join = take_ints(ctx, r_join)?;
    ctx.heap.release(wk)?;
    ctx.heap.release(wrk)?;
    assert_eq!(got_join, vec![0, expected_join_len]);
    Ok(())
}

#[test]
fn p1_7_wide_span_merge_path_10k_oracle_and_no_pass_30_cap() -> TestRes {
    for rel in [
        "dataframe.zed",
        "dataframe/column.zed",
        "dataframe/frame.zed",
        "dataframe/groupby_join.zed",
        "dataframe/window_reshape.zed",
    ] {
        let src = load_zed_lib(rel)?;
        assert!(
            !src.contains("pass < 30"),
            "{rel} still contains `pass < 30`"
        );
    }
    let driver = format!(
        "{}\n{}\n{}",
        strip_main(&load_zed_lib("dataframe/groupby_join.zed")?),
        strip_main(&load_zed_lib("dataframe/frame.zed")?),
        r#"
run_gb_wide(k1: Vec(int)) -> Vec(int) = {
    n = k1.len;
    zs = loop i { initial .o: Vec(int) = []; while i < n; o' = o.push(0); }.o;
    ones = loop i { initial .o: Vec(int) = []; while i < n; o' = o.push(1); }.o;
    fs = loop i { initial .o: Vec(f64) = []; while i < n; o' = o.push(1.0); }.o;
    g = gj_groupby_agg(k1, zs, ones, fs, ones);
    loop i { initial .o: Vec(int) = [g.status, g.n_groups]; while i < g.n_groups; o' = o.push(g.g_k1[i] else #outOfBounds -> -1).push(g.g_count[i] else #outOfBounds -> -1); }.o
};
run_sort_wide(k1: Vec(int)) -> Vec(int) = {
    n = k1.len;
    zs = loop i { initial .o: Vec(int) = []; while i < n; o' = o.push(0); }.o;
    ones = loop i { initial .o: Vec(int) = []; while i < n; o' = o.push(1); }.o;
    fr_sort_values_2k(k1, ones, zs, ones, true, true, false)
};
run_join_wide(lk1: Vec(int), rk1: Vec(int)) -> Vec(int) = {
    nl = lk1.len; nr = rk1.len;
    lz = loop i { initial .o: Vec(int) = []; while i < nl; o' = o.push(0); }.o;
    lo = loop i { initial .o: Vec(int) = []; while i < nl; o' = o.push(1); }.o;
    rz = loop i { initial .o: Vec(int) = []; while i < nr; o' = o.push(0); }.o;
    ro = loop i { initial .o: Vec(int) = []; while i < nr; o' = o.push(1); }.o;
    j = gj_merge(lk1, lz, lo, rk1, rz, ro, GJ_JOIN_INNER());
    [j.status, j.len]
};
main() -> int = 0;
"#
    );
    let lib = JitLib::compile("p1_7_df.zed", &driver)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w4 = alloc_ints(
        &mut ctx,
        &[3_000_000_000, 1_000_000_000, 2_000_000_000, 1_000_000_000],
    )?;
    let r_g4 = lib.call(&mut ctx, "run_gb_wide", &[&w4])?;
    let g4 = take_ints(&mut ctx, r_g4)?;
    ctx.heap.release(w4)?;
    assert_eq!(
        g4,
        vec![0, 3, 1_000_000_000, 2, 2_000_000_000, 1, 3_000_000_000, 1]
    );
    verify_10k_wide_span_oracle(&lib, &mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn compile_df_io_driver() -> Result<JitLib, Box<dyn Error>> {
    let driver = format!(
        "{}\n{}\n{}",
        strip_main(&load_zed_lib("dataframe.zed")?),
        strip_main(&load_zed_lib("dataframe/io_tensor.zed")?),
        r#"
run_json_status(bs: Vec(int), cols: int) -> Vec(int) = { t = df_read_json(bs, cols); [t.status, t.n_rows, t.n_cols] };
run_json_fv(bs: Vec(int), cols: int) -> Vec(f64) = df_read_json(bs, cols).fv;
run_ndjson_status(bs: Vec(int), cols: int) -> Vec(int) = { t = df_read_ndjson(bs, cols); [t.status, t.n_rows, t.n_cols] };
run_ndjson_fv(bs: Vec(int), cols: int) -> Vec(f64) = df_read_ndjson(bs, cols).fv;
run_csv_fv(bs: Vec(int)) -> Vec(f64) = iot_read_delim(bs, 44, true).fv;
main() -> int = 0;
"#
    );
    JitLib::compile("new_p1_3_4_df.zed", &driver)
}

#[test]
fn new_p1_3_json_ndjson_key_binding() -> TestRes {
    let lib = compile_df_io_driver()?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (c1, c2) = (OwnedWord::int(1), OwnedWord::int(2));

    let w_re = alloc_bytes(&mut ctx, br#"[{"x":1,"y":2},{"y":3,"x":4}]"#)?;
    let r_js = lib.call(&mut ctx, "run_json_status", &[&w_re, &c2])?;
    assert_eq!(take_ints(&mut ctx, r_js)?, vec![0, 2, 2]);
    let r_jf = lib.call(&mut ctx, "run_json_fv", &[&w_re, &c2])?;
    assert_eq!(take_f64s(&mut ctx, r_jf)?, vec![1.0, 2.0, 4.0, 3.0]);
    ctx.heap.release(w_re)?;

    for (bad, cols) in [
        (&br#"[{"x":1},{"x":2,"x":3}]"#[..], &c1),
        (br#"[{"x":1,"y":2},{"x":3}]"#, &c2),
        (br#"[{"x":1},{"z":2}]"#, &c1),
    ] {
        let w = alloc_bytes(&mut ctx, bad)?;
        let r = lib.call(&mut ctx, "run_json_status", &[&w, cols])?;
        let st = take_ints(&mut ctx, r)?;
        ctx.heap.release(w)?;
        assert_ne!(st[0], 0);
    }

    let wn_re = alloc_bytes(&mut ctx, b"{\"x\":1,\"y\":2}\n{\"y\":3,\"x\":4}\n")?;
    let r_ns = lib.call(&mut ctx, "run_ndjson_status", &[&wn_re, &c2])?;
    assert_eq!(take_ints(&mut ctx, r_ns)?, vec![0, 2, 2]);
    let r_nf = lib.call(&mut ctx, "run_ndjson_fv", &[&wn_re, &c2])?;
    assert_eq!(take_f64s(&mut ctx, r_nf)?, vec![1.0, 2.0, 4.0, 3.0]);
    ctx.heap.release(wn_re)?;
    for (bad, cols) in [
        (&b"{\"x\":1}\n{\"x\":2,\"x\":3}\n"[..], &c1),
        (b"{\"x\":1,\"y\":2}\n{\"x\":3}\n", &c2),
        (b"{\"x\":1}\n{\"z\":2}\n", &c1),
    ] {
        let w = alloc_bytes(&mut ctx, bad)?;
        let r = lib.call(&mut ctx, "run_ndjson_status", &[&w, cols])?;
        let st = take_ints(&mut ctx, r)?;
        ctx.heap.release(w)?;
        assert_ne!(st[0], 0);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn new_p1_4_exact_f64_bit_patterns() -> TestRes {
    let lib = compile_df_io_driver()?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let c1 = OwnedWord::int(1);
    let cases: [(&str, u64); 5] = [
        ("0.3", 0x3FD3_3333_3333_3333),
        ("0.1", 0x3FB9_9999_9999_999A),
        ("9007199254740993", 0x4340_0000_0000_0000),
        ("1e23", 0x44B5_2D02_C7E1_4AF6),
        ("2.2250738585072011e-308", 0x000F_FFFF_FFFF_FFFF),
    ];
    for (lit, want_bits) in cases {
        let wj = alloc_bytes(&mut ctx, format!("[{{\"v\":{lit}}}]").as_bytes())?;
        let r_jv = lib.call(&mut ctx, "run_json_fv", &[&wj, &c1])?;
        let jv = take_f64s(&mut ctx, r_jv)?;
        ctx.heap.release(wj)?;
        assert_eq!(jv.len(), 1);
        assert_eq!(
            jv[0].to_bits(),
            want_bits,
            "JSON `{lit}` bits 0x{:016X} != 0x{want_bits:016X}",
            jv[0].to_bits()
        );

        let wc = alloc_bytes(&mut ctx, format!("v\n{lit}\n").as_bytes())?;
        let r_cv = lib.call(&mut ctx, "run_csv_fv", &[&wc])?;
        let cv = take_f64s(&mut ctx, r_cv)?;
        ctx.heap.release(wc)?;
        assert_eq!(cv.len(), 1);
        assert_eq!(
            cv[0].to_bits(),
            want_bits,
            "CSV `{lit}` bits 0x{:016X} != 0x{want_bits:016X}",
            cv[0].to_bits()
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
