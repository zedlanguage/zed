//! Pre-retirement full closure audit for `zed/prelude/**` and `zed/lib/**`:
//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols/DWARF/RPATH,
//! `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x` scaling + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_prel_{tag}_{}_{id}", std::process::id()));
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
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
}

fn load_zed_workspace_no_main(rel: &str) -> Result<String, Box<dyn Error>> {
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&repo_root().join(rel), &pkg)?;
    assert!(
        !ws.has_errors(),
        "workspace errors in {rel}: {:?}",
        ws.diagnostics
    );
    let linked = link_workspace_to_source(&ws);
    let kept: Vec<&str> = linked
        .lines()
        .flat_map(|l| (!l.trim_start().starts_with("main() -> int =")).then_some(l))
        .collect();
    Ok(kept.join("\n") + "\n")
}

fn assert_4way_and_clean_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    for t in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(t, expected, "[{tag}] 4-way mismatch");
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
    assert!(
        extract_elf_rpaths(&elf)?.is_empty(),
        "[{tag}] RPATH present"
    );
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
            "compile failed for {label}: {:?}",
            unit.diagnostics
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
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(wexp)?;
    rep.assert_bytes(bexp)?;
    assert!(
        rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap,
        "{}: cap",
        rep.name
    );
    Ok(())
}

fn run_zero_pmu(
    u: &JitBench,
    spec: (&str, &str, usize),
    (wexp, cap): (WorkExpectation, f64),
    ctx: &mut RtContext,
) -> Result<ScalingReport, Box<dyn Error>> {
    let f = u.fid(spec.0)?;
    let rep = check_scaling(spec.1, spec.2, 5, |n| n as i64, |&n| u.call_n(f, ctx, n))?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_pmu(&rep, wexp, BytesExpectation::ExpectZero, cap)?;
    Ok(rep)
}

fn run_alloc_pmu(
    u: &JitBench,
    (mk_fn, run_fn, tag): (&str, &str, &str),
    n1: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let (f_mk, f_run) = (u.fid(mk_fn)?, u.fid(run_fn)?);
    let (mut c1, mut c8) = (
        RtContext::new(DEFAULT_STACK_LIMIT),
        RtContext::new(DEFAULT_STACK_LIMIT),
    );
    let (in1, in8) = (
        u.build(f_mk, &mut c1, n1 as i64)?,
        u.build(f_mk, &mut c8, (n1 * 8) as i64)?,
    );
    let rep = check_scaling_allocating(
        tag,
        n1,
        5,
        |n| n,
        |&n| {
            if n == n1 {
                u.call_w(f_run, &mut c1, &in1)
            } else {
                u.call_w(f_run, &mut c8, &in8)
            }
        },
    )?;
    c1.heap.release(in1)?;
    c8.heap.release(in8)?;
    assert_eq!(c1.heap.live_objects() + c8.heap.live_objects(), 0);
    assert_pmu(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )?;
    Ok(rep)
}

#[test]
fn test_01_four_way_prelude_closure_and_stripped_elf() -> TestRes {
    let mut src = fs::read_to_string(repo_root().join("zed/prelude/coll_search.zed"))?;
    src.push_str(
        r#"
main() -> int {
  core_ok = popcount(0xF0F0) == 8 && clz(1) == 63 && ctz(8) == 3 && ordering_to_int(compare(3, 5)) == -1;
  math_ok = gcd(1071, 462) == 21 && lcm(12, 18) == 36 && pow_int(3, 5) == 243;
  alg_ok = alg_eq(alg_mul(complex(1, 2), complex(3, -4)), complex(11, 2))
    && re(oct(7, [1, 2, 3, 4, 5, 6, 7])) == 7 && isqrt(144) == 12;
  chol_ok = match cholesky([[4.0, 2.0], [2.0, 5.0]]) {
    (#notPositiveDefinite | #dimensionMismatch) -> false,
    l -> match l[1] { #outOfBounds -> false, r -> fabs((r[1] else #outOfBounds -> 0.0) - 2.0) <= 1.0e-12 },
  };
  sol_ok = match solve([[1.0, 4.0], [3.0, 2.0]], [9.0, 7.0]) {
    (#singularMatrix | #dimensionMismatch) -> false,
    x -> fabs((x[0] else #outOfBounds -> 0.0) - 1.0) <= 1.0e-12
      && fabs((x[1] else #outOfBounds -> 0.0) - 2.0) <= 1.0e-12,
  };
  coll_ok = min_max_span([4, 1, 9, 2]) == 8 && find_or([3, 8, 11], v -> v > 5, -1) == 8
    && top_k_ints([5, 1, 9, 3], 2) == [9, 5];
  txt_ok = bytes_to_hex(Bytes(0, 15, 16, 171, 255)) == "000f10abff"
    && sanitize("<a href=\"x&y\">'é中🚀'</a>")
      == "&lt;a href=&quot;x&amp;y&quot;&gt;&#39;é中🚀&#39;&lt;/a&gt;"
    && int_to_dec(-9223372036854775808) == "-9223372036854775808";
  cod_ok = codec_class_rank(codec_class_meet(#canonicalCodec, #codec)) == 1
    && bin_u32(#little).steps.len() == 1 && lines().steps.len() == 1 && escaped().steps.len() == 1;
  if core_ok && math_ok && alg_ok && chol_ok && sol_ok && coll_ok && txt_ok && cod_ok then 909 else 0
}
"#,
    );
    assert_4way_and_clean_elf("prelude_full_closure", &src, "int:909")
}

#[test]
fn test_02_four_way_lib_math_codecs_collections_ml_sim_and_elf() -> TestRes {
    assert_4way_and_clean_elf(
        "lib_math",
        &fs::read_to_string(repo_root().join("zed/lib/math.zed"))?,
        "int:1111",
    )?;
    let pb = fs::read_to_string(repo_root().join("zed/lib/formats/protobuf_bytes.zed"))?;
    assert_4way_and_clean_elf("lib_protobuf_bytes", &pb, "int:42")?;

    let mut df_src = load_zed_workspace_no_main("zed/lib/dataframe.zed")?;
    df_src.push_str(concat!(
        "main() -> int {\n",
        "  p = df_validate_pipeline([1, 2], [0, 2], [4, 4], 0, 2, DF_FMT[#json]);\n",
        "  t = df_read_json([91, 123, 97, 58, 49, 125, 44, 123, 97, 58, 50, 125, 93], 1);\n",
        "  if p.status == 0 && t.status == 0 && t.n_rows == 2 then 202 else 0\n}\n",
    ));
    assert_4way_and_clean_elf("lib_dataframe", &df_src, "int:202")?;

    let mut llama_src = load_zed_workspace_no_main("zed/lib/ml/llama/model.zed")?;
    llama_src.push_str(concat!(
        "main() -> int {\n  m0 = make_toy_llama_model();\n",
        "  match llama_model_to_gguf(m0) {\n    (raw is Bytes) -> match llama_model_from_gguf(raw) {\n",
        "      (m1 is LlamaModel) -> if m1.layers.len == 2 && m1.tok_emb == m0.tok_emb then 303 else 0,\n",
        "      _ -> 0,\n    },\n    _ -> 0,\n  }\n}\n",
    ));
    assert_4way_and_clean_elf("lib_llama_gguf", &llama_src, "int:303")?;
    assert_4way_and_clean_elf(
        "lib_sim_wal",
        &load_zed_workspace_no_main("zed/lib/sim/sim_test.zed")?,
        "int:1111",
    )
}

#[test]
fn test_03_pmu_sublinear_o1_ologn_and_zero_alloc_linear() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut fmt_src = load_zed_workspace_no_main("zed/lib/formats.zed")?;
    fmt_src.push_str(
        r#"
mk_b(n: int) -> [int] = for i in 0..<n {
  if i < 4 then ([80, 65, 82, 49][i] else #outOfBounds -> 0) else 1
};
run_o1(b: [int]) -> int = loop i { initial .a = 0; while i < 256; a' = a + fmt_sniff_magic_o1(b); }.a;
"#,
    );
    let u_fmt = JitBench::compile("pmu_fmt_o1", &fmt_src)?;
    let (f_mk, f_o1) = (u_fmt.fid("mk_b")?, u_fmt.fid("run_o1")?);
    let (b1, b8) = (
        u_fmt.build(f_mk, &mut ctx, 64)?,
        u_fmt.build(f_mk, &mut ctx, 512)?,
    );
    let r_o1 = check_scaling(
        "formats_magic_o1",
        64,
        5,
        |n| n,
        |&n| u_fmt.call_w(f_o1, &mut ctx, if n == 64 { &b1 } else { &b8 }),
    )?;
    ctx.heap.release(b1)?;
    ctx.heap.release(b8)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;

    let mut mp_src = load_zed_workspace_no_main("zed/lib/math.zed")?;
    mp_src.push_str(concat!(
        "bench_logn(e: int) -> int = loop i { initial .a = 0; while i < 256;\n",
        "  a' = a + (mod_pow(3 + bitAnd(i, 7), e, 1000000007) else #invalidModulus -> 0); }.a;\n",
    ));
    let u_mp = JitBench::compile("pmu_math_logn", &mp_src)?;
    let sub2 = WorkExpectation::Sublinear { max_ratio: 2.0 };
    let _ = run_zero_pmu(
        &u_mp,
        ("bench_logn", "math_mod_pow_ologn", 1_048_576),
        (sub2, 2.0),
        &mut ctx,
    )?;

    let u_pre = JitBench::compile(
        "pmu_prelude_zero",
        concat!(
            "bench_pz(n: int) -> int = loop i { initial .a = 0; while i < n;\n",
            "  a' = a + popcount(i * 17 + 3) + clz(i + 1) + ctz(i + 1)\n",
            "    + codec_class_rank(#canonicalCodec); }.a;\n",
        ),
    )?;
    let lin = WorkExpectation::Linear { min_ratio: 4.0 };
    let r_pz = run_zero_pmu(
        &u_pre,
        ("bench_pz", "prelude_bitops_zero", 512),
        (lin, PREFERRED_RATIO),
        &mut ctx,
    )?;
    assert!(r_o1.assert_work(lin).is_err() && r_pz.assert_work(sub2).is_err());
    Ok(())
}

#[test]
fn test_04_pmu_allocating_prelude_text_wal_llama_and_negative_controls() -> TestRes {
    let u_txt = JitBench::compile(
        "pmu_prelude_text",
        r#"
mk_hex(n: int) -> Bytes = (for i in 0..<n { ascii_str(bitAnd(i * 37 + 11, 127)) }).concat("").bytes();
run_hex(bs: Bytes) -> int = bytes_to_hex(bs).byte_len;
mk_san(n: int) -> Utf8String = (for i in 0..<n {
  match i mod 4 { 0 -> "<a&b>", 1 -> "\"é中\"", 2 -> "'🚀'", _ -> "zedpl" }
}).concat("");
run_san(s: Utf8String) -> int = sanitize(s).byte_len;
"#,
    )?;
    let r_hex = run_alloc_pmu(&u_txt, ("mk_hex", "run_hex", "prelude_bytes_to_hex"), 20480)?;
    let _ = run_alloc_pmu(&u_txt, ("mk_san", "run_san", "prelude_sanitize_utf8"), 2048)?;

    let mut wal_src = load_zed_workspace_no_main("zed/lib/sim/wal_vfs.zed")?;
    wal_src.push_str(
        r#"
mk_wal(n: int) -> [int] = loop i {
  initial .v = wal_vfs_new();
  while i < n;
  st: WalStrength = if i mod 2 == 0 then #transactional else #idempotent;
  r = WalRecord(seq: i + 1, tx_id: i + 1, strength: st, is_commit: true, idem_key: [1], payload: [1, 2]);
  v' = wal_vfs_append(v, r);
}.v.pending;
run_wal(img: [int]) -> int = wal_recover(img).valid_bytes;
"#,
    );
    let u_wal = JitBench::compile("pmu_wal", &wal_src)?;
    let _ = run_alloc_pmu(&u_wal, ("mk_wal", "run_wal", "sim_wal_recover"), 1024)?;

    assert!(matches!(
        r_hex.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn test_05_pmu_llama_gguf_and_negative_controls() -> TestRes {
    let mut lm_src = load_zed_workspace_no_main("zed/lib/ml/llama/model.zed")?;
    lm_src.push_str(
        r#"
mk_lm(vs: int) -> LlamaModel {
  t = make_toy_llama_model();
  v = if vs < 2 then 2 else vs;
  emb = for i in 0..<(v * t.cfg.dim) { if (i mod 2) == 0 then 0.01 else -0.01 };
  t with { cfg = t.cfg with { vocab_size = v }, tok_emb = emb, lm_head = emb }
}
run_lm(m: LlamaModel) -> int = match llama_model_to_gguf(m) {
  (raw is Bytes) -> match llama_model_from_gguf(raw) { (m1 is LlamaModel) -> m1.cfg.vocab_size, _ -> 0 },
  _ -> 0,
};
"#,
    );
    let u_lm = JitBench::compile("pmu_llama", &lm_src)?;
    let _ = run_alloc_pmu(&u_lm, ("mk_lm", "run_lm", "llama_gguf_roundtrip"), 128)?;

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let zero_rep = check_scaling("neg_ctrl_zero_alloc", 64, 3, |n| n, |&n| black_box(n + 1))?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
