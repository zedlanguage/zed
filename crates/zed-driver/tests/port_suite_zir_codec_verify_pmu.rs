//! Pure-Zed ZIR Codec, Merkle Alpha-Hashing, Tree-Shaking & Tiny-TCB Certificate Verification
//! Port Harness (`zed/tests/port_rust_suites/zir_codec_verify/**`):
//! hygiene, `CanonFmt(DotAssign)` 0-drift, inline `test` blocks, 4-way `< 1 MB` stripped AOT ELF
//! parity, Rust oracle (`zed_zir` + `zed_verify`) agreement, and Core-0 PMU `1x -> 8x` scaling.

#![forbid(unsafe_code)]

mod zir_codec_verify_support;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_workspace_file, discover_zed_files, inspect_elf64,
    run_workspace_jit, verify_unit_differential,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zir_codec_verify_support::{build_rust_oracle, run_pmu_negative_controls};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_rust_suites/zir_codec_verify";
const SELFHOST_PKGS: [&str; 7] = ["verify", "zir", "span", "hash", "ds", "intern", "num"];
const BENCH_FILE: &str = "t05_pmu_scaling_kernels.zed";
const SUITE_CASES: &[(&str, &str, &str)] = &[
    (
        "t01_zir_codec_roundtrip.zed",
        "int:42",
        "test_text_roundtrip_canonical,test_binary_roundtrip_canonical,test_cross_codec_else_equivalence,test_binary_negative_controls,test_text_negative_controls",
    ),
    (
        "t02_merkle_alpha_hash.zed",
        "int:42",
        "test_alpha_invariance_rename_reorder_shift,test_structural_sensitivity,test_else_arms_alpha_invariance,test_func_and_region_digest_consistency",
    ),
    (
        "t03_tree_shake.zed",
        "int:42",
        "test_dead_pruning_and_idempotence,test_explicit_roots_matches_minimal_digest,test_mutual_recursion_scc_shake,test_tree_shake_oob_root_rejects",
    ),
    (
        "t04_tcb_cert_verify.zed",
        "int:42",
        "test_verify_cert_and_linear_roundtrip,test_cert_codec_and_chain_rejections,test_farkas_adversarial_rejections,test_map_fuse_tcb_rejections,test_memory_plan_and_rc_spec_rejections",
    ),
    (
        "t05_pmu_scaling_kernels.zed",
        "int:39",
        "test_pmu_kernels_smoke",
    ),
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn dot_pkg_cfg(level: MiddleEndLevel) -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        middle_end: level,
        ..Default::default()
    }
}
struct StagedSuite {
    root: PathBuf,
}

impl StagedSuite {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir_name = format!("zed-port-zv-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(dir_name);
        fs::create_dir_all(&root)?;
        let suite = repo_root().join(SUITE_REL);
        fs::copy(suite.join("zed.manifest"), root.join("zed.manifest"))?;
        let selfhost = repo_root().join("zed/selfhost");
        for pkg in SELFHOST_PKGS {
            copy_tree(&selfhost, &selfhost.join(pkg), &root)?;
        }
        copy_tree(&suite, &suite, &root)?;
        Ok(Self { root })
    }
}
impl Drop for StagedSuite {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_tree(base: &Path, dir: &Path, dst_root: &Path) -> TestRes {
    for src in discover_zed_files(dir)? {
        let dst = dst_root.join(src.strip_prefix(base)?);
        fs::create_dir_all(dst.parent().ok_or("missing parent")?)?;
        fs::copy(&src, &dst)?;
    }
    Ok(())
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    let lines: Vec<&str> = src.lines().collect();
    assert!(!src.is_empty() && lines.len() <= 500, "{}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let bad = line.chars().count() > 110
            || line.contains(".filter(")
            || line.contains(concat!("/", "home/"));
        assert!(!bad, "hygiene {}:{}", rel.display(), idx + 1);
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt: {e:?}", rel.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift in {}", rel.display());
    Ok(())
}

fn jit_cfg(unit: &CompiledUnit) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    }
}

fn audit_staged_4way_and_elf(staged: &StagedSuite, file: &str, want: &str) -> TestRes {
    let label = file.trim_end_matches(".zed");
    let ws = compile_workspace_file(
        &staged.root.join(file),
        dot_pkg_cfg(MiddleEndLevel::Release),
    )?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    let rep = verify_unit_differential(label, &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    for got in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(got, want, "{label}: 4-way mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let (elab, res) = (
        unit.elaborated().ok_or("no elab")?,
        unit.residual().ok_or("no res")?,
    );
    for (module, rc_plan) in [
        (&elab.module, &elab.rc_plan),
        (&res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(module, rc_plan, jit_cfg(&unit))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(format_word_canonical(&rt, out.as_ref(&rt.heap)?), want);
        rt.heap.release(out)?;
        assert_eq!(
            (rt.heap.unique_poison_trips(), rt.heap.live_objects()),
            (0, 0)
        );
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_name = format!("zed_port_zv_{label}_{}_{seq}.elf", std::process::id());
    let mut bcfg = BuildConfig::new(std::env::temp_dir().join(elf_name));
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty() && inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[4way+elf] {label}: canonical={} stripped={} B",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

fn bytes_lit(bs: &[u8]) -> String {
    let s = bs.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
    format!("[{s}]")
}

fn call_i64(jit: &JitModule, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
    let mut ans = 0_i64;
    if let Ok(out) = jit.call_by_name_owned(sym, rt, &[arg]) {
        ans = out
            .as_ref(&rt.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = rt.heap.release(out);
    }
    ans
}

fn compile_bench(staged: &StagedSuite) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let ws = compile_workspace_file(
        &staged.root.join(BENCH_FILE),
        dot_pkg_cfg(MiddleEndLevel::Off),
    )?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let unit = ws.compiled.ok_or("missing bench unit")?;
    let res = unit.residual().ok_or("missing bench residual")?;
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg(&unit))?;
    Ok((unit, jit))
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_w: f64, max_b: f64) {
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_w,
        "{}: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_b, "{}: bytes {:.2}x", rep.name, br);
    }
}

#[test]
fn test_01_hygiene_canon_fmt_and_pure_zed_test_blocks() -> TestRes {
    let root = repo_root();
    let dir = root.join(SUITE_REL);
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    let files = discover_zed_files(&dir)?;
    assert_eq!(files.len(), 7, "expected 7 .zed files");
    for path in &files {
        verify_file_hygiene(&root, path)?;
    }
    let staged = StagedSuite::new("hygiene")?;
    let mut total = 0usize;
    for &(file, want, fns) in SUITE_CASES {
        let cw = compile_workspace_file(&staged.root.join(file), dot_pkg_cfg(MiddleEndLevel::Off))?;
        assert!(
            !cw.has_errors(),
            "{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let warns = cw
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        assert_eq!(warns, 0, "{file}: warnings");
        let unit = cw.require_compiled()?;
        assert_eq!(unit.metrics().max_check_executions, 1);
        let elab = unit.elaborated().ok_or("no elab")?;
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, jit_cfg(unit))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        for fn_name in fns.split(',') {
            let sym = unit
                .interner
                .get(fn_name)
                .ok_or_else(|| format!("{file}: missing `{fn_name}`"))?;
            let out = jit.call_by_name_owned(sym, &mut rt, &[])?;
            assert_eq!(
                format_word_canonical(&rt, out.as_ref(&rt.heap)?),
                "bool:true",
                "{file}::{fn_name}"
            );
            rt.heap.release(out)?;
            total += 1;
        }
        let main_out = jit.call_entry_owned(&mut rt)?;
        assert_eq!(format_word_canonical(&rt, main_out.as_ref(&rt.heap)?), want);
        rt.heap.release(main_out)?;
        assert_eq!(
            (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
            (0, 0),
            "{file}: heap leak/poison"
        );
    }
    assert_eq!(total, 19, "expected 19 pure-Zed test cases");
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_poisoned_heap_oracle() -> TestRes {
    let staged = StagedSuite::new("fourway")?;
    let probe = staged.root.join("fourway_probe.zed");
    fs::write(
        &probe,
        concat!(
            "import hash.digest.{digest_eq, digest_zero};\n",
            "import intern.interner.{interner_intern, interner_new, interner_resolve};\n",
            "import span.types.{span_synthetic};\n",
            "import verify.map_fuse_check.{injectivity_tag, is_assoc_comm_op, is_idempotent_op, ",
            "law_allows_remove, law_requires_injectivity, law_tag, test_map_fuse_check, ",
            "verify_injectivity};\n",
            "main() -> int {\n",
            "  (it1, s1) = interner_intern(interner_new(), \"live_leaf\");\n",
            "  ok_sym = match interner_resolve(it1, s1) { #none -> false, v -> v == \"live_leaf\" };\n",
            "  ok_tcb = test_map_fuse_check() && law_requires_injectivity(#m2aInjectiveStream)\n",
            "    && law_allows_remove(#m3SetFusion) && verify_injectivity(#affineInt, 1)\n",
            "    && is_idempotent_op(#min) && is_assoc_comm_op(#add)\n",
            "    && law_tag(#m2cFusedPipeline) + injectivity_tag(#affineInt) > 0\n",
            "    && digest_eq(digest_zero(), digest_zero()) && span_synthetic().start.raw == 0;\n",
            "  if ok_sym && ok_tcb { 42 } else { 0 }\n}\n",
        ),
    )?;
    audit_staged_4way_and_elf(&staged, "fourway_probe.zed", "int:42")
}

#[test]
fn test_03_rust_oracle_agreement_zir_and_tcb_cert() -> TestRes {
    let (bin, dig, sdig, cert) = build_rust_oracle()?;
    let imports = concat!(
        "import intern.interner.{interner_new};\n",
        "import verify.cert_codec.{codec_encode_verify_cert, decode_verify_cert};\n",
        "import verify.cert_validate.{replay_linear_witnesses, validate_verify_cert};\n",
        "import zir.codec_bin.{decode_binary, encode_binary};\n",
        "import zir.hash.{alpha_hash_module};\n",
        "import zir.tree_shake.{tree_shake_module_with_interner, ts_roots_entry_and_exported};\n",
        "import zir_builders.{bytes_eq};\n",
    );
    let body = concat!(
        "  z_ok = match decode_binary(rz, interner_new()) { #err(_) -> false, (it1, m1) -> ",
        "match encode_binary(m1, it1) { #err(_) -> false, bs -> bytes_eq(bs, rz) } && ",
        "match alpha_hash_module(m1, it1) { #err(_) -> false, d -> bytes_eq(d.bytes, wd) } && ",
        "match tree_shake_module_with_interner(m1, ts_roots_entry_and_exported(), it1) { #err(_) -> false, ",
        "#ok((ms, st)) -> st.funcs_after == 2 && match alpha_hash_module(ms, it1) { #err(_) -> false, ds -> bytes_eq(ds.bytes, wsd) } } };\n",
        "  c_ok = match decode_verify_cert(rc) { #err(_) -> false, #ok(c1) -> bytes_eq(codec_encode_verify_cert(c1), rc) ",
        "&& match validate_verify_cert(c1) { #ok -> true, #err(_) -> false } ",
        "&& match replay_linear_witnesses(c1) { #ok(_) -> true, #err(_) -> false } };\n",
        "  if z_ok && c_ok { 42 } else { 0 }\n}\n",
    );
    let (rz, wd, wsd, rc) = (
        bytes_lit(&bin),
        bytes_lit(&dig),
        bytes_lit(&sdig),
        bytes_lit(&cert),
    );
    let src = format!(
        "{imports}main() -> int {{\n  rz = {rz}; wd = {wd}; wsd = {wsd}; rc = {rc};\n{body}"
    );
    let staged = StagedSuite::new("oracle")?;
    let probe = staged.root.join("oracle_probe.zed");
    fs::write(&probe, &src)?;
    let out = run_workspace_jit(
        &probe,
        dot_pkg_cfg(MiddleEndLevel::Off),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!((out.live_objects, out.surface.as_str()), (0, "42"));
    Ok(())
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let staged = StagedSuite::new("pmu")?;
    let (unit, jit) = compile_bench(&staged)?;
    let sym = |n: &str| unit.interner.get(n).ok_or_else(|| format!("missing `{n}`"));
    let rt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt.borrow_mut().heap.set_assert_unique_poison(true);
    let run_z = |name, f, n0| -> Result<ScalingReport, Box<dyn Error>> {
        let s = sym(f)?;
        Ok(check_scaling(
            name,
            n0,
            5,
            |n| OwnedWord::int(n as i64),
            |a| black_box(call_i64(&jit, s, &mut rt.borrow_mut(), a)),
        )?)
    };
    assert_pmu(
        &run_z("port_zv_tcb_o1", "bench_tcb_guards_o1", 512)?,
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    );
    let r_zl = run_z("port_zv_tcb_zlin", "bench_tcb_guards_zero_linear", 2_048)?;
    assert_pmu(&r_zl, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    assert_eq!(rt.borrow().heap.live_objects(), 0);
    assert_eq!(rt.borrow().heap.unique_poison_trips(), 0);

    for (fn_name, n_small) in [
        ("bench_zir_codec_bin_linear", 128),
        ("bench_zir_merkle_hash_linear", 128),
        ("bench_zir_tree_shake_linear", 128),
        ("bench_tcb_map_fuse_linear", 256),
    ] {
        let s = sym(fn_name)?;
        let setup = |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            c.heap.set_assert_unique_poison(true);
            (c, OwnedWord::int(n as i64))
        };
        let body = |(mut c, a): (RtContext, OwnedWord)| {
            let v = call_i64(&jit, s, &mut c, &a);
            debug_assert_eq!(
                (c.heap.live_objects(), c.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        };
        let rep = check_scaling_fresh(fn_name, n_small, 5, setup, body)?;
        assert_pmu(
            &rep,
            BytesExpectation::MustAllocate,
            HARD_LIMIT_RATIO,
            HARD_LIMIT_RATIO,
        );
    }
    run_pmu_negative_controls(&r_zl)
}
