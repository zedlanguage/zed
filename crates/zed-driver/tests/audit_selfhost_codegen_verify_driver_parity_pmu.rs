//! Pre-v0.0.1 pure-Zed selfhost closure audit for `zed/selfhost/{codegen,verify,driver}/**`:
//! - Full hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 `CanonFmt(DotAssign)` drift).
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0` under
//!   `ZED_RT_ASSERT_UNIQUE=1`) exercising `codegen`, `verify`, and `driver` selfhost modules.
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + all 3 negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = concat!(
    "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    "cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n",
);
const OWNED_SUBDIRS: &[&str] = &["codegen", "verify", "driver"];
const LINK_LIBS: &[&str] = &[
    "hash", "num", "span", "ds", "intern", "rt", "zir", "codegen", "verify", "driver",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_selfhost_cvd_{tag}_{}_{seq}",
            std::process::id()
        ));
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

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<Vec<_>, _>>()?;
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_selfhost_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in LINK_LIBS {
        copy_zed_tree(&selfhost.join(lib), &tmp.0.join(lib))?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit_fns(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let linked = link_selfhost_entry(tag, src)?;
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut fids = Vec::with_capacity(names.len());
    for &fn_name in names {
        let sym = unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        fids.push(
            jit.func_by_name(sym)
                .ok_or_else(|| format!("compiled missing `{fn_name}`"))?,
        );
    }
    Ok((jit, fids))
}

fn call_jit_i64(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) {
    let arg = OwnedWord::int(black_box(n));
    let out = jit.call_func_owned(fid, ctx, &[&arg]);
    assert!(out.is_ok(), "JIT call failed: {out:?}");
    if let Ok(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_w: f64,
    max_b: f64,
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
        rep.bytes_large,
    );
    assert_eq!(
        rep.metric,
        WorkMetric::RetiredInstructions,
        "{}: PMU required",
        rep.name
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= max_b, "{}: bytes {:.2}x > {max_b:.2}x", rep.name, br);
    }
    Ok(())
}

const PARITY_ENTRY_SRC: &str = r#"
import codegen.c_abi.target.{
  abi_standard_tag,
  align_up_checked,
  all_c_abi_targets,
  c_abi_target_name,
  c_abi_target_tag,
  endianness_tag,
  field_endian_tag,
  target_abi_spec,
};
import codegen.s1_core.str_util.{fmt_hex_u32, str_join};
import driver.s1_core.text.{str_repeat, xml_escape};
import verify.grade.{grade_cmp, grade_ge, grade_max, grade_min, grade_rank};

main() -> int {
  cg_ok = all_c_abi_targets().len == 8
    && c_abi_target_tag(#sysVAmd64) == 1
    && c_abi_target_tag(#aarch64Windows) == 8
    && c_abi_target_name(#wasm32) == "wasm32"
    && abi_standard_tag(#cpp11) == 2
    && endianness_tag(#big) == 2
    && field_endian_tag(#native) == 0
    && target_abi_spec(#win64).shadow_space_bytes == 32
    && match align_up_checked(13, 8) { #none -> false, v -> v == 16 };
  cg_str_ok = str_join(["a", "bb", "ccc"], ",") == "a,bb,ccc"
    && fmt_hex_u32(0x1A2B) == "0x00001a2b";
  vf_ok = grade_rank(#assumed) == 0
    && grade_rank(#axiom) == 3
    && grade_cmp(#proved, #checked) == 1
    && grade_ge(#axiom, #proved)
    && grade_min(#proved, #checked) == #checked
    && grade_max(#assumed, #proved) == #proved;
  dr_ok = str_repeat("xy", 4) == "xyxyxyxy"
    && xml_escape("a<b&c>d") == "a&lt;b&amp;c&gt;d";
  (if cg_ok then 1 else 0) + (if cg_str_ok then 2 else 0)
    + (if vf_ok then 4 else 0) + (if dr_ok then 8 else 0)
}
"#;

const PMU_ENTRY_SRC: &str = r#"
import codegen.c_abi.target.{abi_standard_tag, c_abi_target_tag, endianness_tag, field_endian_tag};
import codegen.s1_core.str_util.{str_join};
import driver.s1_core.text.{str_repeat};
import verify.grade.{grade_rank};

bench_cvd_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  t = c_abi_target_tag(if bitAnd(i, 1) == 0 then #sysVAmd64 else #aarch64Aapcs64);
  a = abi_standard_tag(#c11) + endianness_tag(#little) + field_endian_tag(#big);
  g = grade_rank(if bitAnd(i, 2) == 0 then #proved else #checked);
  acc' = acc + bitAnd(t + a + g + i, 255);
}.acc;

bench_codegen_str_join_linear(n: int) -> int {
  parts: [Utf8String] = for i in 0..<n { if bitAnd(i, 1) == 0 then "aa" else "bbb" };
  str_join(parts, ",").byte_len
}

bench_driver_str_repeat_linear(n: int) -> int = str_repeat("abcd", n).byte_len;

main() -> int = bench_cvd_zero_alloc(8);
"#;

#[test]
fn selfhost_cvd_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    for sub in OWNED_SUBDIRS {
        collect_zed_files(&root.join("zed/selfhost").join(sub), &mut files)?;
    }
    assert!(
        files.len() >= 1100,
        "expected >= 1100 selfhost files across codegen/verify/driver, found {}",
        files.len()
    );
    let (mut over_500, mut over_110, mut stale_filter, mut fmt_drift) = (0, 0, 0, 0);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        assert!(!text.trim().is_empty(), "empty file: {}", rel.display());
        let lines: Vec<&str> = text.lines().collect();
        if lines.len() > 500 {
            over_500 += 1;
        }
        for (idx, line) in lines.iter().enumerate() {
            if line.chars().count() > 110 {
                over_110 += 1;
            }
            if line.contains(".filter(") {
                stale_filter += 1;
            }
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
                "{}:{idx}",
                rel.display()
            );
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "{}:{idx}",
                rel.display()
            );
        }
        if format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?.formatted
            != text
        {
            fmt_drift += 1;
        }
    }
    assert_eq!((over_500, over_110, stale_filter, fmt_drift), (0, 0, 0, 0));
    eprintln!(
        "[cvd_hygiene] {} files verified across codegen/verify/driver: 0 issues",
        files.len()
    );
    Ok(())
}

#[test]
fn selfhost_cvd_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("cvd_4way", PARITY_ENTRY_SRC)?;
    let mut unit = compile_source_with_mode(
        "cvd_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("cvd_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(outs.iter().all(|o| *o == "int:15"), "mismatch: {outs:?}");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after main()");

    let tmp = TempDirGuard::new("cvd_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("cvd_aot"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "unexpected RPATH");
    eprintln!(
        "[4way+elf] selfhost_cvd: canonical={} stripped={} B, live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_cvd_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "cvd_pmu",
        PMU_ENTRY_SRC,
        &[
            "bench_cvd_zero_alloc",
            "bench_codegen_str_join_linear",
            "bench_driver_str_repeat_linear",
        ],
    )?;
    let r_zero = check_scaling(
        "cvd_zero_alloc",
        500,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            call_jit_i64(&jit, fids[0], &mut ctx.borrow_mut(), *n);
        },
    )?;
    assert_pmu_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let r_join = zed_benchkit::check_scaling_fresh(
        "codegen_str_join_linear",
        256,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            call_jit_i64(&jit, fids[1], &mut ctx.borrow_mut(), n);
        },
    )?;
    assert_pmu_report(
        &r_join,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    let r_rep = check_scaling_allocating(
        "driver_str_repeat_linear",
        256,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            call_jit_i64(&jit, fids[2], &mut ctx.borrow_mut(), *n);
        },
    )?;
    assert_pmu_report(
        &r_rep,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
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

    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_lcg",
        256,
        3,
        |n| n as u64,
        |&seed| {
            let mut x = seed.wrapping_add(1);
            for _ in 0..512 {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            let _ = black_box(x);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(r_join.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
