//! Pre-v0.0.1 pure-Zed selfhost closure audit for `zed/selfhost/zir/` Part A (`a*..p*`):
//! - Full Part A hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 `CanonFmt(DotAssign)` drift).
//! - 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0` under
//!   `ZED_RT_ASSERT_UNIQUE=1`) across `memory_plan`, `ir_ops`, `interval_set`, `ddg_rank`,
//!   `keypath`/`keypath_ops`, `par_bool`, `patch_lower.types`, `ml_kernel`, and `codec_text_lit`.
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + negative controls.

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
const EXCLUDED_PART_B: &[&str] = &[
    "rc_",
    "rec",
    "remap",
    "reuse_loop",
    "scan",
    "share",
    "stream_ir",
    "tests",
    "theta",
    "tree_shake",
    "type_test",
    "validate",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_zir_a_{tag}_{}_{seq}", std::process::id()));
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

fn collect_part_a_files(dir: &Path, is_root: bool, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<Vec<_>, _>>()?;
    entries.sort();
    for p in entries {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if is_root && EXCLUDED_PART_B.iter().any(|pref| name.starts_with(pref)) {
            continue;
        }
        if p.is_dir() {
            collect_part_a_files(&p, false, out)?;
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
    for lib in ["hash", "num", "span", "ds", "intern", "zir"] {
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
import intern.interner.{interner_intern, interner_new};
import zir.codec_text_lit.{format_zir_type};
import zir.ddg_rank.{ddg_edge_rank_tag, version_rank_new, version_rank_strictly_precedes};
import zir.facts.{ZirType};
import zir.interval_set_ops.{normalize_zir_intervals, zir_interval_new};
import zir.ir_ops.{id_span_in_bounds, id_span_new, prim_arity_matches, prim_op_arity};
import zir.keypath.{KeyStep, keypath_from_steps};
import zir.keypath_ops.{keypath_show};
import zir.memory_plan.{static_card_is_known_shared, static_card_is_unique, static_card_join};
import zir.ml_kernel.{
  quant_codec_extract, quant_format_all, quant_format_canonical_codec, quant_format_code_bits,
};
import zir.par_bool.{
  par_bool_absorbing_bool, par_bool_as_str, par_bool_from_tag, par_bool_from_text, par_bool_to_tag,
};

main() -> int {
  mp_ok = static_card_is_unique(#unique)
    && static_card_is_known_shared(static_card_join(#scalar, #knownShared));
  ir_ok = id_span_in_bounds(id_span_new(2, 4), 6) && prim_arity_matches(prim_op_arity(#add), 2);
  iv1 = match zir_interval_new(10, 20) { #none -> zir_interval_new(0, 0), v -> v };
  iv_ok = match iv1 {
    #none -> false,
    iv -> normalize_zir_intervals([iv, iv]).len == 1,
  };
  ddg_ok = version_rank_strictly_precedes(version_rank_new(1, 2), version_rank_new(1, 3))
    && ddg_edge_rank_tag(#tier1Static) >= 0;
  it0 = interner_new();
  (it1, f_sym) = interner_intern(it0, "x");
  kp_ok = keypath_show(keypath_from_steps([#rank(0), #field(f_sym)]), it1) == "/@0/.x";
  pb_tag = par_bool_to_tag(#or);
  pb_ok = par_bool_absorbing_bool(#or)
    && par_bool_from_tag(pb_tag) == #or
    && par_bool_from_text(par_bool_as_str(#and)) == #and;
  c4 = quant_format_canonical_codec(#i4);
  ml_ok = quant_format_all().len == 8
    && quant_format_code_bits(#i4) == 4
    && quant_codec_extract(c4, [0x0000_005A], 0) == 2;
  ty_ok = format_zir_type(#tuple([#int, #array(#bool)]), it1) == "(tuple int (array bool))";
  (if mp_ok then 1 else 0) + (if ir_ok then 2 else 0) + (if iv_ok then 4 else 0)
    + (if ddg_ok then 8 else 0) + (if kp_ok then 16 else 0) + (if pb_ok then 32 else 0)
    + (if ml_ok then 64 else 0) + (if ty_ok then 128 else 0)
}
"#;

const PMU_ENTRY_SRC: &str = r#"
import intern.interner.{interner_intern, interner_new};
import zir.codec_text_lit.{format_zir_type};
import zir.ddg_rank.{version_rank_new, version_rank_strictly_precedes};
import zir.facts.{ZirType};
import zir.ir_ops.{prim_arity_expected_count, prim_op_arity};
import zir.keypath.{KeyStep, keypath_from_steps};
import zir.keypath_ops.{keypath_show};
import zir.memory_plan.{static_card_join, static_card_tag};
import zir.ml_kernel.{quant_format_code_bits};
import zir.par_bool.{par_bool_to_tag};

bench_part_a_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  c = static_card_tag(static_card_join(#scalar, #knownShared));
  a = prim_arity_expected_count(prim_op_arity(#add));
  d = if version_rank_strictly_precedes(version_rank_new(i, 1), version_rank_new(i, 2)) then 1 else 0;
  p = par_bool_to_tag(#or);
  q = quant_format_code_bits(#i4);
  acc' = acc + bitAnd(c + a + d + p + q + i, 255);
}.acc;

bench_keypath_show_linear(n: int) -> int {
  it0 = interner_new();
  (it1, f_sym) = interner_intern(it0, "k");
  steps: [KeyStep] = for i in 0..<n {
    if bitAnd(i, 1) == 0 then #rank(1000 + bitAnd(i, 63)) else #field(f_sym)
  };
  keypath_show(keypath_from_steps(steps), it1).byte_len
}

bench_format_zir_type_linear(n: int) -> int {
  it0 = interner_new();
  elems: [ZirType] = for i in 0..<n { if bitAnd(i, 1) == 0 then #int else #bool };
  format_zir_type(#tuple(elems), it0).byte_len
}

main() -> int = bench_part_a_zero_alloc(8);
"#;

#[test]
fn selfhost_zir_part_a_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    collect_part_a_files(&root.join("zed/selfhost/zir"), true, &mut files)?;
    assert!(
        files.len() >= 300,
        "found only {} Part A files",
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
        "[zir_part_a_hygiene] {} files verified: 0 issues",
        files.len()
    );
    Ok(())
}

#[test]
fn selfhost_zir_part_a_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("zir_part_a_4way", PARITY_ENTRY_SRC)?;
    let mut unit = compile_source_with_mode(
        "zir_part_a_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("zir_part_a_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(outs.iter().all(|o| *o == "int:255"), "mismatch: {outs:?}");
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

    let tmp = TempDirGuard::new("zir_part_a_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("zir_part_a_aot"));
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
        "[4way+elf] selfhost_zir_part_a: canonical={} stripped={} B, live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_zir_part_a_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "zir_part_a_pmu",
        PMU_ENTRY_SRC,
        &[
            "bench_part_a_zero_alloc",
            "bench_keypath_show_linear",
            "bench_format_zir_type_linear",
        ],
    )?;
    let r_zero = check_scaling(
        "zir_part_a_zero_alloc",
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

    let r_kp = check_scaling_allocating(
        "zir_part_a_keypath_show_linear",
        256,
        3,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            call_jit_i64(&jit, fids[1], &mut ctx.borrow_mut(), *n);
        },
    )?;
    assert_pmu_report(
        &r_kp,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    let r_ty = check_scaling_allocating(
        "zir_part_a_format_zir_type_linear",
        1024,
        3,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            call_jit_i64(&jit, fids[2], &mut ctx.borrow_mut(), *n);
        },
    )?;
    assert_pmu_report(
        &r_ty,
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
    assert!(r_kp.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
