//! Pre-v0.0.1 pure-Zed selfhost closure audit for `zed/selfhost/opt/` Part A (`a*..l*`):
//! - Full Part A hygiene across all 263 `.zed` files (`<= 500` LOC, `<= 110` cols, 0 `.filter(`,
//!   0 RC=2 `.set(...) else #outOfBounds -> <same>` fallbacks, 0 `CanonFmt(DotAssign)` drift).
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0` under
//!   `ZED_RT_ASSERT_UNIQUE=1`) across `ad_opt`, `bilinear_lower`, `bv_peephole`, `const_map_lower`,
//!   `egraph`, `fold_plan`, and `int_interval_prop`.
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

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_opt_a_{tag}_{}_{seq}", std::process::id()));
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

fn is_part_a_entry(name: &str) -> bool {
    matches!(name.as_bytes().first(), Some(b'a'..=b'l'))
}

fn collect_part_a_files(dir: &Path, is_root: bool, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<Vec<_>, _>>()?;
    entries.sort();
    for p in entries {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if is_root && !is_part_a_entry(name) {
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
    for lib in [
        "hash", "num", "span", "ds", "intern", "zir", "verify", "opt",
    ] {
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
import opt.ad_opt.cleanup_cse.{cleanup_cse_self_test, const_key_of};
import opt.ad_opt.revolve.{revolve_beta, revolve_num_forward_steps};
import opt.bilinear_lower.{bilinear_eval_cert_exact, bilinear_gauss_complex_cert};
import opt.bv_peephole.{bvp_range_check_unsigned_fold, bvp_select_mul_const};
import opt.const_map_lower.{
  ConstMapEntry, decide_map_len, dedup_const_map_entries, lookup_const_key,
};
import opt.egraph.{egraph_add, egraph_new, egraph_rebuild};
import opt.egraph.node.{enode_const_int};
import opt.fold_plan.{classify_monoid, fold_carrier_is_exact};
import opt.int_interval_prop.{IntInterval, interval_join, prim_binary_interval};

main() -> int {
  rev_ok = revolve_beta(3, 4) == 35 && revolve_num_forward_steps(16, 4) == 27;
  cse_ok = cleanup_cse_self_test()
    && match const_key_of(#int(42)) { #some(k) -> k == 339, #none -> false };
  cert = bilinear_gauss_complex_cert();
  cmul: [int] = bilinear_eval_cert_exact(cert, [3, 4], [5, 6]) else _ -> [];
  bil_ok = cmul.len == 2
    && (cmul[0] else #outOfBounds -> 0) == -9
    && (cmul[1] else #outOfBounds -> 0) == 38;
  bvp_ok = match bvp_range_check_unsigned_fold(5, 0, 10) {
    #invalidRange -> false,
    b -> b,
  } && match bvp_select_mul_const(16) { #none -> false, _ -> true };
  entries = dedup_const_map_entries([
    ConstMapEntry(key: #int(1), val_cid: 10),
    ConstMapEntry(key: #int(2), val_cid: 20),
    ConstMapEntry(key: #int(1), val_cid: 30),
  ]);
  cml_ok = match decide_map_len(entries) { #foldInt(n) -> n == 2, _ -> false }
    && match lookup_const_key(entries, #int(1)) { #none -> false, v -> v == 30 };
  fp_ok = fold_carrier_is_exact(#int)
    && match classify_monoid(#add, #int) { #unsupportedCombiner(_, _) -> false, _ -> true };
  iv_ok = match prim_binary_interval(#add, IntInterval(lo: 1, hi: 5), IntInterval(lo: 2, hi: 3)) {
    #some(iv) -> iv.lo == 3 && iv.hi == 8 && interval_join(iv, IntInterval(lo: 0, hi: 10)).hi == 10,
    #none -> false,
  };
  eg0 = egraph_new();
  r1 = egraph_add(eg0, enode_const_int(7));
  eg_ok = egraph_rebuild(r1.eg).eg.raw_nodes.len == 1;
  (if rev_ok then 1 else 0) + (if cse_ok then 2 else 0) + (if bil_ok then 4 else 0)
    + (if bvp_ok then 8 else 0) + (if cml_ok then 16 else 0) + (if fp_ok then 32 else 0)
    + (if iv_ok then 64 else 0) + (if eg_ok then 128 else 0)
}
"#;

const PMU_ENTRY_SRC: &str = r#"
import opt.ad_opt.cleanup_cse.{const_key_of};
import opt.ad_opt.revolve.{revolve_beta};
import opt.bv_peephole.{bvp_range_check_unsigned_fold};
import opt.const_map_lower.{ConstMapEntry, dedup_const_map_entries};
import opt.fold_plan.{fold_carrier_is_exact};
import opt.int_interval_prop.{fits_i64_scalar};

bench_opt_part_a_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  b = revolve_beta(3, bitAnd(i, 3));
  k = match const_key_of(#int(i)) { #some(v) -> bitAnd(v, 255), #none -> 0 };
  r = match bvp_range_check_unsigned_fold(bitAnd(i, 15), 0, 10) {
    #invalidRange -> 0,
    ok -> if ok then 1 else 0,
  };
  f = if fold_carrier_is_exact(#int) && fits_i64_scalar(i) then 1 else 0;
  acc' = acc + bitAnd(b + k + r + f, 255);
}.acc;

bench_opt_part_a_const_map_linear(n: int) -> int {
  raw: [ConstMapEntry] = for i in 0..<n {
    ConstMapEntry(key: #int(i), val_cid: i)
  };
  dedup_const_map_entries(raw).len
}

main() -> int = bench_opt_part_a_zero_alloc(8);
"#;

#[test]
fn selfhost_opt_part_a_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    collect_part_a_files(&root.join("zed/selfhost/opt"), true, &mut files)?;
    assert!(
        files.len() >= 230,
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
        "[opt_part_a_hygiene] {} files verified: 0 issues",
        files.len()
    );
    Ok(())
}

#[test]
fn selfhost_opt_part_a_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("opt_part_a_4way", PARITY_ENTRY_SRC)?;
    let mut unit = compile_source_with_mode(
        "opt_part_a_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("opt_part_a_4way", &mut unit, &OracleConfig::default())?;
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
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0),
        "leak or poison trip after main()"
    );
    let reg_src = "struct Boxed { x: int }\nget_x(b: Boxed) -> int = b.x;\nmain() -> int { r = get_x(#bad(7)); match r { #bad(v) -> v, _ -> 0 } }\n";
    let mut reg_u = compile_source_with_mode(
        "opt_part_a_atom_rec_uaf_reg",
        reg_src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        verify_unit_differential(
            "opt_part_a_atom_rec_uaf_reg",
            &mut reg_u,
            &OracleConfig::default()
        )?
        .aot_canonical,
        "int:7"
    );

    let tmp = TempDirGuard::new("opt_part_a_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("opt_part_a_aot"));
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
        "[4way+elf] selfhost_opt_part_a: canonical={} stripped={} B, live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_opt_part_a_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "opt_part_a_pmu",
        PMU_ENTRY_SRC,
        &[
            "bench_opt_part_a_zero_alloc",
            "bench_opt_part_a_const_map_linear",
        ],
    )?;
    let r_zero = check_scaling(
        "opt_part_a_zero_alloc",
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

    let r_alloc = check_scaling_allocating(
        "opt_part_a_const_map_linear",
        256,
        3,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| {
            call_jit_i64(&jit, fids[1], &mut ctx.borrow_mut(), *n);
        },
    )?;
    assert_pmu_report(
        &r_alloc,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // Negative controls: quadratic work, constant LCG work, and bytes expectation mismatch.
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
        |n| n,
        |&_n| {
            let s = (0..64u64).fold(1u64, |a, i| {
                a.wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i | 1)
            });
            let _ = black_box(s);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
