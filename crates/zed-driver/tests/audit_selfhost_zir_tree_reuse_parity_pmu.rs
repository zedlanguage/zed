//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `debug_bytes == 0`, `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + fail-closed negative controls for the pure-Zed selfhost algebraic-union tree reuse
//! pairing and `#owned` parameter promotion mirror (`zed/selfhost/zir/**`).

#![forbid(unsafe_code)]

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
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = concat!(
    "version = \"0.1.0\";\n",
    "compiler = \"0.1.0\";\n",
    "cprefix = \"selfhost\";\n",
    "options = \"bootstrap, deterministic\";\n",
);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_selfhost_zir_tree_reuse_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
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
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
}

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let p = entry.path();
        let d = dst.join(entry.file_name());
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
    fs::write(tmp.path().join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in ["hash", "num", "span", "ds", "intern", "zir"] {
        copy_zed_tree(&selfhost.join(lib), &tmp.path().join(lib))?;
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg_cfg)?;
    if ws.has_errors() {
        let diags = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        return Err(diags.into());
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit_entries(
    tag: &str,
    entry_src: &str,
    fn_names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let linked = link_selfhost_entry(tag, entry_src)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode(tag, &linked, cfg, SyntaxMode::DotAssign)?;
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
    let mut fids = Vec::with_capacity(fn_names.len());
    for &fn_name in fn_names {
        let sym = unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}` in `{tag}`"))?;
        let fid = jit
            .func_by_name(sym)
            .ok_or_else(|| format!("compiled module missing `{fn_name}`"))?;
        fids.push(fid);
    }
    Ok((jit, fids))
}

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep
            .bytes_ratio
            .ok_or("MustAllocate report missing bytes_ratio")?;
        assert!(
            br <= max_bytes,
            "{}: bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

const PARITY_ENTRY_SRC: &str = r#"
import zir.rc_reuse_tests.{
  evict_for_infallible_call_preserves_zero_residual_shell,
  remove_indices_compacts_unsorted_and_duplicate_positions_in_one_pass,
  reuse_pool_skips_live_inputs_preserves_lifo_and_handles_stamp_wrap,
  single_tuple_algebraic_union_layout_and_mismatch_rejection,
  zero_mask_residual_is_childless_only_for_a_statically_unique_shell,
};

main() -> int {
  if !reuse_pool_skips_live_inputs_preserves_lifo_and_handles_stamp_wrap() { 1 }
  else if !remove_indices_compacts_unsorted_and_duplicate_positions_in_one_pass() { 2 }
  else if !zero_mask_residual_is_childless_only_for_a_statically_unique_shell() { 3 }
  else if !evict_for_infallible_call_preserves_zero_residual_shell() { 4 }
  else if !single_tuple_algebraic_union_layout_and_mismatch_rejection() { 5 }
  else { 42 }
}
"#;

const PMU_ENTRY_SRC: &str = r#"
import zir.rc_reuse.layout.{ReuseLayout, reuse_layout_is_compatible, reuse_layout_key};
import zir.rc_reuse.pool.{
  ReuseCandidate,
  reuse_pool_evict_for_infallible_call,
  reuse_pool_new,
  reuse_pool_push_with_shell,
  reuse_pool_take,
};

bench_layout_compat_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  l1: ReuseLayout = #tuple(3);
  l2: ReuseLayout = #array(3);
  ok = reuse_layout_is_compatible(l1, l2);
  acc' = acc + reuse_layout_key(l1) + (if ok { 1 } else { 0 });
}.acc;

bench_pool_evict_infallible_linear(n: int) -> int {
  p0 = loop i {
    initial .p = reuse_pool_new(n * 2 + 2);
    while i < n;
    cz = ReuseCandidate(from: i * 2, layout: #tuple(3), source: #entry(i * 2));
    cf = ReuseCandidate(from: i * 2 + 1, layout: #tuple(3), source: #entry(i * 2 + 1));
    p1 = reuse_pool_push_with_shell(p, cz, true, true);
    p' = reuse_pool_push_with_shell(p1, cf, true, false);
  }.p;
  p_ev = reuse_pool_evict_for_infallible_call(p0);
  loop i {
    initial .p = p_ev;
    initial .acc = 0;
    while i < n;
    (p_next, pick) = reuse_pool_take(p, #tuple(3), []);
    p' = p_next;
    acc' = acc + match pick { #some(c) -> c.from, #none -> -1 };
  }.acc
}

main() -> int = bench_layout_compat_zero_alloc(4) + bench_pool_evict_infallible_linear(4);
"#;

#[test]
fn selfhost_zir_tree_reuse_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("tree_reuse_4way", PARITY_ENTRY_SRC)?;
    let rep = verify_differential_with_mode(
        "selfhost_zir_tree_reuse",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(
        outs.iter().all(|o| *o == "int:42"),
        "4-way mismatch: {outs:?}"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode("zir_tree_elf", &linked, cfg, SyntaxMode::DotAssign)?;
    let tmp = TempDirGuard::new("zir_tree_aot")?;
    let exe_path = tmp.path().join("zir_tree_aot");
    let built = build_aot(&unit, &BuildConfig::new(&exe_path))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF retained debug bytes");
    assert!(
        extract_elf_rpaths(&elf)?.is_empty(),
        "stripped ELF contained RPATH/RUNPATH"
    );
    eprintln!(
        "[4way+elf] selfhost_zir_tree_reuse: canonical={} stripped={} B (< 1 MB), debug={} B, 0 syms",
        rep.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn selfhost_zir_tree_reuse_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_entries(
        "tree_reuse_pmu",
        PMU_ENTRY_SRC,
        &[
            "bench_layout_compat_zero_alloc",
            "bench_pool_evict_infallible_linear",
        ],
    )?;
    let (fid_zero, fid_pool) = (fids[0], fids[1]);

    // 1. Zero-alloc (0 B heap) ReuseLayout compatibility + key loop.
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let r_zero = check_scaling(
        "selfhost_zir_tree_reuse_layout_zero_alloc",
        500,
        5,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(black_box(n));
            let out = jit.call_func_owned(fid_zero, &mut ctx, &[&arg]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. Linear O(n) ReusePool zero-residual shell preservation + infallible-call eviction.
    let r_pool = check_scaling_allocating(
        "selfhost_zir_tree_reuse_pool_evict_linear",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut call_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let out = jit.call_func_owned(fid_pool, &mut call_ctx, &[&arg]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = call_ctx.heap.release(w);
            }
            assert_eq!(call_ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(
        &r_pool,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 3. Negative control #1: synthetic O(n^2) workload MUST fail closed.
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
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {neg_quad:?}"
    );

    // 4. Negative control #2 & #3: BytesExpectation direction checks.
    assert!(
        r_pool.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "MustAllocate workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err(),
        "ExpectZero workload unexpectedly passed MustAllocate"
    );
    Ok(())
}
