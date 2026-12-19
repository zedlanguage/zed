//! Pre-v0.0.1 pure-Zed selfhost closure audit for `zed/selfhost/opt/` Part B (`m*..z*`):
//! - Full Part B hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 `CanonFmt(DotAssign)` drift,
//!   0 `RC=2` `.set`/`.pop` self-fallbacks).
//! - 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0` under
//!   `ZED_RT_ASSERT_UNIQUE=1`).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + all 3 fail-closed
//!   negative controls.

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
            std::env::temp_dir().join(format!("zed_opt_b_{tag}_{}_{seq}", std::process::id()));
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

fn collect_part_b_files(dir: &Path, is_root: bool, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<Vec<_>, _>>()?;
    entries.sort();
    for p in entries {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let in_scope = name
            .as_bytes()
            .first()
            .is_some_and(|b| matches!(b.to_ascii_lowercase(), b'm'..=b'z'));
        if is_root && !in_scope {
            continue;
        }
        if p.is_dir() {
            collect_part_b_files(&p, false, out)?;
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
        "hash", "num", "span", "ds", "intern", "domains", "zir", "opt",
    ] {
        let src_dir = selfhost.join(lib);
        if src_dir.is_dir() {
            copy_zed_tree(&src_dir, &tmp.0.join(lib))?;
        }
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
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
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

fn matches_rc2_pair(line: &str, op: &str, fb_marker: &str) -> bool {
    let is_sep = |c: char| !c.is_ascii_alphanumeric() && c != '_';
    let (Some(p), Some(fp)) = (line.find(op), line.find(fb_marker)) else {
        return false;
    };
    if fp < p {
        return false;
    }
    let recv = line[..p].rsplit(is_sep).next().unwrap_or("");
    let fb = line[fp + fb_marker.len()..]
        .split(is_sep)
        .next()
        .unwrap_or("");
    !recv.is_empty() && recv == fb
}

const PARITY_ENTRY_SRC: &str = r#"
import num.int.{int_from_zed};
import num.rat.{rat_from_int};
import opt.newton_fix.poly.{poly_var_display, poly_var_from_u32};
import opt.slp_vec_score.{uf_find, uf_union};
import opt.symbolic.arena.{sym_add, sym_arena_new, sym_int, sym_var};
import opt.symbolic.arena_ops.{sym_format_expr};
import opt.symbolic.integral_elem_eval.{f64_exp, f64_ln};
import opt.symbolic.poly.{poly_format_canonical};
import opt.symbolic.poly_mono.{mono_one, mono_var};
import opt.symbolic.poly_map.{PolyTerm};
import opt.symbolic.poly_ops.{Poly};
import opt.symbolic.types.{carrier_int};
import opt.theta_unpack_state.{theta_unpack_report_empty};
import opt.vectorize.types.{simd_target_avx2};

main() -> int {
  nf_ok = poly_var_display(poly_var_from_u32(42)) == "x42";
  p1 = uf_union(uf_union([0, 1, 2, 3], 0, 1), 1, 2);
  (_, r0) = uf_find(p1, 0);
  (_, r2) = uf_find(p1, 2);
  uf_ok = r0 == r2;
  a0 = sym_arena_new();
  (a1, v0) = sym_var(a0, 0, carrier_int());
  (a2, c7) = sym_int(a1, 7);
  (a3, e0) = sym_add(a2, v0, c7);
  sym_ok = sym_format_expr(a3, e0) == "(v0 + 7)";
  poly_val = Poly(
    carrier: carrier_int(),
    terms: [
      PolyTerm(coeff: rat_from_int(int_from_zed(2)), mono: mono_var(0)),
      PolyTerm(coeff: rat_from_int(int_from_zed(3)), mono: mono_one()),
    ],
  );
  poly_ok = poly_format_canonical(poly_val) == "2*v0 + 3";
  el_d = f64_ln(f64_exp(1.25)) - 1.25;
  el_ok = (if el_d < 0.0 then -el_d else el_d) < 0.000001;
  th_ok = theta_unpack_report_empty().thetas_inspected == 0;
  vec_ok = simd_target_avx2().vector_bits == 256;
  (if nf_ok then 1 else 0) + (if uf_ok then 2 else 0) + (if sym_ok then 4 else 0)
    + (if poly_ok then 8 else 0) + (if el_ok then 16 else 0) + (if th_ok then 32 else 0)
    + (if vec_ok then 64 else 0)
}
"#;

const PMU_ENTRY_SRC: &str = r#"
import opt.newton_fix.poly.{poly_var_from_u32};
import opt.slp_vec_score.{uf_find, uf_union};
import opt.symbolic.arena.{sym_add, sym_arena_new, sym_int, sym_var};
import opt.symbolic.arena_ops.{sym_format_expr};
import opt.symbolic.integral_elem_eval.{f64_exp, f64_ln};
import opt.symbolic.types.{carrier_int};
import opt.theta_unpack_state.{theta_unpack_report_empty};

bench_opt_b_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = poly_var_from_u32(bitAnd(i, 63));
  r = theta_unpack_report_empty();
  k = if f64_ln(f64_exp(0.5)) > 0.0 then 1 else 0;
  acc' = acc + bitAnd(v.id + r.thetas_inspected + k + i, 255);
}.acc;

bench_sym_format_linear(n: int) -> int {
  a0 = sym_arena_new();
  (a1, v0) = sym_var(a0, 0, carrier_int());
  (a2, c1) = sym_int(a1, 1);
  built = loop i {
    initial .a = a2;
    initial .cur = v0;
    while i < n;
    (na, nxt) = sym_add(a, cur, c1);
    a' = na;
    cur' = nxt;
  };
  sym_format_expr(built.a, built.cur).byte_len
}

bench_uf_union_linear(n: int) -> int {
  p0 = for i in 0..<n { i };
  p1 = loop i {
    initial .p = p0;
    while i + 1 < n;
    p' = uf_union(p, i, i + 1);
  }.p;
  (_, r) = uf_find(p1, n - 1);
  r
}

main() -> int = bench_opt_b_zero_alloc(8);
"#;

#[test]
fn selfhost_opt_part_b_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    collect_part_b_files(&root.join("zed/selfhost/opt"), true, &mut files)?;
    assert!(
        files.len() >= 200,
        "found only {} Part B files",
        files.len()
    );
    let (mut over_500, mut over_110, mut stale_filter, mut fmt_drift, mut rc2_fb) = (0, 0, 0, 0, 0);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        assert!(!text.trim().is_empty(), "empty file: {}", rel.display());
        let lines: Vec<&str> = text.lines().collect();
        over_500 += usize::from(lines.len() > 500);
        for line in &lines {
            over_110 += usize::from(line.chars().count() > 110);
            stale_filter += usize::from(line.contains(".filter("));
            let is_rc2 = matches_rc2_pair(line, ".set(", "else #outOfBounds -> ")
                || matches_rc2_pair(line, ".pop()", "else #empty -> (");
            rc2_fb += usize::from(is_rc2);
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang"))
                    || line.contains("@ZedLang")
            );
            assert!(!line.contains(concat!("/", "home", "/")));
        }
        if format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?.formatted
            != text
        {
            fmt_drift += 1;
        }
    }
    assert_eq!(
        (over_500, over_110, stale_filter, fmt_drift, rc2_fb),
        (0, 0, 0, 0, 0)
    );
    eprintln!(
        "[opt_part_b_hygiene] {} files verified: 0 issues",
        files.len()
    );
    Ok(())
}

#[test]
fn selfhost_opt_part_b_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("opt_part_b_4way", PARITY_ENTRY_SRC)?;
    let mut unit = compile_source_with_mode(
        "opt_part_b_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("opt_part_b_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(outs.iter().all(|o| *o == "int:127"), "mismatch: {outs:?}");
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

    let tmp = TempDirGuard::new("opt_part_b_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("opt_part_b_aot"));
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
        "[4way+elf] selfhost_opt_part_b: canonical={} stripped={} B, live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_opt_part_b_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "opt_part_b_pmu",
        PMU_ENTRY_SRC,
        &[
            "bench_opt_b_zero_alloc",
            "bench_sym_format_linear",
            "bench_uf_union_linear",
        ],
    )?;
    let mk = |n: usize| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)));
    let r_zero = check_scaling("opt_part_b_zero_alloc", 500, 5, mk, |(n, c)| {
        call_jit_i64(&jit, fids[0], &mut c.borrow_mut(), *n);
    })?;
    assert_pmu_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;
    let r_sym = check_scaling_allocating("opt_part_b_sym_format_linear", 256, 3, mk, |(n, c)| {
        call_jit_i64(&jit, fids[1], &mut c.borrow_mut(), *n);
    })?;
    assert_pmu_report(
        &r_sym,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;
    let r_uf = check_scaling_allocating("opt_part_b_uf_union_linear", 512, 3, mk, |(n, c)| {
        call_jit_i64(&jit, fids[2], &mut c.borrow_mut(), *n);
    })?;
    assert_pmu_report(
        &r_uf,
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
        "neg_ctrl_sublinear_work",
        64,
        5,
        |n| n,
        |&n| {
            let steps = (usize::BITS - n.leading_zeros()) as usize * 32;
            let mut s = n as u64 | 1;
            for i in 0..steps {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            let _ = black_box(s);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(
        neg_sub.work_ratio <= 2.0,
        "sublinear {:.2}x > 2.0x",
        neg_sub.work_ratio
    );
    assert!(r_sym.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
