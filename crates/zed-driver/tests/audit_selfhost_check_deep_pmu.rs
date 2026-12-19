//! Pre-v0.0.1 Pure-Zed selfhost closure: `zed/selfhost/check/` deep non-stub parity audit,
//! 4-way `< 1 MB` stripped ELF parity, zero-leak/zero-poison verification, and `1x -> 8x`
//! hardware-PMU scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const EXCLUDED: &[&str] = &[
    "elab/lower_read_facet.zed",
    "elab/elab_unsupported_closure.zed",
];

const UPGRADED_MODULES: &[&str] = &[
    "bimap.zed",
    "bimap_inv.zed",
    "coll_ops/const_map.zed",
    "coll_part_win_dedup.zed",
    "where_refine/container.zed",
    "contracts/members.zed",
    "elab/lower_math_prelude.zed",
    "elab/lower_expr_else/shared.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_chk_deep_{tag}_{}_{seq}", std::process::id()));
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
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest)
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn parse_imports(src: &str, out: &mut Vec<String>) {
    for ln in src.lines() {
        if let Some(rest) = ln.strip_prefix("import ")
            && let Some(idx) = rest.rfind(".{")
        {
            out.push(rest[..idx].trim().to_string());
        }
    }
}

fn stage_transitive_imports(selfhost: &Path, dst: &Path, root_src: &str) -> TestRes {
    let mut seen = BTreeSet::new();
    let mut queue = Vec::new();
    parse_imports(root_src, &mut queue);
    while let Some(mod_path) = queue.pop() {
        if !seen.insert(mod_path.clone()) {
            continue;
        }
        let rel = format!("{}.zed", mod_path.replace('.', "/"));
        let src_file = selfhost.join(&rel);
        if !src_file.is_file() {
            continue;
        }
        let dst_file = dst.join(&rel);
        if let Some(parent) = dst_file.parent() {
            fs::create_dir_all(parent)?;
        }
        let body = fs::read_to_string(&src_file)?;
        parse_imports(&body, &mut queue);
        fs::write(&dst_file, body)?;
    }
    Ok(())
}

fn link_selfhost_driver(tag: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let selfhost = repo_root().join("zed/selfhost");
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    stage_transitive_imports(&selfhost, &tmp.0, driver_src)?;
    let entry_path = tmp.0.join("_deep_audit_driver.zed");
    fs::write(&entry_path, driver_src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_staged_jit(
    tag: &str,
    driver_src: &str,
    fns: &[&str],
) -> Result<(JitModule, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let linked = link_selfhost_driver(tag, driver_src)?;
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut syms = Vec::with_capacity(fns.len());
    for name in fns {
        syms.push(
            unit.interner
                .get(name)
                .ok_or_else(|| format!("missing fn `{name}`"))?,
        );
    }
    Ok((jit, syms))
}

fn verify_four_way(tag: &str, driver_src: &str, expected: i64) -> TestRes {
    let linked = link_selfhost_driver(tag, driver_src)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("[{tag}] verify_differential_with_mode: {e}"))?;
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_chk_aot_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    eprintln!(
        "[audit_selfhost_check_deep_pmu] 4-way parity OK ({tag}): canonical={} elf={} B debug={} B",
        rep.kernel_canonical,
        elf_bytes.len(),
        audit.debug_bytes,
    );
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_selfhost_check_deep_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if matches!(bytes_exp, BytesExpectation::MustAllocate) {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= PREFERRED_RATIO);
    }
    Ok(())
}

fn run_jit_int_bench(
    name: &str,
    jit: &JitModule,
    sym: zed_intern::SymId,
    small: usize,
    large: usize,
    bytes_exp: BytesExpectation,
) -> TestRes {
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let rep = check_scaling(
        name,
        small,
        large,
        |n| n as i64,
        |&n| {
            let mut c = ctx.borrow_mut();
            let arg = OwnedWord::int(n);
            if let Ok(out) = jit.call_by_name_owned(sym, &mut c, &[&arg]) {
                let v = out.as_ref(&c.heap).ok().and_then(|r| r.as_word().as_int());
                let _ = c.heap.release(out);
                black_box(v);
            }
        },
    )?;
    assert_eq!(
        (
            ctx.borrow().heap.live_objects(),
            ctx.borrow().heap.unique_poison_trips()
        ),
        (0, 0)
    );
    assert_linear(&rep, bytes_exp)
}

const PARITY_DRIVER_SRC: &str = r#"
import check.bimap.{BiMapLitEntry, check_dup_bimap_entries, plan_bimap_inv_kind};
import check.elab.lower_math_prelude.{classify_math_round, plan_math_round_steps};

main() -> int {
  entries = [BiMapLitEntry(key: #intVal(1), val: #intVal(10)), BiMapLitEntry(key: #intVal(2), val: #intVal(20))];
  ok1 = match check_dup_bimap_entries(entries) { #ok -> 10, _ -> 0 };
  dup = [BiMapLitEntry(key: #intVal(1), val: #intVal(10)), BiMapLitEntry(key: #intVal(2), val: #intVal(10))];
  ok2 = match check_dup_bimap_entries(dup) { #dupVal(1) -> 20, _ -> 0 };
  ok3 = match plan_bimap_inv_kind(2, true) { #identity -> 1, #swappedLit -> 5, #dynamic -> 0 };
  ok4 = match classify_math_round("ceil") { #ceil -> 4, _ -> 0 };
  ok5 = match plan_math_round_steps("floor", 1) { #none -> 0, ss -> ss.len };
  ok1 + ok2 + ok3 + ok4 + ok5
}
"#;

const DEEP_CHECK_DRIVER_SRC: &str = r#"
import check.bimap.{BiMapLitEntry, check_dup_bimap_entries, plan_bimap_inv_kind};
import check.bimap_inv.{is_exact_singleton_type};
import check.coll_ops.const_map.{ConstMapInfo, const_map_record, const_map_table_new, try_lookup_const_map};
import check.coll_part_win_dedup.{
  check_counts_ty, check_windows_chunks_ty, extract_closed_atom_union, try_narrow_partition_complement,
};
import check.contracts.members.{has_type_refinements, restrict_member};
import check.elab.lower_math_prelude.{classify_math_round, plan_math_round_steps};
import domains.interval.{iv_at_least};
import domains.product.{idom_singleton};
import intern.interner.{interner_new};
import syntax.ast.{arena_new};
import types.arena.{ty_arena_new};
import types.arena_ctors.{arena_atom, arena_int_interval, arena_int_singleton};
import types.arena_node.{TypeId};
import types.arena_ops.{ty_union};

/// Pure unboxed check hot loop (`ExpectZero` heap allocations).
bench_deep_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  inv_score = match plan_bimap_inv_kind(i, i mod 2 == 1) { #identity -> 1, #swappedLit -> 2, #dynamic -> 3 };
  rname = if i mod 3 == 0 then "floor" else if i mod 3 == 1 then "ceil" else "trunc";
  rnd_score = match classify_math_round(rname) { #floor -> 2, #ceil -> 3, #trunc -> 1, #none -> 0 };
  acc' = acc + inv_score + rnd_score;
}.acc;

/// Linear allocating deep-check loop (`MustAllocate` `O(n)` BiMap + container + collection work).
bench_deep_linear_alloc(n: int) -> int {
  entries = loop i {
    initial .out: [BiMapLitEntry] = [];
    while i < n;
    out' = out.push(BiMapLitEntry(key: #intVal(i), val: #intVal(i + 1000000)));
  }.out;
  dup_ok = match check_dup_bimap_entries(entries) { #ok -> 1, _ -> 0 };
  a0 = ty_arena_new();
  r_k = arena_atom(a0, 7);
  r_v = arena_int_singleton(r_k.arena, 42);
  sing_ok = if is_exact_singleton_type(r_v.arena, r_v.id) then 1 else 0;
  tbl0 = const_map_table_new();
  info = ConstMapInfo(entries: Map().set(#atom(7), r_v.id), exact_domain: true);
  tbl1 = const_map_record(tbl0, 0, info);
  ast0 = arena_new();
  it0 = interner_new();
  lk = try_lookup_const_map(tbl1, r_v.arena, ast0, it0, Map(), Map(), 0, #none, r_k.id);
  lk_ok = match lk[1] { #total(_) -> 1, _ -> 0 };
  w_res = check_windows_chunks_ty(lk[0], r_v.id, idom_singleton(3), true);
  (a1, w_ok) = match w_res { #ok(ax, _) -> (ax, 1), #err(ax, _) -> (ax, 0) };
  c_res = check_counts_ty(a1, r_k.id, true);
  (a2, c_ok) = match c_res { #ok(ax, _) -> (ax, 1), #err(ax, _) -> (ax, 0) };
  u_res = ty_union(a2, [r_k.id]);
  tags_ok = match extract_closed_atom_union(u_res.arena, u_res.id) { #none -> 0, ts -> ts.len };
  part = try_narrow_partition_complement(u_res.arena, u_res.id, r_k.id, false);
  r_pos = arena_int_interval(part[0], iv_at_least(1));
  bnds: Map(int, TypeId) = Map().set(0, r_pos.id);
  ref_ok = if has_type_refinements(bnds, false, false, 0) then 1 else 0;
  _rm = restrict_member(r_pos.arena, bnds, 0, r_pos.arena.int_ty);
  steps_ok = match plan_math_round_steps("floor", 1) { #none -> 0, ss -> ss.len };
  dup_ok + sing_ok + lk_ok + w_ok + c_ok + tags_ok + ref_ok + steps_ok + entries.len
}

main() -> int = bench_deep_zero_alloc(12) + bench_deep_linear_alloc(8);
"#;

#[test]
fn hygiene_all_selfhost_check_files() -> TestRes {
    let check_root = repo_root().join("zed/selfhost/check");
    assert!(check_root.is_dir(), "missing zed/selfhost/check");
    for rel in UPGRADED_MODULES {
        assert!(check_root.join(rel).is_file(), "missing module: {rel}");
    }
    let mut files = Vec::new();
    collect_zed_files(&check_root, &mut files)?;
    assert!(files.len() >= 1100, "found only {} files", files.len());
    let banned_home = concat!("/ho", "me/");
    let (mut over_500, mut over_110, mut stale_filter) = (0usize, 0usize, 0usize);
    for path in &files {
        let rel = path
            .strip_prefix(&check_root)
            .unwrap_or(path)
            .to_string_lossy();
        if EXCLUDED.iter().any(|e| *e == rel) {
            continue;
        }
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        if lines.len() > 500 {
            over_500 += 1;
        }
        for ln in &lines {
            if ln.chars().count() > 110 {
                over_110 += 1;
            }
            if ln.split("//").next().unwrap_or("").contains(".filter(") {
                stale_filter += 1;
            }
            assert!(
                !ln.contains(banned_home),
                "banned path in {}",
                path.display()
            );
        }
    }
    assert_eq!((over_500, over_110, stale_filter), (0, 0, 0));
    Ok(())
}

#[test]
fn four_way_parity_selfhost_check_deep_under_1mb_elf() -> TestRes {
    verify_four_way("check_deep_parity", PARITY_DRIVER_SRC, 41)
}

#[test]
fn pmu_core0_scaling_and_negative_controls() -> TestRes {
    let (jit, syms) = compile_staged_jit(
        "check_deep_pmu",
        DEEP_CHECK_DRIVER_SRC,
        &["bench_deep_zero_alloc", "bench_deep_linear_alloc", "main"],
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(syms[2], &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(63));
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    run_jit_int_bench(
        "selfhost_check_deep_zero_alloc",
        &jit,
        syms[0],
        512,
        4096,
        BytesExpectation::ExpectZero,
    )?;
    run_jit_int_bench(
        "selfhost_check_deep_linear_alloc",
        &jit,
        syms[1],
        128,
        1024,
        BytesExpectation::MustAllocate,
    )?;

    let err_w = check_scaling(
        "neg_ctrl_quadratic_deep",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc);
        },
    )
    .and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc_deep",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
