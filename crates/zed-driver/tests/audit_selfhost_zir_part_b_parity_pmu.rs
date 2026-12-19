//! Pre-v0.0.1 pure-Zed selfhost closure audit for `zed/selfhost/zir/` Part B (`q*..z*`):
//! - Full Part B hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 `CanonFmt(DotAssign)` drift).
//! - 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0` under
//!   `ZED_RT_ASSERT_UNIQUE=1`) across `remap_text`, `reuse_loop_codec`, `validate_ports.types`,
//!   `rc_model_show`, `scan_types`, `stream_ir_ops`, `theta_validate_show`, and `type_test_types`.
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
            std::env::temp_dir().join(format!("zed_zir_b_{tag}_{}_{seq}", std::process::id()));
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

fn collect_part_b_files(dir: &Path, is_root: bool, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<Vec<_>, _>>()?;
    entries.sort();
    for p in entries {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let in_b = name
            .bytes()
            .next()
            .is_some_and(|b| matches!(b.to_ascii_lowercase(), b'q'..=b'z'));
        if is_root && !in_b {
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
    let selfhost = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("zed/selfhost");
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

const SHARED_ZED_HELPERS: &str = r#"
local empty_stats() -> ReuseLoopStats = ReuseLoopStats(
  total_reuse_sites: 0, theta_loop_reuses: 0, recursive_func_reuses: 0,
  static_unique_reuses: 0, dynamic_rc_reuses: 0, dismantle_composed_reuses: 0,
  trmc_lowered_funcs: 0, frame_callable_closures: 0, heap_rc_closures: 0,
);
local mk_site(i: int) -> ReuseSitePlan = ReuseSitePlan(
  region: i, from: i + 1, target_node: i + 2, from_layout: #tuple(2),
  target_layout: #tuple(2), size_class: #wordSeq(2), scope: #thetaLoop,
  dispatch: #staticUnconditionalInPlace, composes_with_dismantle: true,
  respects_restitution: true,
);
"#;

fn parity_entry_src() -> String {
    format!(
        r#"
import hash.digest.{{digest_zero}}; import intern.interner.{{interner_new}};
import zir.rc_model_show.{{rc_plan_error_show}};
import zir.remap.{{ZirInjectivityCert}};
import zir.remap_text.{{grade_str, inv_str, write_cert_text_iter}};
import zir.reuse_loop_codec.{{encode_reuse_loop_plan, layout_pair, size_class_pair}};
import zir.reuse_loop_types.{{ReuseLoopPlan, ReuseLoopStats, ReuseSitePlan}};
import zir.scan_types.{{scan_direction_tag}};
import zir.stream_ir_ops.{{stream_default_overflow_atom, stream_effect_is_impure}};
import zir.theta_validate_show.{{theta_error_show}};
import zir.type_test_types.{{is_type_test_spec_bytes, type_test_carrier_tag, type_test_spec_magic_bytes}};
import zir.validate_ports.types.{{port_msg}};
{SHARED_ZED_HELPERS}
main() -> int {{
  it0 = interner_new(); d0 = digest_zero();
  leaf = ZirInjectivityCert(
    catalog_version: 1, entry: #identity, invertibility: #bijective,
    requires_collision_atom: false, digest: d0, detail: #permutation([2, 0, 1]), sub_witnesses: [],
  );
  root = leaf with {{ sub_witnesses = [leaf, leaf] }};
  rm_ok = inv_str(#bijective) == "bijective" && grade_str(#axiom) == "axiom"
    && write_cert_text_iter(root, it0).byte_len > 100;
  plan = ReuseLoopPlan(
    reuse_sites: [mk_site(0), mk_site(1)], trmc_funcs: [], func_escapes: [],
    closure_sites: [], stats: empty_stats(), digest: d0,
  );
  (lt, ln) = layout_pair(#tuple(3)); (st, sn) = size_class_pair(#wordSeq(4));
  rl_ok = encode_reuse_loop_plan(plan).len == 116 && lt == 1 && ln == 3 && st == 1 && sn == 4;
  vp_ok = port_msg(#badIn).byte_len > 10 && port_msg(#elseBoth).byte_len > 10;
  rc_ok = rc_plan_error_show(#missingRegionPlan(0)).byte_len > 10;
  sc_ok = scan_direction_tag(#inclusive) == 1 && scan_direction_tag(#exclusive) == 2;
  sr_ok = stream_default_overflow_atom() == 1 && !stream_effect_is_impure(#pure);
  th_ok = theta_error_show(#untilOnlyZeroMinSteps).byte_len > 10;
  tt_ok = type_test_carrier_tag(#int) >= 0 && is_type_test_spec_bytes(type_test_spec_magic_bytes());
  (if rm_ok then 1 else 0) + (if rl_ok then 2 else 0) + (if vp_ok then 4 else 0)
    + (if rc_ok then 8 else 0) + (if sc_ok then 16 else 0) + (if sr_ok then 32 else 0)
    + (if th_ok then 64 else 0) + (if tt_ok then 128 else 0)
}}
"#
    )
}

fn pmu_entry_src() -> String {
    format!(
        r#"
import hash.digest.{{digest_zero}}; import intern.interner.{{interner_new}};
import zir.remap.{{ZirInjectivityCert}}; import zir.remap_text.{{write_cert_text_iter}};
import zir.reuse_loop_codec.{{encode_reuse_loop_plan, layout_pair, size_class_pair}};
import zir.reuse_loop_types.{{ReuseLoopPlan, ReuseLoopStats, ReuseSitePlan}};
import zir.scan_types.{{scan_direction_tag}}; import zir.stream_ir_ops.{{stream_default_overflow_atom}}; import zir.type_test_types.{{type_test_carrier_tag}};
{SHARED_ZED_HELPERS}
bench_part_b_zero_alloc(n: int) -> int = loop i {{
  initial .acc = 0;
  while i < n;
  (lt, ln) = layout_pair(#tuple(bitAnd(i, 7)));
  (st, sn) = size_class_pair(#wordSeq(bitAnd(i, 7)));
  d = scan_direction_tag(if bitAnd(i, 1) == 0 then #inclusive else #exclusive);
  o = stream_default_overflow_atom();
  t = type_test_carrier_tag(#int);
  acc' = acc + bitAnd(lt + ln + st + sn + d + o + t + i, 255);
}}.acc;

bench_remap_text_cert_linear(n: int) -> int {{
  it0 = interner_new(); d0 = digest_zero();
  leaf = ZirInjectivityCert(
    catalog_version: 1, entry: #identity, invertibility: #bijective,
    requires_collision_atom: false, digest: d0, detail: #identity, sub_witnesses: [],
  );
  subs: [ZirInjectivityCert] = for _ in 0..<n {{ leaf }};
  write_cert_text_iter(leaf with {{ sub_witnesses = subs }}, it0).byte_len
}}

bench_reuse_loop_encode_linear(n: int) -> int {{
  d0 = digest_zero();
  sites: [ReuseSitePlan] = for i in 0..<n {{ mk_site(i) }};
  plan = ReuseLoopPlan(
    reuse_sites: sites, trmc_funcs: [], func_escapes: [],
    closure_sites: [], stats: empty_stats(), digest: d0,
  );
  encode_reuse_loop_plan(plan).len
}}

main() -> int = bench_part_b_zero_alloc(8);
"#
    )
}

#[test]
fn selfhost_zir_part_b_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = Vec::new();
    collect_part_b_files(&root.join("zed/selfhost/zir"), true, &mut files)?;
    assert!(
        files.len() >= 250,
        "found only {} Part B files",
        files.len()
    );
    let (mut over_500, mut over_110, mut stale_filter, mut fmt_drift) = (0, 0, 0, 0);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        assert!(!text.trim().is_empty(), "empty file: {}", rel.display());
        let lines: Vec<&str> = text.lines().collect();
        over_500 += usize::from(lines.len() > 500);
        for (idx, line) in lines.iter().enumerate() {
            over_110 += usize::from(line.chars().count() > 110);
            stale_filter += usize::from(line.contains(".filter("));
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
        let fmt = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        fmt_drift += usize::from(fmt.formatted != text);
    }
    assert_eq!((over_500, over_110, stale_filter, fmt_drift), (0, 0, 0, 0));
    eprintln!(
        "[zir_part_b_hygiene] {} files verified: 0 issues",
        files.len()
    );
    Ok(())
}

#[test]
fn selfhost_zir_part_b_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("zir_part_b_4way", &parity_entry_src())?;
    let mut unit = compile_source_with_mode(
        "zir_part_b_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("zir_part_b_4way", &mut unit, &OracleConfig::default())?;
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

    let tmp = TempDirGuard::new("zir_part_b_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("zir_part_b_aot"));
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
        "[4way+elf] selfhost_zir_part_b: canonical={} stripped={} B, live=0",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn selfhost_zir_part_b_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "zir_part_b_pmu",
        &pmu_entry_src(),
        &[
            "bench_part_b_zero_alloc",
            "bench_remap_text_cert_linear",
            "bench_reuse_loop_encode_linear",
        ],
    )?;
    let r_zero = check_scaling(
        "zir_part_b_zero_alloc",
        500,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx)| call_jit_i64(&jit, fids[0], &mut ctx.borrow_mut(), *n),
    )?;
    assert_pmu_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let mut alloc_reps = Vec::with_capacity(2);
    for (name, fid) in [
        ("zir_part_b_remap_text_cert_linear", fids[1]),
        ("zir_part_b_reuse_loop_encode_linear", fids[2]),
    ] {
        let rep = check_scaling_allocating(
            name,
            128,
            3,
            |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
            |(n, ctx)| call_jit_i64(&jit, fid, &mut ctx.borrow_mut(), *n),
        )?;
        assert_pmu_report(
            &rep,
            BytesExpectation::MustAllocate,
            HARD_LIMIT_RATIO,
            HARD_LIMIT_RATIO,
        )?;
        alloc_reps.push(rep);
    }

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
        128,
        3,
        |n| n,
        |&n| {
            let mut s = (n as u64) | 1;
            for i in 0..500usize {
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
        alloc_reps[0]
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
