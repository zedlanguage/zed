//! Hardware-PMU `1x -> 8x` scaling verification and negative controls for `R9-04b`
//! end-to-end selfhost pipeline wiring (`tree-shake`, `match-switch-lut`, `target-intrinsics`,
//! `interval-sets`, `O(1)` `.rodata` bitset lookup `ExpectZero`, and `O(log K)` binary search `ExpectZero`).
//!
//! All JIT compilation, `RtContext` setup, and pre-classified `IntervalLoweringPlan` fixtures run
//! strictly outside measured closures; teardown verifies `live_objects() == 0`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const OLOG_WORK_CAP: f64 = 2.0;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const SELFHOST_PKGS: [&str; 19] = [
    "libzed_rebind",
    "driver",
    "stage",
    "opt",
    "codegen",
    "verify",
    "zir",
    "syntax",
    "resolve",
    "types",
    "domains",
    "diag",
    "rt",
    "kernel",
    "num",
    "hash",
    "ds",
    "intern",
    "span",
];

struct RtLeakGuard(RtContext);

impl RtLeakGuard {
    fn new() -> Self {
        Self(RtContext::new(DEFAULT_STACK_LIMIT))
    }
}

impl Drop for RtLeakGuard {
    fn drop(&mut self) {
        assert_eq!(
            self.0.heap.live_objects(),
            0,
            "RtContext leaked RC heap objects during scaling teardown"
        );
    }
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_04b_scale_{label}_{}_{id}",
            std::process::id()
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

fn selfhost_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> BenchRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let path = entry?.path();
        let target = dst.join(path.file_name().ok_or("missing file name")?);
        if path.is_dir() {
            copy_dir_recursive(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

fn strip_pub_mangle(sym: &str) -> &str {
    sym.strip_prefix("__zed_u")
        .and_then(|r| {
            let d = r.bytes().take_while(u8::is_ascii_digit).count();
            (d > 0).then(|| r[d..].strip_prefix("_pub_")).flatten()
        })
        .unwrap_or(sym)
}

struct BenchJit {
    syms: BTreeMap<String, SymId>,
    jit: JitModule,
}

impl BenchJit {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let dir = TempDirGuard::new(tag)?;
        fs::copy(
            selfhost_root().join("zed.manifest"),
            dir.path().join("zed.manifest"),
        )?;
        for pkg in SELFHOST_PKGS {
            let src = selfhost_root().join(pkg);
            if src.is_dir() {
                copy_dir_recursive(&src, &dir.path().join(pkg))?;
            }
        }
        let entry = dir.path().join("bench_main.zed");
        fs::write(&entry, glue)?;
        let pkg_cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &pkg_cfg)?;
        assert!(
            !loaded.has_errors(),
            "[{tag}] workspace load:\n{}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_module_source_with_config(
            FileId(0),
            &linked,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(
            parsed.errors.is_empty(),
            "[{tag}] parse: {:?}",
            parsed.errors
        );
        assert!(
            resolved.errors.is_empty(),
            "[{tag}] resolve: {:?}",
            resolved.errors
        );
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(format!(
                "[{tag}] check:\n{}",
                render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
        let mut syms = BTreeMap::new();
        let mut extra_roots = Vec::new();
        for &raw_id in &parsed.top_decls {
            let inner = unwrap_decl(&parsed.arena, raw_id);
            if let Some(Decl::Function { name, .. }) = parsed.arena.decl(inner) {
                let raw_name = interner.resolve_or_empty(*name);
                let unmangled = strip_pub_mangle(raw_name);
                if entries.contains(&raw_name) || entries.contains(&unmangled) {
                    let key = if entries.contains(&raw_name) {
                        raw_name.to_owned()
                    } else {
                        unmangled.to_owned()
                    };
                    syms.insert(key, *name);
                    if let Some(def_id) = resolved.decl_def(inner) {
                        extra_roots.push(def_id);
                    }
                }
            }
        }
        let reach = compute_live_top_decls(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
            &ElabReachRoots::Explicit(extra_roots),
        );
        let live_decls: Vec<DeclId> = parsed
            .top_decls
            .iter()
            .copied()
            .filter(|&raw_id| {
                if reach.kept_all_fallback {
                    return true;
                }
                let inner = unwrap_decl(&parsed.arena, raw_id);
                match parsed.arena.decl(inner) {
                    Some(Decl::Function { .. } | Decl::Method { .. }) => resolved
                        .decl_def(inner)
                        .is_some_and(|def_id| reach.live_defs.contains(&def_id)),
                    _ => true,
                }
            })
            .collect();
        let (mut module, _) =
            lower_unit_to_zir(&parsed.arena, &live_decls, &resolved, &typed, &interner)?;
        validate_module(&module)?;
        let rc_plan = plan_module_rc(&module)?;
        apply_alias_facts(&mut module, &rc_plan);
        verify_rc_balance(&module, &rc_plan)?;
        let jit = JitModule::compile(
            &module,
            &rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { syms, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.syms
            .get(name)
            .copied()
            .ok_or_else(|| format!("missing bench symbol `{name}`").into())
    }
}

fn assert_scaling(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_04b_selfhost_e2e_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn run_prebuilt_linear_bench(
    bench_name: &str,
    bj: &BenchJit,
    prep_fn: &str,
    run_fn: &str,
    small_n: usize,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    let prep_sym = bj.sym(prep_fn)?;
    let run_sym = bj.sym(run_fn)?;
    let mut rt = RtLeakGuard::new();
    let fx_small = bj.jit.call_by_name_owned(
        prep_sym,
        &mut rt.0,
        &[&OwnedWord::int(i64::try_from(small_n)?)],
    )?;
    let fx_large = bj.jit.call_by_name_owned(
        prep_sym,
        &mut rt.0,
        &[&OwnedWord::int(i64::try_from(small_n * 8)?)],
    )?;
    let rep = check_scaling(
        bench_name,
        small_n,
        5,
        |n| if n == small_n { &fx_small } else { &fx_large },
        |fx| {
            let out = bj.jit.call_by_name_owned(run_sym, &mut rt.0, &[fx]);
            assert!(out.is_ok(), "{bench_name} JIT failed: {:?}", out.err());
            if let Ok(w) = out {
                let val = w
                    .as_ref(&rt.0.heap)
                    .ok()
                    .and_then(|r| r.as_int())
                    .unwrap_or(-1);
                assert!(val > 0, "{bench_name} returned non-positive result {val}");
                let _ = rt.0.heap.release(w);
                black_box(val)
            } else {
                black_box(0)
            }
        },
    )?;
    rt.0.heap.release(fx_small).map_err(|e| format!("{e:?}"))?;
    rt.0.heap.release(fx_large).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.0.heap.live_objects(), 0, "{bench_name} leaked objects");
    assert_scaling(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        max_work,
        max_bytes,
    )
}

#[test]
fn r9_04b_e2e_tree_shake_linear_pmu_scaling() -> BenchRes {
    let bj = BenchJit::compile(
        "r9_04b_e2e_tree_shake_64_to_512",
        "//! Tree-shake linear scaling on pre-built ZirModules (zero builder setup inside closure).\n\
         import driver.r9_04b_pipeline.{r9_04b_build_shaken_sample_zir};\n\
         import libzed_rebind.wire_tree_shake.{bench_e2e_shake_prebuilt_zir};\n\
         import zir.ir.{ZirModule};\n\
         prep_ts(n: int) -> ZirModule = r9_04b_build_shaken_sample_zir(n);\n\
         run_ts(z: ZirModule) -> int = bench_e2e_shake_prebuilt_zir(z);\n\
         main() -> int = 1;\n",
        &["prep_ts", "run_ts"],
    )?;
    run_prebuilt_linear_bench(
        "r9_04b_e2e_tree_shake_64_to_512",
        &bj,
        "prep_ts",
        "run_ts",
        64,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r9_04b_e2e_match_switch_linear_pmu_scaling() -> BenchRes {
    let bj = BenchJit::compile(
        "r9_04b_e2e_match_switch_128_to_1024",
        "//! Match-switch `.rodata` LUT packing + emission linear scaling (zero setup inside closure).\n\
         import codegen.match_gen.lut.{LutConst};\n\
         import libzed_rebind.wire_match_switch.{\n\
           bench_e2e_emit_prebuilt_switch,\n\
           bench_e2e_prepare_sorted_switch_cases,\n\
         };\n\
         prep_ms(n: int) -> ([(int, int)], [#none | #some(LutConst)]) =\n\
           bench_e2e_prepare_sorted_switch_cases(n);\n\
         run_ms(fx: ([(int, int)], [#none | #some(LutConst)])) -> int =\n\
           bench_e2e_emit_prebuilt_switch(fx[0], fx[1]);\n\
         main() -> int = 1;\n",
        &["prep_ms", "run_ms"],
    )?;
    run_prebuilt_linear_bench(
        "r9_04b_e2e_match_switch_128_to_1024",
        &bj,
        "prep_ms",
        "run_ms",
        128,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r9_04b_e2e_intrinsics_linear_pmu_scaling() -> BenchRes {
    let bj = BenchJit::compile(
        "r9_04b_e2e_intrinsics_256_to_2048",
        "//! Target-intrinsics staging linear scaling on pre-built ZirModules.\n\
         import driver.r9_04b_pipeline.{r9_04b_build_intrinsics_zir};\n\
         import libzed_rebind.wire_intrinsics.{bench_e2e_stage_prebuilt_intrinsics};\n\
         import zir.ir.{ZirModule};\n\
         prep_ti(n: int) -> ZirModule = r9_04b_build_intrinsics_zir(n);\n\
         run_ti(z: ZirModule) -> int = bench_e2e_stage_prebuilt_intrinsics(z);\n\
         main() -> int = 1;\n",
        &["prep_ti", "run_ti"],
    )?;
    run_prebuilt_linear_bench(
        "r9_04b_e2e_intrinsics_256_to_2048",
        &bj,
        "prep_ti",
        "run_ti",
        256,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r9_04b_e2e_interval_set_linear_pmu_scaling() -> BenchRes {
    let bj = BenchJit::compile(
        "r9_04b_e2e_interval_set_128_to_1024",
        "//! Interval-set linear merge-algebra scaling on pre-built canonical slices.\n\
         import libzed_rebind.wire_interval_sets.{\n\
           bench_e2e_interval_merge_algebra,\n\
           bench_e2e_prepare_rt_intervals,\n\
         };\n\
         import rt.heap_coll.{RtInterval};\n\
         prep_is(n: int) -> ([RtInterval], [RtInterval]) = (\n\
           bench_e2e_prepare_rt_intervals(n, 0),\n\
           bench_e2e_prepare_rt_intervals(n, 1),\n\
         );\n\
         run_is(pair: ([RtInterval], [RtInterval])) -> int = bench_e2e_interval_merge_algebra(pair[0], pair[1]);\n\
         main() -> int = 1;\n",
        &["prep_is", "run_is"],
    )?;
    run_prebuilt_linear_bench(
        "r9_04b_e2e_interval_set_128_to_1024",
        &bj,
        "prep_is",
        "run_is",
        128,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r9_04b_e2e_interval_set_o1_and_logk_zero_alloc_pmu_scaling() -> BenchRes {
    let bj = BenchJit::compile(
        "r9_04b_is_sublinear",
        "//! Pre-classified O(1) and O(log K) zero-allocation probes.\n\
         import libzed_rebind.wire_interval_sets.{\n\
           bench_e2e_eval_interval_plan_zero_alloc,\n\
           bench_e2e_prepare_bsearch_plan,\n\
           bench_e2e_prepare_o1_interval_plan,\n\
         };\n\
         import zir.interval_set.{IntervalLoweringPlan};\n\
         prep_o1(span_hi: int) -> IntervalLoweringPlan = bench_e2e_prepare_o1_interval_plan(span_hi);\n\
         prep_bs(k: int) -> IntervalLoweringPlan = bench_e2e_prepare_bsearch_plan(k);\n\
         eval_one(plan: IntervalLoweringPlan, x: int) -> int = bench_e2e_eval_interval_plan_zero_alloc(plan, x);\n\
         main() -> int = 1;\n",
        &["prep_o1", "prep_bs", "eval_one"],
    )?;
    let prep_o1 = bj.sym("prep_o1")?;
    let prep_bs = bj.sym("prep_bs")?;
    let eval_one = bj.sym("eval_one")?;
    const PROBE_ITERS: usize = 256;

    // 1. O(1) `.rodata` bitset lookup across 8x span (`256 -> 2048`), strictly `ExpectZero` (`0 -> 0 B`).
    {
        let mut rt = RtLeakGuard::new();
        let p_small = bj
            .jit
            .call_by_name_owned(prep_o1, &mut rt.0, &[&OwnedWord::int(256)])?;
        let p_large = bj
            .jit
            .call_by_name_owned(prep_o1, &mut rt.0, &[&OwnedWord::int(2048)])?;
        let key_s = OwnedWord::int(200);
        let key_l = OwnedWord::int(1600);
        let rep = check_scaling(
            "r9_04b_e2e_is_o1_rodata_256_to_2048",
            256,
            7,
            |n| {
                if n == 256 {
                    (&p_small, &key_s)
                } else {
                    (&p_large, &key_l)
                }
            },
            |(plan, key)| {
                let mut acc = 0u64;
                for _ in 0..PROBE_ITERS {
                    let res = bj.jit.call_by_name_owned(eval_one, &mut rt.0, &[plan, key]);
                    assert!(res.is_ok(), "O(1) eval_one failed: {:?}", res.err());
                    if let Ok(w) = res {
                        acc = acc.wrapping_add(w.payload_bits());
                        let _ = rt.0.heap.release(w);
                    }
                }
                black_box(acc)
            },
        )?;
        rt.0.heap.release(p_small).map_err(|e| format!("{e:?}"))?;
        rt.0.heap.release(p_large).map_err(|e| format!("{e:?}"))?;
        assert_eq!(rt.0.heap.live_objects(), 0, "O(1) leaked objects");
        assert_scaling(
            &rep,
            WorkExpectation::Sublinear {
                max_ratio: O1_WORK_CAP,
            },
            BytesExpectation::ExpectZero,
            O1_WORK_CAP,
            O1_WORK_CAP,
        )?;
    }

    // 2. O(log K) balanced binary search across 8x intervals (`32 -> 256`), strictly `ExpectZero` (`0 -> 0 B`).
    {
        let mut rt = RtLeakGuard::new();
        let p_small = bj
            .jit
            .call_by_name_owned(prep_bs, &mut rt.0, &[&OwnedWord::int(32)])?;
        let p_large = bj
            .jit
            .call_by_name_owned(prep_bs, &mut rt.0, &[&OwnedWord::int(256)])?;
        let key_s = OwnedWord::int(23 * 10_000 + 1);
        let key_l = OwnedWord::int(187 * 10_000 + 1);
        let rep = check_scaling(
            "r9_04b_e2e_is_logk_bsearch_32_to_256",
            32,
            7,
            |n| {
                if n == 32 {
                    (&p_small, &key_s)
                } else {
                    (&p_large, &key_l)
                }
            },
            |(plan, key)| {
                let mut acc = 0u64;
                for _ in 0..PROBE_ITERS {
                    let res = bj.jit.call_by_name_owned(eval_one, &mut rt.0, &[plan, key]);
                    assert!(res.is_ok(), "O(log K) eval_one failed: {:?}", res.err());
                    if let Ok(w) = res {
                        acc = acc.wrapping_add(w.payload_bits());
                        let _ = rt.0.heap.release(w);
                    }
                }
                black_box(acc)
            },
        )?;
        rt.0.heap.release(p_small).map_err(|e| format!("{e:?}"))?;
        rt.0.heap.release(p_large).map_err(|e| format!("{e:?}"))?;
        assert_eq!(rt.0.heap.live_objects(), 0, "O(log K) leaked objects");
        assert_scaling(
            &rep,
            WorkExpectation::Sublinear {
                max_ratio: OLOG_WORK_CAP,
            },
            BytesExpectation::ExpectZero,
            OLOG_WORK_CAP,
            OLOG_WORK_CAP,
        )?;
    }
    Ok(())
}

#[test]
fn r9_04b_e2e_negative_controls_3_of_3() -> BenchRes {
    // 1. Quadratic workload triggers `WorkLimitExceeded`.
    let quad = check_scaling(
        "r9_04b_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Allocating closure under `ExpectZero` triggers `UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "r9_04b_neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );

    // 3. Linear workload under `WorkExpectation::Sublinear` triggers `SublinearLimitExceeded`.
    let lin_rep = check_scaling(
        "r9_04b_neg_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    let const_err = lin_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: O1_WORK_CAP,
    });
    assert!(
        matches!(const_err, Err(BenchError::SublinearLimitExceeded { .. })),
        "expected SublinearLimitExceeded, got {const_err:?}"
    );
    Ok(())
}
