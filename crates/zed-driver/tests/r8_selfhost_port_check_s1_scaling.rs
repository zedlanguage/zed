//! Pinned hardware-PMU `1x -> 8x` scaling suite for the `zed/selfhost/check/` Shard 1 port
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x` preferred, `< 10.5x` hard cap) iterative checker workload
//!    (`taint` bitsets + `ParamMask` + `order` sort pruning + `algebras` flags, `N = 64 -> 512`).
//! 2. Zero-allocation `O(1)` fast path (`<= 1.5x`, `BytesExpectation::ExpectZero`, `0 -> 0 B`)
//!    over `inexact_join` + `alg_flags`.
//! 3. Fail-closed negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` are all rejected loudly.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const PKGS: [&str; 13] = [
    "check", "diag", "domains", "ds", "hash", "intern", "num", "resolve", "span", "syntax",
    "types", "verify", "zir",
];

const LINEAR_GLUE: &str = r#"//! Linear `O(n)` scaling driver for `zed/selfhost/check/` Shard 1.

import check.tests_s1.all_probes.{bench_s1_linear};

/// Runs `n` iterations of pure-Zed checker operations (`taint`, `order`, `algebras`).
probe_linear(n: int[0..]) -> int = bench_s1_linear(n);

/// Entry point required by the workspace loader.
main() -> int = 1;
"#;

const FAST_PATH_GLUE: &str = r#"//! `O(1)` zero-allocation fast-path scaling driver for `zed/selfhost/check/`.

import check.inexact.{inexact_join, inexact_le};
import check.inexact.lattice_a.{precision_tier_rank};

/// Executes a zero-allocation `O(1)` precision-lattice join, order, and rank check.
probe_fast_path(dummy: int) -> int {
  j = inexact_join(#exact, #ieee);
  a = if inexact_le(#exact, j) then 1 else 0;
  b = precision_tier_rank(j);
  a + b + (if dummy >= 0 then 0 else 0)
}

/// Entry point required by the workspace loader.
main() -> int = 1;
"#;

struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-check-s1-scale-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for pkg in PKGS {
            for src in zed_files(&selfhost.join(pkg))? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }

    fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let path = self.root.join(name);
        fs::write(&path, src)?;
        Ok(path)
    }
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

struct CompiledProbe {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl CompiledProbe {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        let entry = ws.write_entry("scale_glue.zed", glue)?;
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &cfg)?;
        assert!(
            !loaded.has_errors(),
            "{tag}: {}",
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
        assert!(parsed.errors.is_empty(), "{tag}: {:?}", parsed.errors);
        assert!(resolved.errors.is_empty(), "{tag}: {:?}", resolved.errors);
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(format!(
                "{tag}: {}",
                render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
        let roots: Vec<_> = resolved
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                (d.is_top && entries.contains(&interner.resolve_or_empty(d.name))).then_some(id)
            })
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let reach = compute_live_top_decls(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
            &ElabReachRoots::Explicit(roots),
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
        let res = zed_stage::build_residual_zir(&module, &Default::default(), &interner)?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            interner,
            jit,
            _ws: ws,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }

    fn call_i64(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        arg: &OwnedWord,
    ) -> Result<i64, Box<dyn Error>> {
        let out = self.jit.call_by_name_owned(sym, rt, &[arg])?;
        let val = out
            .as_ref(&rt.heap)?
            .as_int()
            .ok_or("probe did not return int")?;
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        Ok(val)
    }
}

fn measure_probe(
    probe: &CompiledProbe,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = probe.sym(fn_name)?;
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(
        label,
        small_n,
        reps,
        |n| OwnedWord::int(n as i64),
        |a| {
            let v = probe.call_i64(sym, rt, a).unwrap_or(-1);
            assert!(v > 0, "{fn_name} returned {v}");
            black_box(v)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak in `{label}`");
    eprintln!(
        "[r8_selfhost_port_check_s1_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio < HARD_CAP,
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

#[test]
fn scaling_check_s1_linear_1x_to_8x() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 32 } else { 64 };
    let probe = CompiledProbe::compile("linear", LINEAR_GLUE, &["probe_linear"])?;
    let mut rt = RtContext::default();
    let rep = measure_probe(
        &probe,
        &mut rt,
        &format!("check_s1_linear_{small_n}_to_{}", small_n * 8),
        "probe_linear",
        small_n,
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED,
        "check_s1_linear work {:.2}x > {PREFERRED}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(
            b <= PREFERRED,
            "check_s1_linear bytes {b:.2}x > {PREFERRED}x"
        );
    }
    Ok(())
}

#[test]
fn scaling_check_s1_fast_path_o1_expect_zero() -> BenchRes {
    let small_n = 64;
    let probe = CompiledProbe::compile("fast_path", FAST_PATH_GLUE, &["probe_fast_path"])?;
    let mut rt = RtContext::default();
    let rep = measure_probe(
        &probe,
        &mut rt,
        "check_s1_fast_path_o1_64_to_512",
        "probe_fast_path",
        small_n,
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn scaling_check_s1_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_check_s1_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_check_s1_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r8_check_s1_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
