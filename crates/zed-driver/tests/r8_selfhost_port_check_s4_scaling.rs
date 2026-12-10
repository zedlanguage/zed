//! Pinned hardware-PMU `1x -> 8x` scaling suite for the pure-Zed elaboration port
//! (`zed/selfhost/check/` Shard 4: `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) ZIR elaboration (`lower_unit_to_zir`, `N -> 8*N`).
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) kernel bridge lowering (`lower_unit_to_kernel`, `N -> 8*N`).
//! 3. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) AST live-reachability (`compute_live_top_decls`, `N -> 8*N`).
//! 4. Constant `O(1)` (`<= 1.5x`, `ExpectZero`) fast path (`probe_fast_path_o1`, `0 -> 0 B`).
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` fail closed.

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

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PKGS: [&str; 12] = [
    "check", "zir", "kernel", "resolve", "types", "syntax", "domains", "span", "hash", "ds",
    "intern", "num",
];

const LINEAR_GLUE: &str = r#"//! Linear-scaling probes for ZIR elaboration, kernel bridge, and AST reachability.
import check.tests_s4.probe_elab.{
  ChainElabFixture,
  bench_build_chain_fixture,
  probe_kernel_bridge_linear,
  probe_reach_linear,
  probe_zir_elab_linear,
};

/// Builds a checked N-function chain fixture outside the measured closure.
mk_chain(n: int) -> ChainElabFixture = bench_build_chain_fixture(n);

/// Measures `lower_unit_to_zir` over pre-built [fx].
run_zir(fx: ChainElabFixture) -> int = probe_zir_elab_linear(fx);

/// Measures `lower_unit_to_kernel` over pre-built [fx].
run_kernel(fx: ChainElabFixture) -> int = probe_kernel_bridge_linear(fx);

/// Measures `compute_live_top_decls` over pre-built [fx].
run_reach(fx: ChainElabFixture) -> int = probe_reach_linear(fx);

/// Entry point required by workspace loader.
main() -> int {
  1
}
"#;

const FAST_PATH_GLUE: &str = r#"//! `O(1)` zero-allocation fast-path probe for elaboration helpers.
import check.tests_s4.probe_core.{probe_fast_path_o1};

/// Constant-time zero-allocation fast path.
run_fast(n: int) -> int = probe_fast_path_o1(n);

/// Entry point required by workspace loader.
main() -> int {
  1
}
"#;

fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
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

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-check-s4-bench-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = selfhost_dir();
        for pkg in PKGS {
            let pd = selfhost.join(pkg);
            if !pd.is_dir() {
                continue;
            }
            for src in zed_files(&pd)? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

struct StagedOracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWs,
}

impl StagedOracle {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWs::new(tag)?;
        let entry = ws.root.join("bench_glue.zed");
        fs::write(&entry, glue)?;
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
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(self.sym(name)?, rt, args)?)
    }

    fn call_sym_owned(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }
}

fn measure(
    sh: &StagedOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh
            .call_sym_owned(sym, rt, a)
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_selfhost_port_check_s4_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn check_linear(
    sh: &StagedOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> BenchRes {
    let rep = measure(sh, rt, label, fn_name, small_n, args)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED,
        "{label} work {:.2}x > {PREFERRED}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
    }
    Ok(())
}

#[test]
fn scaling_check_s4_zir_kernel_and_reach_linear_must_allocate() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 12 } else { 24 };
    let large_n = small_n * 8;
    let sh = StagedOracle::compile(
        "s4_linear",
        LINEAR_GLUE,
        &["mk_chain", "run_zir", "run_kernel", "run_reach"],
    )?;
    let mut rt = RtContext::default();
    let fx_s = sh.call_owned(&mut rt, "mk_chain", &[&OwnedWord::int(small_n as i64)])?;
    let fx_l = sh.call_owned(&mut rt, "mk_chain", &[&OwnedWord::int(large_n as i64)])?;
    let pair = [&[&fx_s][..], &[&fx_l][..]];
    check_linear(
        &sh,
        &mut rt,
        &format!("check_s4_zir_elab_{small_n}_to_{large_n}"),
        "run_zir",
        small_n,
        pair,
    )?;
    check_linear(
        &sh,
        &mut rt,
        &format!("check_s4_kernel_bridge_{small_n}_to_{large_n}"),
        "run_kernel",
        small_n,
        pair,
    )?;
    check_linear(
        &sh,
        &mut rt,
        &format!("check_s4_reach_{small_n}_to_{large_n}"),
        "run_reach",
        small_n,
        pair,
    )?;
    rt.heap.release(fx_s).map_err(|e| format!("{e:?}"))?;
    rt.heap.release(fx_l).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_check_s4_fast_path_constant_expect_zero() -> BenchRes {
    let small_n = 32;
    let large_n = small_n * 8;
    let sh = StagedOracle::compile("s4_fast", FAST_PATH_GLUE, &["run_fast"])?;
    let mut rt = RtContext::default();
    let ns = OwnedWord::int(small_n as i64);
    let nl = OwnedWord::int(large_n as i64);
    let rep = measure(
        &sh,
        &mut rt,
        &format!("check_s4_fast_path_o1_{small_n}_to_{large_n}"),
        "run_fast",
        small_n,
        [&[&ns][..], &[&nl][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_check_s4_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_check_s4_neg_quad",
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
        "r8_check_s4_neg_alloc",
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
        "r8_check_s4_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 7).collect::<Vec<_>>(),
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
