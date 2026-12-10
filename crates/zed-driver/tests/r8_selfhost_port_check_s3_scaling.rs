//! Pinned hardware-PMU `1x -> 8x` scaling suite for the pure-Zed `gen` and `effects` ports in
//! `zed/selfhost/check/` (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! 1. `O(N log N)` / linear (`<= 9.0x`, `MustAllocate`): `check_1d_boundary_{collisions,coverage}`.
//! 2. `O(N log N)` / linear (`<= 9.0x`, `MustAllocate`): `check_piecewise_disjointness`.
//! 3. `O(N)` linear (`<= 9.0x`, `MustAllocate`): `compose_effect_sequence` + coalescing.
//! 4. `O(1)` (`<= 1.5x`, `ExpectZero`): `check_dce_cannot_elide_idempotent_write`.
//! 5. Negative controls: `WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`.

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
const PKGS: [&str; 12] = [
    "check", "zir", "resolve", "types", "syntax", "domains", "diag", "ds", "hash", "intern", "num",
    "span",
];

const LINEAR_GLUE: &str = "//! Linear scaling entry.\n\
import check.gen.boundary_types.{PiecewiseDomain};\n\
import check.tests_s3.scaling_probes.{\n\
  BoundaryFixture,\n\
  EffectFixture,\n\
  bench_mk_bounds,\n\
  bench_mk_effects,\n\
  bench_mk_pieces,\n\
  probe_boundary_1d,\n\
  probe_disjoint,\n\
  probe_effects_linear,\n\
};\n\n\
/// Builds 1D boundary fixture.\n\
s3_mk_bounds(n: int) -> BoundaryFixture = bench_mk_bounds(n);\n\
/// Measures 1D boundary sweep.\n\
s3_boundary_1d(f: BoundaryFixture) -> int = probe_boundary_1d(f);\n\
/// Builds disjointness fixture.\n\
s3_mk_pieces(n: int) -> [PiecewiseDomain] = bench_mk_pieces(n);\n\
/// Measures piecewise disjointness.\n\
s3_disjoint(ps: [PiecewiseDomain]) -> int = probe_disjoint(ps);\n\
/// Builds effect composition fixture.\n\
s3_mk_effects(n: int) -> EffectFixture = bench_mk_effects(n);\n\
/// Measures linear effect composition.\n\
s3_effects_linear(f: EffectFixture) -> int = probe_effects_linear(f);\n\
/// Entry point.\n\
main() -> int = 1;\n";

const CONST_FAST_GLUE: &str = "//! O(1) zero-allocation scaling entry.\n\
import check.effects.idempotent_compose.{IdempotentWriteSummary};\n\
import check.tests_s3.scaling_probes.{bench_mk_summary, probe_dce_const};\n\n\
/// Builds effect summary fixture.\n\
s3_mk_summary(n: int) -> IdempotentWriteSummary = bench_mk_summary(n);\n\
/// Measures O(1) DCE check.\n\
s3_dce_const(s: IdempotentWriteSummary) -> int = probe_dce_const(s);\n\
/// Entry point.\n\
main() -> int = 1;\n";

struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-s3-sc-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for pkg in PKGS {
            copy_zed_tree(&selfhost, &selfhost.join(pkg), &root)?;
        }
        Ok(Self { root })
    }
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_zed_tree(base: &Path, dir: &Path, dst_root: &Path) -> BenchRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            copy_zed_tree(base, &path, dst_root)?;
        } else if path.extension().is_some_and(|e| e == "zed") {
            let dst = dst_root.join(path.strip_prefix(base)?);
            fs::create_dir_all(dst.parent().ok_or("missing parent dir")?)?;
            fs::copy(&path, &dst)?;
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

struct StagedOracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl StagedOracle {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        let entry = ws.root.join("scaling_glue.zed");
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
                        .is_some_and(|d| reach.live_defs.contains(&d)),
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
        let config = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?;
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
            .ok_or_else(|| format!("missing `{name}`"))?)
    }

    fn call(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self.sym(name)?;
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
            .jit
            .call_by_name_owned(sym, rt, a)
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
        "[r8_selfhost_port_check_s3_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport, label: &str) -> BenchRes {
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

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_check_s3_boundary_disjoint_and_effects_linear() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let large_n = small_n * 8;
    let sh = StagedOracle::compile(
        "s3_linear",
        LINEAR_GLUE,
        &[
            "s3_mk_bounds",
            "s3_boundary_1d",
            "s3_mk_pieces",
            "s3_disjoint",
            "s3_mk_effects",
            "s3_effects_linear",
        ],
    )?;
    let mut rt = RtContext::default();
    let (ns, nl) = (
        OwnedWord::int(small_n as i64),
        OwnedWord::int(large_n as i64),
    );
    let (bf_s, bf_l) = (
        sh.call(&mut rt, "s3_mk_bounds", &[&ns])?,
        sh.call(&mut rt, "s3_mk_bounds", &[&nl])?,
    );
    let r_b = measure(
        &sh,
        &mut rt,
        &format!("check_s3_boundary_1d_{small_n}_to_{large_n}"),
        "s3_boundary_1d",
        small_n,
        [&[&bf_s][..], &[&bf_l][..]],
    )?;
    assert_linear(&r_b, "check_s3_boundary_1d")?;

    let (ps_s, ps_l) = (
        sh.call(&mut rt, "s3_mk_pieces", &[&ns])?,
        sh.call(&mut rt, "s3_mk_pieces", &[&nl])?,
    );
    let r_d = measure(
        &sh,
        &mut rt,
        &format!("check_s3_disjoint_{small_n}_to_{large_n}"),
        "s3_disjoint",
        small_n,
        [&[&ps_s][..], &[&ps_l][..]],
    )?;
    assert_linear(&r_d, "check_s3_disjoint")?;

    let (ef_s, ef_l) = (
        sh.call(&mut rt, "s3_mk_effects", &[&ns])?,
        sh.call(&mut rt, "s3_mk_effects", &[&nl])?,
    );
    let r_e = measure(
        &sh,
        &mut rt,
        &format!("check_s3_effects_{small_n}_to_{large_n}"),
        "s3_effects_linear",
        small_n,
        [&[&ef_s][..], &[&ef_l][..]],
    )?;
    assert_linear(&r_e, "check_s3_effects")?;
    release_all(&mut rt, vec![bf_s, bf_l, ps_s, ps_l, ef_s, ef_l])
}

#[test]
fn scaling_check_s3_dce_fast_path_constant_expect_zero() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let large_n = small_n * 8;
    let sh = StagedOracle::compile(
        "s3_const_dce",
        CONST_FAST_GLUE,
        &["s3_mk_summary", "s3_dce_const"],
    )?;
    let mut rt = RtContext::default();
    let s_sm = sh.call(&mut rt, "s3_mk_summary", &[&OwnedWord::int(small_n as i64)])?;
    let s_lg = sh.call(&mut rt, "s3_mk_summary", &[&OwnedWord::int(large_n as i64)])?;
    let rep = measure(
        &sh,
        &mut rt,
        &format!("check_s3_dce_const_{small_n}_to_{large_n}"),
        "s3_dce_const",
        small_n,
        [&[&s_sm][..], &[&s_lg][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![s_sm, s_lg])
}

#[test]
fn scaling_check_s3_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_check_s3_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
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
        "r8_check_s3_neg_alloc",
        32,
        3,
        |n| n,
        |n| black_box((0..n).map(|i| i as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let rep_lin = check_scaling(
        "r8_check_s3_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| black_box(v.iter().copied().sum::<i64>()),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
