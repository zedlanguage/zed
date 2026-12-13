#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the pure-Zed `zed/selfhost/check/` batch-5B port
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. `O(N log N)` (`<= 9.0x` preferred, `< 10.5x` hard cap) `sweep_int_pairs` interval sweep-line (`32 -> 256`).
//! 2. `O(N log N)` (`<= 9.0x` preferred, `< 10.5x` hard cap) `check_overload_group` coherence (`16 -> 128`).
//! 3. `O(N)` (`<= 9.0x`, `MustAllocate`) `store_check_migration` schema evolution (`16 -> 128`).
//! 4. `O(1)` (`<= 1.5x`, `ExpectZero`) `ValidatedStoreSchema` primary-key & column lookup (`32 -> 256`).
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and `SublinearLimitExceeded`.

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

const PKGS: [&str; 13] = [
    "check", "span", "intern", "hash", "ds", "num", "diag", "domains", "kernel", "syntax", "types",
    "resolve", "zir",
];

const SCALING_GLUE: &str = r#"//! Hardware-PMU scaling probes for `ufcs_coherence`, `store_schema`, and `O(1)` schema lookup.
import check.store_schema.{store_validate};
import check.store_schema.types.{StoreColumnSpec, ValidatedStoreSchema, VersionedStoreSchema};
import check.tests_s5b.probe_remap_ufcs.{probe_coherence_disjoint_n, probe_sweep_disjoint_n};
import check.tests_s5b.probe_store_introspect.{probe_store_migration};
import ds.id.{int_to_str};
import intern.interner.{interner_intern, interner_new};
import span.types.{span_synthetic};

/// Pre-builds a validated `n`-column store schema outside the measured closure.
bench_build_schema(n: int) -> ValidatedStoreSchema | #none {
  it0 = interner_new();
  (it1, s_tbl) = interner_intern(it0, "items");
  sp = span_synthetic();
  built = loop i {
    initial .it = it1;
    initial .cols: [StoreColumnSpec] = [];
    while i < n;
    (it_n, cname) = interner_intern(it, "c" ++ int_to_str(i));
    it' = it_n;
    cols' = cols.push(
      StoreColumnSpec(
        name: cname,
        field_type: #sfInt64,
        nullable: false,
        has_default: false,
        primary_key: i == 0,
        unique: i == 0,
        span: sp,
      ),
    );
  };
  schema = VersionedStoreSchema(
    name: s_tbl,
    kind: #storePostgres,
    version: 1,
    schema_artifact: "db/items.sql",
    columns: built.cols,
    unique_indexes: [],
    commit_strength: #pcTransactional,
    span: sp,
  );
  match store_validate(schema, built.it) { #ok(v) -> v, #err(_) -> #none }
}

/// `O(1)` zero-allocation schema primary-key index count query.
probe_schema_const(v: ValidatedStoreSchema | #none) -> int = match v {
  #none -> -1,
  s -> s.pk_indices.len + s.raw.version,
};

/// Measures `O(N log N)` interval sweep-line over `n` disjoint intervals.
bench_sweep(n: int) -> int = probe_sweep_disjoint_n(n) + 1;

/// Measures `O(N log N)` bucketed overload coherence over `n` disjoint overloads.
bench_coherence(n: int) -> int = probe_coherence_disjoint_n(n) + 1;

/// Measures `O(N)` schema migration verification over `n` added columns.
bench_migration(n: int) -> int = probe_store_migration(n);

/// Entry point required by workspace loader.
main() -> int {
  1
}
"#;

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-check-s5b-scale-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for pkg in PKGS {
            for src in zed_files(&sh.join(pkg))? {
                let dst = root.join(src.strip_prefix(&sh)?);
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

struct ScaleOracle {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWs,
}

impl ScaleOracle {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWs::new(tag)?;
        let entry = ws.root.join("scale_glue.zed");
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
            return Err(render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain).into());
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

    fn call_sym(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }
}

fn measure_int(
    sh: &ScaleOracle,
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
            .call_sym(sym, rt, a)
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
        "[r8_selfhost_port_check_s5b_scaling] {}: work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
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
fn scaling_check_s5b_sweep_coherence_and_migration_linear() -> BenchRes {
    let sh = ScaleOracle::compile(
        "lin",
        SCALING_GLUE,
        &["bench_sweep", "bench_coherence", "bench_migration"],
    )?;
    let mut rt = RtContext::default();

    let sn_sw = if cfg!(debug_assertions) { 16 } else { 32 };
    let w_sw_s = OwnedWord::int(sn_sw as i64);
    let w_sw_l = OwnedWord::int((sn_sw * 8) as i64);
    let rep_sw = measure_int(
        &sh,
        &mut rt,
        "check_s5b_sweep_int_pairs",
        "bench_sweep",
        sn_sw,
        [&[&w_sw_s][..], &[&w_sw_l][..]],
    )?;
    rep_sw.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_sw.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_sw.work_ratio <= PREFERRED);

    let sn_coh = if cfg!(debug_assertions) { 8 } else { 16 };
    let w_coh_s = OwnedWord::int(sn_coh as i64);
    let w_coh_l = OwnedWord::int((sn_coh * 8) as i64);
    let rep_coh = measure_int(
        &sh,
        &mut rt,
        "check_s5b_coherence_disjoint",
        "bench_coherence",
        sn_coh,
        [&[&w_coh_s][..], &[&w_coh_l][..]],
    )?;
    rep_coh.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_coh.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_coh.work_ratio <= HARD_CAP);

    let rep_mig = measure_int(
        &sh,
        &mut rt,
        "check_s5b_store_migration",
        "bench_migration",
        sn_coh,
        [&[&w_coh_s][..], &[&w_coh_l][..]],
    )?;
    rep_mig.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_mig.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_mig.work_ratio <= PREFERRED);
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_check_s5b_schema_const_fast_path_expect_zero() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let sh = ScaleOracle::compile(
        "o1",
        SCALING_GLUE,
        &["bench_build_schema", "probe_schema_const"],
    )?;
    let mut rt = RtContext::default();
    let b_sym = sh.sym("bench_build_schema")?;
    let s_small = sh.call_sym(b_sym, &mut rt, &[&OwnedWord::int(small_n as i64)])?;
    let s_large = sh.call_sym(b_sym, &mut rt, &[&OwnedWord::int((small_n * 8) as i64)])?;
    let rep = measure_int(
        &sh,
        &mut rt,
        "check_s5b_schema_const_o1",
        "probe_schema_const",
        small_n,
        [&[&s_small][..], &[&s_large][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rt.heap.release(s_small).map_err(|e| format!("{e:?}"))?;
    rt.heap.release(s_large).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_check_s5b_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_check_s5b_neg_quad",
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
        "r8_check_s5b_neg_alloc",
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
        "r8_check_s5b_neg_sublin",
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
