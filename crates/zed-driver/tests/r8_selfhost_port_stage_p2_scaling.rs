//! Pinned hardware-PMU `1x -> 8x` scaling verification for the pure-Zed `zed/selfhost/stage/`
//! Part 2 port (`pe_barrier`, `fact_wave`, and `O(1)` settled-report lookup).
//!
//! All 1x and 8x DAGs, fact-wave inputs, and settled reports are pre-built strictly outside timed
//! closures. Includes both `O(n^2)` work-limit and `ExpectZero` allocation negative controls.
#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;
type TestRes = Res<()>;

const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n\
                             cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";
const SELFHOST_PKGS: [&str; 15] = [
    "diag", "domains", "ds", "hash", "intern", "kernel", "num", "resolve", "rt", "span", "stage",
    "syntax", "types", "verify", "zir",
];

const SCALING_PE_ENTRY: &str = "\
import stage.tests_p2.probe_all.{
  ScalingDagHandle,
  make_scaling_chain_dag,
  pe_barrier_chain_linear,
  pe_barrier_chain_quadratic,
};

/// Pre-builds an `n`-node chain DAG outside timed measurement.
mk_dag(n: int) -> ScalingDagHandle = make_scaling_chain_dag(n);

/// Linear `O(V + E)` PE-barrier scheduler workload.
run_pe_barrier_linear(h: ScalingDagHandle) -> int = pe_barrier_chain_linear(h);

/// Quadratic `O(n^2)` negative control proving PMU work-ratio enforcement.
run_pe_barrier_quadratic(h: ScalingDagHandle) -> int = pe_barrier_chain_quadratic(h);

/// Unused package entry point.
main() -> int = 0;
";

const SCALING_WAVE_ENTRY: &str = "\
import hash.digest.{digest_zero};
import intern.interner.{StringInterner, interner_new};
import resolve.model.{DefId};
import span.types.{span_synthetic};
import stage.fact_wave.{FactWaveInput, LiveSpecEdge, SpecFactSeed};
import stage.fact_wave.solve.{run_fact_waves};
import stage.p2_core.check_types.{ExternalEffects, FactSummary, fact_summary_empty};
import stage.p2_core.limits.{stage_limits_default};
import stage.spec_dedup.{CanonicalSpecHash};

struct WaveInputHandle { input: FactWaveInput, interner: StringInterner }

/// Pre-builds an `n`-node fact-wave chain input outside timed measurement.
mk_wave(n: int) -> WaveInputHandle {
  sp = span_synthetic();
  z = digest_zero();
  built = loop i {
    initial .seeds: [SpecFactSeed] = [];
    initial .edges: [LiveSpecEdge] = [];
    while i < n;
    eff = ExternalEffects(reads_external: false, writes_external: i == 0);
    fs = if i == 0 {
      FactSummary(
        effects: eff,
        reads_order_dependent_external: false,
        writes_non_keypath_external: false,
        taints: [],
        capability_grants: [],
        facets: [],
      )
    } else { fact_summary_empty() };
    s = SpecFactSeed(
      id: #base(DefId(raw: i)),
      source_def: DefId(raw: i),
      canonical_hash: CanonicalSpecHash(digest: z),
      local_fact_digest: z,
      local_facts: fs,
      merged_keys: [],
      is_cryptosafe: false,
      clears_taints: false,
      has_pe_barrier: i == 0,
      span: sp,
    );
    seeds' = seeds.push(s);
    edges' = if i > 0 then edges.push(
      LiveSpecEdge(caller: #base(DefId(raw: i)), callee: #base(DefId(raw: i - 1))),
    ) else edges;
  };
  WaveInputHandle(
    input: FactWaveInput(seeds: built.seeds, live_edges: built.edges, upstream_pruned_edges: 0, guards: []),
    interner: interner_new(),
  )
}

/// Linear `O(V + E)` quiescent fact-wave solver workload.
run_fact_wave_linear(h: WaveInputHandle) -> int = match run_fact_waves(
  h.input,
  h.interner,
  stage_limits_default(),
) {
  #err(_) -> -1,
  #ok(rep) -> rep.settled.len,
};

/// Unused package entry point.
main() -> int = 0;
";

const SCALING_LOOKUP_ENTRY: &str = "\
import hash.digest.{digest_zero};
import resolve.model.{DefId};
import stage.fact_wave.{FactWaveReport, SettledSpecFacts, fact_wave_report_get};
import stage.p2_core.check_types.{ExternalEffects, FactSummary, fact_summary_empty};
import stage.spec_dedup.{CanonicalSpecHash, CanonicalSpecId, canonical_spec_id_key};

struct ReportHandle { report: FactWaveReport, target_id: CanonicalSpecId }

/// Pre-builds an `n`-entry settled [FactWaveReport] outside timed measurement (zero closures in module).
mk_report(n: int) -> ReportHandle {
  z = digest_zero();
  eff_w = ExternalEffects(reads_external: false, writes_external: true);
  fs_w = FactSummary(
    effects: eff_w,
    reads_order_dependent_external: false,
    writes_non_keypath_external: false,
    taints: [],
    capability_grants: [],
    facets: [],
  );
  built = loop i {
    initial .settled: [SettledSpecFacts] = [];
    initial .idx: Map(int, int) = Map();
    while i < n;
    cid = #base(DefId(raw: i));
    f = if i == n - 1 then fs_w else fact_summary_empty();
    entry = SettledSpecFacts(
      id: cid,
      canonical_hash: CanonicalSpecHash(digest: z),
      local_fact_digest: z,
      effects: f.effects,
      facts: f,
      settled_digest: z,
      scc_rank: 0,
    );
    settled' = settled.push(entry);
    idx' = idx.set(canonical_spec_id_key(cid), i);
  };
  rep = FactWaveReport(
    settled: built.settled,
    index_by_id: built.idx,
    waves_run: 1,
    pe_barriers_drained: 0,
    iterable_sccs_solved: 0,
    nodes_propagated: n,
    pruned_edges_severed: 0,
    guard_decisions: [],
    zero_overhead_fast_path: false,
    barrier_quiescence_verified: true,
    wave_digest: z,
  );
  ReportHandle(report: rep, target_id: #base(DefId(raw: n - 1)))
}

/// Logarithmic `O(log n)` zero-allocation settled-report lookup workload.
run_fact_wave_lookup_o1(h: ReportHandle) -> int = match fact_wave_report_get(h.report, h.target_id) {
  #none -> 0,
  sf -> if sf.effects.writes_external then 1 else 0,
};

/// Unused package entry point.
main() -> int = 0;
";

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Res<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!(
            "zed_r8_port_stage_p2_scale_{label}_{}_{id}",
            std::process::id()
        );
        let dir = std::env::temp_dir().join(name);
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

fn walk_zed_files(root: &Path) -> Res<Vec<PathBuf>> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for ent in fs::read_dir(&dir)? {
            let path = ent?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "zed") {
                out.push(path.strip_prefix(root)?.to_path_buf());
            }
        }
    }
    out.sort();
    Ok(out)
}

fn compile_scaling_jit(label: &str, entry_src: &str) -> Res<(CompiledUnit, JitModule)> {
    let tmp = TempDirGuard::new(label)?;
    fs::write(tmp.path().join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    for pkg in SELFHOST_PKGS {
        let src_root = selfhost.join(pkg);
        if !src_root.exists() {
            continue;
        }
        let dst_root = tmp.path().join(pkg);
        for rel in walk_zed_files(&src_root)? {
            let dst = dst_root.join(&rel);
            fs::create_dir_all(dst.parent().ok_or("missing parent dir")?)?;
            fs::copy(src_root.join(&rel), dst)?;
        }
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    let pkg_cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg_cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(label, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn func_id(unit: &CompiledUnit, name: &str) -> Res<FuncId> {
    let sym = unit.interner.get(name).ok_or("missing entry symbol")?;
    let index = unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .funcs
        .values()
        .position(|f| f.name == sym)
        .ok_or("missing residual function")?;
    Ok(FuncId(u32::try_from(index)?))
}

fn call_i64(
    jit: &JitModule,
    func: FuncId,
    rt: &mut RtContext,
    arg: &OwnedWord,
    failed: &mut bool,
) -> i64 {
    let Ok(value) = jit.call_func_owned(func, rt, &[arg]) else {
        *failed = true;
        return 0;
    };
    let observed = value
        .as_ref(&rt.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or_else(|| {
            *failed = true;
            0
        });
    if rt.heap.release(value).is_err() {
        *failed = true;
    }
    black_box(observed)
}

#[test]
fn pinned_stage_p2_scaling() -> TestRes {
    let (pe_unit, pe_jit) = compile_scaling_jit("stage_p2_pe_scaling", SCALING_PE_ENTRY)?;
    let (wave_unit, wave_jit) = compile_scaling_jit("stage_p2_wave_scaling", SCALING_WAVE_ENTRY)?;
    let (lookup_unit, lookup_jit) =
        compile_scaling_jit("stage_p2_lookup_scaling", SCALING_LOOKUP_ENTRY)?;
    let mut rt = RtContext::default();

    let mk_dag = func_id(&pe_unit, "mk_dag")?;
    let mk_wave = func_id(&wave_unit, "mk_wave")?;
    let mk_report = func_id(&lookup_unit, "mk_report")?;

    // All 1x and 8x fixtures constructed strictly outside measured closures.
    let dag_small = pe_jit.call_func_owned(mk_dag, &mut rt, &[&OwnedWord::int(64)])?;
    let dag_large = pe_jit.call_func_owned(mk_dag, &mut rt, &[&OwnedWord::int(512)])?;
    let dag_q_small = pe_jit.call_func_owned(mk_dag, &mut rt, &[&OwnedWord::int(16)])?;
    let dag_q_large = pe_jit.call_func_owned(mk_dag, &mut rt, &[&OwnedWord::int(128)])?;
    let wave_small = wave_jit.call_func_owned(mk_wave, &mut rt, &[&OwnedWord::int(64)])?;
    let wave_large = wave_jit.call_func_owned(mk_wave, &mut rt, &[&OwnedWord::int(512)])?;
    let rep_small = lookup_jit.call_func_owned(mk_report, &mut rt, &[&OwnedWord::int(64)])?;
    let rep_large = lookup_jit.call_func_owned(mk_report, &mut rt, &[&OwnedWord::int(512)])?;

    let specs: &[(&str, u8, usize, [&OwnedWord; 2], u8)] = &[
        ("run_pe_barrier_linear", 0, 64, [&dag_small, &dag_large], 0),
        ("run_fact_wave_linear", 1, 64, [&wave_small, &wave_large], 0),
        (
            "run_fact_wave_lookup_o1",
            2,
            64,
            [&rep_small, &rep_large],
            1,
        ),
        (
            "run_pe_barrier_quadratic",
            0,
            16,
            [&dag_q_small, &dag_q_large],
            2,
        ),
    ];

    for &(name, which_jit, small_n, inputs, kind) in specs {
        let (unit, jit) = match which_jit {
            0 => (&pe_unit, &pe_jit),
            1 => (&wave_unit, &wave_jit),
            _ => (&lookup_unit, &lookup_jit),
        };
        let func = func_id(unit, name)?;
        let mut failed = false;
        let run = check_scaling(
            name,
            small_n,
            3,
            |n| inputs[usize::from(n != small_n)],
            |arg| call_i64(jit, func, &mut rt, arg, &mut failed),
        );
        assert!(!failed, "[{name}] benchmark entry failed during sampling");
        if kind == 2 {
            assert!(
                matches!(run, Err(BenchError::WorkLimitExceeded { .. })),
                "[{name}] quadratic control did not fail with WorkLimitExceeded: {run:?}"
            );
            continue;
        }
        let report = run?;
        if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
            assert_eq!(report.metric, WorkMetric::RetiredInstructions);
        }
        if kind == 0 {
            report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
            report.assert_bytes(BytesExpectation::MustAllocate)?;
            assert!(
                report.work_ratio <= 9.0,
                "[{name}] work ratio {:.3}x > 9.0x",
                report.work_ratio
            );
            // Persistent-vector (`PVec` branching=32) scheduler updates are `O((V + E) log V)`:
            // enforce the `< 10.5x` `O(n log n)` bytes cap while keeping work strictly `<= 9.0x`.
            assert!(
                report.bytes_ratio.is_some_and(|r| r < 10.5),
                "[{name}] bytes ratio {:?} >= 10.5x",
                report.bytes_ratio
            );
            if name == "run_fact_wave_linear" {
                let alloc_ctrl = report.assert_bytes(BytesExpectation::ExpectZero);
                assert!(
                    matches!(alloc_ctrl, Err(BenchError::UnexpectedAllocation { .. })),
                    "allocation negative control did not fail closed: {alloc_ctrl:?}"
                );
            }
        } else {
            // `Map(int, int).get` is an AVL-balanced `PMap` lookup (`O(log n)`, <= 2.0x, 0 B).
            report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
            report.assert_bytes(BytesExpectation::ExpectZero)?;
        }
    }

    for word in [
        dag_small,
        dag_large,
        dag_q_small,
        dag_q_large,
        wave_small,
        wave_large,
        rep_small,
        rep_large,
    ] {
        rt.heap.release(word).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "leaked RtHeap after scaling");
    Ok(())
}
