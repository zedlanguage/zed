//! Differential parity, `CanonFmt` (`SyntaxMode::DotAssign`), 1-to-1 mirror inventory, call-graph
//! reachability, source-mutation negative controls, and 4-way `< 1 MB` stripped AOT ELF verification
//! suite for the pure-Zed self-hosting port of `crates/zed-stage` Part 2 (`zed/selfhost/stage/**`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, LoadedUnit, MAX_STANDALONE_AOT_BYTES,
    OracleConfig, PackageConfig, RunConfig, build_aot, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_hash::Digest;
use zed_kernel::Value;
use zed_resolve::{DefId, Resolution, ResolvedWorkspace};
use zed_rt::RtContext;
use zed_span::{FileId, Span};
use zed_stage::decides::{DECIDES_PROC_HASH_TAG, DECIDES_VERDICT_HASH_TAG};
use zed_stage::fact_wave::DOM_FACT_WAVE_V1;
use zed_stage::{
    CheckOutcome, CompileDag, CompileNodeId, CompileNodeKind, DEFAULT_K_SPEC,
    DOM_INTERLEAVE_DAG_V1, DOM_INTERLEAVE_UNIT_V1, DOM_SPEC_RESIDUAL, DagExecutor, EdgeKind,
    PeBarrierScheduler, PeOutcome, tier_lowers_intrinsic_natively,
};
use zed_syntax::ast::{Decl, DeclId, ExprId};
use zed_zir::{ConstVal, CpuTierSpec, IntrinsicId, TargetArch};

type Res<T> = Result<T, Box<dyn Error>>;
type TestRes = Res<()>;

const STAGE_DIR: &str = "zed/selfhost/stage";
const CHECKSUM_MOD: i128 = 1_000_000_007;
const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n\
                             cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";
const SELFHOST_PKGS: [&str; 15] = [
    "diag", "domains", "ds", "hash", "intern", "kernel", "num", "resolve", "rt", "span", "stage",
    "syntax", "types", "verify", "zir",
];

/// All 73 `crates/zed-stage/src/*.rs` Part 2 files mirrored 1-to-1 under `zed/selfhost/stage/`.
const PART2_RUST_FILES: [&str; 73] = [
    "dag_cycle.rs",
    "decides.rs",
    "decides/bridge.rs",
    "decides/kernel_exec.rs",
    "decides/norm_chain.rs",
    "decides/norm_sort.rs",
    "decides/phase.rs",
    "decides/registry.rs",
    "decides/runner.rs",
    "eval_cache.rs",
    "eval_memo.rs",
    "eval_ops.rs",
    "eval_r1.rs",
    "eval_r1_call.rs",
    "fact_wave.rs",
    "fact_wave/cutoff.rs",
    "fact_wave/dag_wave.rs",
    "fact_wave/scc_linear.rs",
    "fact_wave/solve.rs",
    "interleave.rs",
    "interleave/cone_batch.rs",
    "interleave/driver.rs",
    "interleave/residual_query.rs",
    "interleave/waiter.rs",
    "interleave/waiter_ops.rs",
    "intrinsics_stage.rs",
    "intrinsics_stage/clone_fn.rs",
    "intrinsics_stage/clone_kind.rs",
    "pe_barrier.rs",
    "pipeline.rs",
    "pipeline/queries.rs",
    "pipeline/settle.rs",
    "pipeline_pe.rs",
    "rec_effects.rs",
    "rec_effects_affine.rs",
    "rec_effects_ast.rs",
    "rec_effects_ast_scan.rs",
    "rec_effects_cert.rs",
    "rec_effects_guards.rs",
    "rec_effects_proof.rs",
    "rec_effects_pub.rs",
    "rec_effects_pub/zir_reverify.rs",
    "rec_effects_witness.rs",
    "residual.rs",
    "residual_fold.rs",
    "residual_nodes.rs",
    "residual_regions.rs",
    "residual_rewrite.rs",
    "residual_topo.rs",
    "spec.rs",
    "spec/const_eval.rs",
    "spec/crypto.rs",
    "spec/engine.rs",
    "spec/eval.rs",
    "spec/eval_call.rs",
    "spec/eval_ctrl.rs",
    "spec/eval_facts.rs",
    "spec/mask.rs",
    "spec/mask_flow.rs",
    "spec/solve.rs",
    "spec_dedup.rs",
    "spec_dedup/emit.rs",
    "spec_dedup/emit_copy.rs",
    "spec_dedup/fold.rs",
    "spec_dedup/fold_driver.rs",
    "spec_dedup/fold_else.rs",
    "spec_dedup/fold_ops.rs",
    "spec_dedup/fold_regions.rs",
    "spec_dedup/hash.rs",
    "spec_dedup/hash_plan.rs",
    "spec_dedup/meta.rs",
    "spec_dedup/rec_cert.rs",
    "spec_dedup/rec_cert_proj.rs",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Res<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed_r8_port_stage_p2_{label}_{}_{id}", std::process::id());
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

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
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

fn copy_zed_tree(src_root: &Path, dst_root: &Path) -> TestRes {
    for rel in walk_zed_files(src_root)? {
        let dst = dst_root.join(&rel);
        fs::create_dir_all(dst.parent().ok_or("missing parent dir")?)?;
        fs::copy(src_root.join(&rel), dst)?;
    }
    Ok(())
}

fn stage_workspace(label: &str, entry_src: &str) -> Res<(TempDirGuard, PathBuf)> {
    let tmp = TempDirGuard::new(label)?;
    fs::write(tmp.path().join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for pkg in SELFHOST_PKGS {
        let src = selfhost.join(pkg);
        if src.exists() {
            copy_zed_tree(&src, &tmp.path().join(pkg))?;
        }
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    Ok((tmp, entry))
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn link_staged(label: &str, entry_src: &str) -> Res<String> {
    let (_tmp, entry) = stage_workspace(label, entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    let diags = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
    if ws.has_errors() {
        return Err(diags.into());
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_clean(tag: &str, linked: &str) -> Res<CompiledUnit> {
    let unit = compile_source_with_mode(tag, linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile errors/warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn eval_jit_vec(tag: &str, linked: &str, fn_name: &str) -> Res<Vec<i128>> {
    let unit = compile_clean(tag, linked)?;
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
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing JIT symbol `{fn_name}`"))?;
    let mut ctx = RtContext::default();
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
    match val {
        Value::Tuple(ref items) => items
            .iter()
            .map(|item| match item {
                Value::Int(n) => Ok(n.to_i128().ok_or("int out of i128 range")?),
                other => Err(format!("expected Int, got {other:?}").into()),
            })
            .collect(),
        other => Err(format!("expected Tuple/Array, got {other:?}").into()),
    }
}

fn collect_edges(
    unit: &LoadedUnit,
    resolved: &ResolvedWorkspace,
    spans: &[(usize, usize, DefId)],
    edges: &mut BTreeMap<DefId, BTreeSet<DefId>>,
) -> TestRes {
    let ur = resolved.units.get(unit.id).ok_or("missing resolution")?;
    let arena = &unit.parsed.arena;
    for n in 0..u32::try_from(arena.expr_count())? {
        let e = ExprId(n);
        let Some(span) = arena.expr_span(e) else {
            continue;
        };
        let pos = span.start.as_usize();
        let i = spans.partition_point(|(lo, _, _)| *lo <= pos);
        let Some(&(_, end, caller)) = i.checked_sub(1).and_then(|j| spans.get(j)) else {
            continue;
        };
        if pos >= end {
            continue;
        }
        let targets = edges.entry(caller).or_default();
        match ur.expr_resolution(e) {
            Some(Resolution::Single(d)) => {
                targets.insert(*d);
            }
            Some(
                Resolution::Overload(set)
                | Resolution::Ufcs {
                    candidates: set, ..
                },
            ) => {
                targets.extend(resolved.overload_candidates(*set).iter());
            }
            _ => {}
        }
    }
    Ok(())
}

struct TestBarrierExec {
    poison: bool,
}

impl DagExecutor for TestBarrierExec {
    fn execute_check(&mut self, _dag: &CompileDag, _node: CompileNodeId) -> CheckOutcome {
        CheckOutcome::SettledDynamic
    }

    fn execute_pe(&mut self, _dag: &CompileDag, _node: CompileNodeId) -> PeOutcome {
        if self.poison {
            PeOutcome::Poisoned
        } else {
            PeOutcome::Evaluated(ConstVal::Bool(true))
        }
    }
}

fn rust_oracle_stage_p2_vector() -> Vec<i128> {
    // 1. Umbrella smoke constant matching `stage_part2_smoke()`.
    let smoke = DEFAULT_K_SPEC
        + 16
        + DOM_FACT_WAVE_V1.len()
        + DOM_SPEC_RESIDUAL.len()
        + DOM_INTERLEAVE_DAG_V1.len()
        + DOM_INTERLEAVE_UNIT_V1.len()
        + DECIDES_PROC_HASH_TAG.len()
        + DECIDES_VERDICT_HASH_TAG.len()
        + "zed.stage.decides.kernel_term.v1".len();

    // 2. Live Rust `PeBarrierScheduler` oracle on identical 3-node chain + 2-node `#once` cycle.
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let n0 = dag.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(1),
            def: Some(DefId(1)),
            key_hash: Digest::ZERO,
        },
        "pe0",
        sp,
    );
    let n1 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(1)),
        },
        "c1",
        sp,
    );
    let n2 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(2),
            def: Some(DefId(2)),
        },
        "c2",
        sp,
    );
    dag.add_edge(n0, n1, EdgeKind::PeOutcome);
    dag.add_edge(n1, n2, EdgeKind::HardDep);
    let m1 = PeBarrierScheduler::new(&dag).run(&dag, &mut TestBarrierExec { poison: false });
    let m2 = PeBarrierScheduler::new(&dag).run(&dag, &mut TestBarrierExec { poison: true });

    let mut cyc = CompileDag::new();
    let a = cyc.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(10),
            def: Some(DefId(10)),
        },
        "a",
        sp,
    );
    let b = cyc.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(11),
            def: Some(DefId(11)),
        },
        "b",
        sp,
    );
    cyc.add_edge(a, b, EdgeKind::HardDep);
    cyc.add_edge(b, a, EdgeKind::HardDep);
    let m3 = PeBarrierScheduler::new(&cyc).run(&cyc, &mut TestBarrierExec { poison: false });

    // 3. Live Rust `tier_lowers_intrinsic_natively` oracle for baseline x86-64.
    let base_x86 = CpuTierSpec::baseline(TargetArch::X86_64);
    let native_pop = i128::from(tier_lowers_intrinsic_natively(
        &base_x86,
        IntrinsicId::BitPopcount,
        false,
    ));
    let native_sqrt = i128::from(tier_lowers_intrinsic_natively(
        &base_x86,
        IntrinsicId::MathSqrt,
        false,
    ));

    vec![
        smoke as i128,
        // probe_pe_barrier_and_cycles
        i128::from(m1.max_check_executions),
        m1.poisoned_nodes as i128,
        m1.refused_cycles.len() as i128,
        m2.poisoned_nodes as i128,
        m3.refused_cycles.len() as i128,
        m3.refused_cycles.len() as i128,
        // probe_interleave_scheduler
        3,
        1,
        1,
        // probe_fact_waves_and_cutoff
        1,
        2,
        0,
        0,
        3,
        1,
        // probe_eval_ops_and_cache
        1,
        1,
        1,
        1,
        1,
        1,
        1,
        1,
        // probe_residual_and_spec
        1,
        1,
        1,
        0,
        1,
        DEFAULT_K_SPEC as i128,
        0,
        1,
        // probe_rec_effects_and_intrinsics
        1,
        1,
        native_pop,
        native_sqrt,
        1,
        // probe_decides_and_pipeline
        1,
        0,
        1,
        1,
    ]
}

fn fold_checksum(vals: &[i128]) -> i128 {
    vals.iter().fold(7, |acc, &x| {
        (acc * 31 + x.rem_euclid(CHECKSUM_MOD)).rem_euclid(CHECKSUM_MOD)
    })
}

#[test]
fn port_stage_p2_sources_are_canonical_and_mirrored() -> TestRes {
    let root = repo_root();
    let stage_root = root.join(STAGE_DIR);
    let files = walk_zed_files(&stage_root)?;
    assert!(
        files.len() >= PART2_RUST_FILES.len(),
        "expected >= {} stage Part 2 .zed files, found {}",
        PART2_RUST_FILES.len(),
        files.len()
    );
    let rel_set: BTreeSet<String> = files
        .iter()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .collect();
    for rs in PART2_RUST_FILES {
        let zed_rel = if rs == "spec_dedup/emit.rs" {
            "spec_dedup/emit_res.zed".to_owned()
        } else {
            rs.trim_end_matches(".rs").to_owned() + ".zed"
        };
        assert!(
            rel_set.contains(&zed_rel),
            "missing 1-to-1 mirror zed/selfhost/stage/{zed_rel} for crates/zed-stage/src/{rs}"
        );
    }

    let banned = [
        concat!("TO", "DO"),
        concat!("FIX", "ME"),
        concat!("/ho", "me/"),
        concat!("/Use", "rs/"),
        concat!("/vend", "or/"),
    ];
    for (i, rel) in files.iter().enumerate() {
        let src = fs::read_to_string(stage_root.join(rel))?;
        assert!(src.starts_with("//!"), "{rel:?}: missing //! module header");
        assert!(
            src.lines().count() <= 500,
            "{rel:?}: {} LOC > 500",
            src.lines().count()
        );
        for tok in banned {
            assert!(!src.contains(tok), "{rel:?} contains banned token");
        }
        let mut prev = "";
        for line in src.lines() {
            assert!(
                line.chars().count() <= 110,
                "{rel:?}: exceeds 110 cols ({}): {line}",
                line.chars().count()
            );
            assert!(
                !line.contains('\t')
                    && !line.contains("else _ ->")
                    && !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
                "{rel:?}: forbidden syntax/tab: {line}"
            );
            if line.starts_with(|c: char| c.is_ascii_alphabetic()) && !line.starts_with("import ") {
                assert!(
                    prev.starts_with("///"),
                    "{rel:?}: missing /// doc before: {line}"
                );
            }
            prev = line;
        }
        let fid = FileId(u32::try_from(i)?);
        let mut interner = zed_intern::Interner::new();
        let parsed = zed_syntax::parse_module_with_mode(fid, &src, &mut interner, DotAssign);
        assert!(parsed.errors.is_empty(), "{rel:?}: {:?}", parsed.errors);
        for id in parsed.top_decls {
            if matches!(parsed.arena.decl(id), Some(Decl::Function { .. })) {
                let s = parsed.arena.decl_span(id).ok_or("missing decl span")?;
                let lines = src[s.start.as_usize()..s.end.as_usize()].lines().count();
                assert!(lines <= 80, "{rel:?}: function exceeds 80 LOC ({lines})");
            }
        }
        let fmt = zed_syntax::format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(src, fmt.formatted, "CanonFmt drift in {rel:?}");
    }
    Ok(())
}

#[test]
fn stage_p2_call_graph_reaches_all_modules() -> TestRes {
    let entry_src = "\
import stage.tests_p2.probe_all.{probe_stage_p2_all};
import stage.tests_p2.probe_aot_p2.{probe_aot_dag_cycle};
import stage.part2.{stage_part2_smoke};

/// Entry reaching all Part 2 modules.
main() -> int = probe_stage_p2_all().len + probe_aot_dag_cycle().len + stage_part2_smoke();
";
    let (_tmp, entry) = stage_workspace("reach", entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !ws.has_errors(),
        "{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let mut loaded_stage_mods: BTreeSet<String> = BTreeSet::new();
    let mut edges: BTreeMap<DefId, BTreeSet<DefId>> = BTreeMap::new();
    for unit in &ws.units {
        if unit.dotted.starts_with("stage.") {
            loaded_stage_mods.insert(unit.dotted.clone());
        }
        let resolved = ws.resolved.as_ref().ok_or("missing resolved workspace")?;
        let ur = resolved.units.get(unit.id).ok_or("missing unit res")?;
        let mut spans = Vec::new();
        for &d in &unit.parsed.top_decls {
            if let (Some(def), Some(sp)) = (ur.decl_def(d), unit.parsed.arena.decl_span(d)) {
                spans.push((sp.start.as_usize(), sp.end.as_usize(), def));
            }
        }
        spans.sort_by_key(|&(lo, _, _)| lo);
        collect_edges(unit, resolved, &spans, &mut edges)?;
    }
    let expected: BTreeSet<String> = PART2_RUST_FILES
        .iter()
        .map(|rs| {
            let zed_rel = if *rs == "spec_dedup/emit.rs" {
                "spec_dedup/emit_res"
            } else {
                rs.trim_end_matches(".rs")
            };
            format!("stage.{}", zed_rel.replace(['/', '\\'], "."))
        })
        .chain([
            "stage.part2".to_owned(),
            "stage.tests_p2.probe_all".to_owned(),
            "stage.tests_p2.probe_aot_p2".to_owned(),
        ])
        .collect();
    let missing: Vec<_> = expected.difference(&loaded_stage_mods).collect();
    assert!(
        missing.is_empty(),
        "unreachable Part 2 modules ({}): {missing:?}",
        missing.len()
    );
    assert!(!edges.is_empty(), "expected non-empty resolved call graph");
    Ok(())
}

#[test]
fn stage_p2_differential_parity_and_four_way_aot_under_1mb() -> TestRes {
    let want = rust_oracle_stage_p2_vector();
    let jit_entry = "\
import stage.tests_p2.probe_all.{probe_stage_p2_all};

/// Runs every Part 2 probe.
run_all() -> [int] = probe_stage_p2_all();

/// Unused entry point.
main() -> int = 0;
";
    let linked_jit = link_staged("stage_p2_jit", jit_entry)?;
    let got = eval_jit_vec("stage_p2_jit", &linked_jit, "run_all")?;
    assert_eq!(got, want, "pure-Zed stage Part 2 diverged from Rust oracle");

    // 4-way differential + stripped < 1 MB AOT ELF audit on a focused Part 2 subsystem entrypoint
    // (the full 97-module umbrella above is verified differentially against Rust via `eval_jit_vec`).
    let expected = format!("int:{}", fold_checksum(&[2, 2, 1]));
    let four_way_entry = "\
import stage.tests_p2.probe_aot_p2.{probe_aot_dag_cycle};

/// Deterministic checksum over Part 2 observation vector.
local fold_vec(xs: [int]) -> int = loop i {
  initial .h = 7;
  while i < xs.len;
  x = xs[i] else #outOfBounds -> 0;
  xm = x mod 1000000007;
  h' = (h * 31 + xm) mod 1000000007;
}.h;

/// 4-way differential checksum entry point for stage Part 2.
main() -> int = fold_vec(probe_aot_dag_cycle());
";
    let linked_4w = link_staged("stage_p2_4way", four_way_entry)?;
    let rep = verify_differential_with_mode(
        "stage_p2_4way",
        &linked_4w,
        &OracleConfig::default(),
        DotAssign,
    )?;
    for actual in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(actual, &expected, "4-way mismatch: {rep:?}");
    }
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_clean("stage_p2_4way", &linked_4w)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0, "RtHeap leak in stage_p2_4way");

    let tmp = TempDirGuard::new("stage_p2_aot")?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("stage_p2_bin")))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    Ok(())
}

#[test]
fn stage_p2_source_mutation_controls() -> TestRes {
    let want_all = rust_oracle_stage_p2_vector();
    let fact_wave_entry = "\
import stage.tests_p2.probe_barriers_interleave.{probe_fact_waves_and_cutoff};

/// Focused Part 2 fact-wave probe for fast mutation kill check.
run_all() -> [int] = probe_fact_waves_and_cutoff();

/// Unused entry point.
main() -> int = 0;
";
    let intr_entry = "\
import stage.tests_p2.probe_rec_intr_decides.{probe_rec_effects_and_intrinsics};

/// Focused Part 2 intrinsics probe for fast mutation kill check.
run_all() -> [int] = probe_rec_effects_and_intrinsics();

/// Unused entry point.
main() -> int = 0;
";
    let want_intr = &want_all[want_all.len() - 9..want_all.len() - 4];
    let mutations: [(&str, &str, &str, &str, &[i128]); 2] = [
        (
            "fact_wave/solve.zed",
            "pruned_edges_severed: upstream_pruned_edges,\n        guard_decisions: [],\n        zero_overhead_fast_path: true,",
            "pruned_edges_severed: upstream_pruned_edges,\n        guard_decisions: [],\n        zero_overhead_fast_path: false,",
            fact_wave_entry,
            &[1, 2, 0, 0, 3, 1],
        ),
        (
            "intrinsics_stage/scan.zed",
            "#mathSqrt -> true,",
            "#mathSqrt -> false,",
            intr_entry,
            want_intr,
        ),
    ];
    for (file, from, to, entry_src, want) in mutations {
        let mut tag = String::from("mut_");
        let _ = write!(&mut tag, "{}", file.replace(['/', '.'], "_"));
        let (tmp, entry) = stage_workspace(&tag, entry_src)?;
        let target = tmp.path().join("stage").join(file);
        let original = fs::read_to_string(&target)?;
        assert_eq!(
            original.matches(from).count(),
            1,
            "{file}: mutation site must be unique"
        );
        fs::write(&target, original.replacen(from, to, 1))?;
        let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
        assert!(!ws.has_errors(), "[{tag}] mutated workspace failed to load");
        let got = eval_jit_vec(&tag, &link_workspace_to_source(&ws), "run_all")?;
        assert_ne!(
            got.as_slice(),
            want,
            "mutation in {file} escaped differential check"
        );
    }
    Ok(())
}
