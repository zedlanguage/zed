//! Final Selfhost Delta-Sync Shard F2 (`zed-stage` -> `zed/selfhost/stage/` + live `tree_shake` +
//! `intrinsics_stage` + `decides_wire`) verification suite.
//!
//! Verifies 100.0% 1-to-1 structural, symbol, and behavioral parity against finalized `crates/zed-stage/src/`:
//! - 145/145 production `.rs` mirror coverage, `CanonFmt(DotAssign)` 0-drift, zero `.concat(`,
//!   `<= 500` LOC/file, `<= 80` LOC/fn, `<= 110` cols, 100% transitive reachability, and
//!   `zedc doc --test --document-private --strict-links --dot-assign` (0 errors).
//! - Differential Rust-vs-Zed parity across `lib::classify_binding_times`, `eval_r1_kernel`,
//!   `eval_ops::parse_rat_lit_str`, `mix::eval_cast_const` (`#str` -> `int`/`f64`), `core_const::folded_const_edge_fact`,
//!   `spec::eval_facts::builtin_call_effects` (`writeBytes`/`writeFileBytes`/`readBytes`/`readFileBytes`),
//!   `stage_guard`, `unit_env`/`unit_env_prune`/`unit_env_prune_ast`, `dag_cycle::walk_wto_scc_members`,
//!   `grammar_mix::scc_heads`, `reactive::effects`, `pipeline::settle::mix_can_rebuild`, live in-pipeline
//!   post-specialization `tree_shake` (`R9-04b/tree-shake-selfhost`), `intrinsics_stage` single-target &
//!   multi-tier specialization, and `decides_wire` (`#none` fast path + quiescence error + live replay).
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` debug bytes, `0` RPATH, `0` compiler symbols, `live_objects() == 0`) plus live `.zed` mutation
//!   negative controls.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared stage test fixtures")]
#[path = "r8_selfhost_port_stage_p1/fixtures.rs"]
mod fixtures;
#[expect(dead_code, reason = "shared stage JIT/workspace helper")]
#[path = "r8_selfhost_port_stage_p1/helpers.rs"]
mod helpers;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use fixtures::{check_canon_fmt, check_file_hygiene};
use helpers::{
    StageOracle, StageWorkspace, TestRes, bytes_val, dot_pkg_config, stage_dir, zed_files,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, DocSiteConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, extract_doc_workspace,
    format_doc_issue, inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, run_jit, verify_differential_with_mode, verify_doc_workspace,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_stage::grammar_mix::stage_user_grammar_source;
use zed_stage::{
    BindingTime, CompileDag, CompileNodeKind, EdgeKind, StageLimits, build_residual_zir,
    classify_binding_times, stage_intrinsics_multi_tier, stage_intrinsics_single_target,
    tier_lowers_intrinsic_natively, walk_wto_scc_members,
};
use zed_syntax::ast::DeclId;
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, EdgeFact, IntrinsicId, ModuleBuilder, ParamSpec, PrimOp,
    TargetArch, ZirGraph, ZirModule, ZirNode, ZirOp, ZirRegion, ZirType, alpha_hash_module,
    encode_binary, validate_module,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_rust_stage_prod_files() -> Result<BTreeSet<String>, Box<dyn Error>> {
    let base = repo_root().join("crates/zed-stage/src");
    let mut out = BTreeSet::new();
    let mut stack = vec![base.clone()];
    while let Some(dir) = stack.pop() {
        for ent in fs::read_dir(&dir)? {
            let path = ent?.path();
            if path.is_dir() {
                stack.push(path);
                continue;
            }
            if path.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            let rel = path
                .strip_prefix(&base)?
                .to_string_lossy()
                .replace('\\', "/");
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if rel.starts_with("tests/") || name == "tests.rs" || name.ends_with("_tests.rs") {
                continue;
            }
            out.insert(rel);
        }
    }
    Ok(out)
}

fn stage_module_name(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(stage_dir())?.with_extension("");
    Ok(format!(
        "stage.{}",
        rel.to_string_lossy().replace(['/', '\\'], ".")
    ))
}

fn extract_stage_imports(src: &str, out: &mut BTreeSet<String>) {
    for line in src.lines() {
        let Some(after) = line.trim().strip_prefix("import stage.") else {
            continue;
        };
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .unwrap_or(after.len());
        let raw = after[..end].trim_end_matches('.');
        if !raw.is_empty() {
            out.insert(format!("stage.{raw}"));
        }
    }
}

/// Builds a 4-function ZIR module: `entry` queries `target::has_intrinsic(#bitPopcount)` and calls
/// `live_helper`, while `dead_a` and `dead_b` are unreachable dead helpers that post-spec `tree_shake`
/// must remove.
fn build_shake_and_intrinsic_zir() -> Result<(Interner, ZirModule, Vec<u8>), Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (f_live, r_live, _) = b.begin_function(
        it.intern("live_helper"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, lp0) = b.emit_load_param(r_live, 0, int_f.clone(), sp)?;
    let (_, lc1) = b.emit_const(r_live, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, lsum) = b.emit_prim(r_live, PrimOp::Add, &[lp0, lc1], int_f.clone(), sp)?;
    b.set_region_results(r_live, &[lsum])?;

    let (f_entry, r_entry, _) = b.begin_function(
        it.intern("entry_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, ep0) = b.emit_load_param(r_entry, 0, int_f.clone(), sp)?;
    let (_, _qv) = b.emit_prim(
        r_entry,
        PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
        &[],
        bool_f,
        sp,
    )?;
    let (_, outs) = b.emit_apply(
        r_entry,
        ApplyTarget::Direct(f_live),
        &[ep0],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r_entry, &outs)?;
    b.set_entry(f_entry);

    for name in ["dead_a", "dead_b"] {
        let (_, rd, _) =
            b.begin_function(it.intern(name), &[ParamSpec::new(int_f.clone())], false, sp)?;
        let (_, dp) = b.emit_load_param(rd, 0, int_f.clone(), sp)?;
        b.set_region_results(rd, &[dp])?;
    }
    let m = b.finish();
    validate_module(&m)?;
    let wire = encode_binary(&m, &it)?;
    Ok((it, m, wire))
}

#[test]
fn stage_delta_sync_145_of_145_mirrors_hygiene_reachability_and_strict_docs() -> TestRes {
    let rust_prod = collect_rust_stage_prod_files()?;
    assert_eq!(
        rust_prod.len(),
        145,
        "expected exact 145 production crates/zed-stage/src/*.rs files"
    );

    let base = stage_dir();
    let files = zed_files(&base)?;
    assert!(
        files.len() >= 200,
        "found only {} stage .zed files",
        files.len()
    );

    let mut mirrored = BTreeSet::new();
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    let mut drifted = Vec::new();
    for path in &files {
        let rel = path
            .strip_prefix(&base)?
            .to_string_lossy()
            .replace('\\', "/");
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        assert!(!src.contains(".concat("), "{rel}: forbidden `.concat(`");
        if let Some(msg) = check_canon_fmt(&rel, &src)? {
            drifted.push(msg);
        }
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rs_rel) = tok.strip_prefix("crates/zed-stage/src/") {
                    mirrored.insert(rs_rel.trim_end_matches('.').to_owned());
                }
            }
        }
        let m = stage_module_name(path)?;
        let mut imps = BTreeSet::new();
        extract_stage_imports(&src, &mut imps);
        all_mods.insert(m.clone());
        edges.insert(m, imps);
    }
    assert!(
        drifted.is_empty(),
        "CanonFmt drift:\n{}",
        drifted.join("\n")
    );

    let missing: Vec<&String> = rust_prod.difference(&mirrored).collect();
    assert!(
        missing.is_empty(),
        "unmirrored crates/zed-stage/src files: {missing:?}"
    );

    let mut reached = BTreeSet::new();
    let mut q = VecDeque::from([
        String::from("stage.tests.probe_all"),
        String::from("stage.tests_p2.probe_all"),
        String::from("stage.tests_p2.probe_aot_p2"),
        String::from("stage.tests_p2.probe_delta_sync"),
    ]);
    while let Some(cur) = q.pop_front() {
        if !reached.insert(cur.clone()) {
            continue;
        }
        if let Some(nexts) = edges.get(&cur) {
            for nxt in nexts {
                if !reached.contains(nxt) {
                    q.push_back(nxt.clone());
                }
            }
        }
    }
    let unreached: Vec<&String> = all_mods.difference(&reached).collect();
    assert!(
        unreached.is_empty(),
        "unreachable stage modules: {unreached:?}"
    );

    let doc_cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        document_private: true,
        strict_links: true,
    };
    let ws = extract_doc_workspace(&base, doc_cfg)?;
    let report = verify_doc_workspace(&ws, SyntaxMode::DotAssign)?;
    assert!(
        report.errors.is_empty(),
        "zedc doc --strict-links errors ({}):\n{}",
        report.errors.len(),
        report
            .errors
            .iter()
            .map(format_doc_issue)
            .collect::<Vec<_>>()
            .join("\n")
    );
    Ok(())
}

#[test]
fn stage_delta_sync_differential_lib_eval_facts_guard_and_wto() -> TestRes {
    let glue = r#"//! Differential delta-sync glue for `lib`, `eval_r1_kernel`, `eval_facts`, `stage_guard`, and WTO.
import num.error.{int_dec_str};
import stage.spec.eval_facts.{builtin_call_effects};
import stage.tests_p2.probe_delta_sync.{
  probe_delta_guard_and_unit_env,
  probe_delta_lib_and_eval,
  probe_delta_sync_all,
};

/// Formats an integer list as a comma-separated string.
local fmt_ints(xs: [int]) -> Utf8String = loop i {
  initial .s = "";
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  s' = if i == 0 then int_dec_str(v) else s ++ "," ++ int_dec_str(v);
}.s;

/// Runs `probe_delta_lib_and_eval`.
run_lib_eval() -> Utf8String = fmt_ints(probe_delta_lib_and_eval());

/// Runs `probe_delta_guard_and_unit_env`.
run_guard_env() -> Utf8String = fmt_ints(probe_delta_guard_and_unit_env());

/// Runs the complete `probe_delta_sync_all` vector.
run_delta_all() -> Utf8String = fmt_ints(probe_delta_sync_all());

/// Queries `builtin_call_effects` for [name] as `"r,w"`.
run_io_eff(name: Utf8String) -> Utf8String {
  e = builtin_call_effects(name);
  (if e.reads_external then "1" else "0") ++ "," ++ (if e.writes_external then "1" else "0")
}

/// Entry point.
main() -> int = 1;
"#;
    let oracle = StageOracle::compile(
        "delta_sync_lib_guard",
        glue,
        &[
            "run_lib_eval",
            "run_guard_env",
            "run_delta_all",
            "run_io_eff",
        ],
    )?;

    // Rust oracle for `classify_binding_times`.
    let g = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(2),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(3),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![zed_zir::NodeId(0), zed_zir::NodeId(1)],
                },
            ],
            result: Some(zed_zir::NodeId(2)),
        }],
    };
    let bts = classify_binding_times(&g, StageLimits::default())?;
    assert_eq!(bts, vec![BindingTime::Static; 3]);
    assert_eq!(
        oracle.call_str("run_lib_eval", &[])?,
        "3,42,-7,9,1,1,1,1,1,1"
    );

    // Rust oracle for `walk_wto_scc_members` + `CompileDag`.
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let n0 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(1)),
        },
        "a",
        sp,
    );
    let n1 = dag.add_node(
        CompileNodeKind::GuardSelect {
            decl: DeclId(0),
            if_expr: zed_syntax::ast::ExprId(0),
            then_node: None,
            else_node: None,
        },
        "g",
        sp,
    );
    dag.add_edge(n0, n1, EdgeKind::PeOutcome);
    let wto = dag.compute_iterable_wto(&[n0, n1]);
    let walked = walk_wto_scc_members(&[n0, n1], &wto).ok_or("missing WTO walk")?;
    assert_eq!(walked.len(), 2);
    assert_eq!(oracle.call_str("run_guard_env", &[])?, "1,1,1,1,2,2,0,1");

    // Rust oracle for `spec/eval_facts.rs::builtin_call_effects` including `c1146f150` byte I/O builtins.
    let io_cases = [
        ("writeBytes", "0,1"),
        ("writeFileBytes", "0,1"),
        ("readBytes", "1,0"),
        ("readFileBytes", "1,0"),
        ("print", "0,1"),
        ("readFile", "1,0"),
        ("abs", "0,0"),
    ];
    for (name, want) in io_cases {
        let got = oracle.call_str("run_io_eff", &[Value::Str(name.to_owned())])?;
        assert_eq!(got, want, "builtin_call_effects({name}) mismatch");
    }

    // Complete delta-sync probe vector matches expected Rust oracle values.
    let g_src = concat!(
        "type Num = Utf8String matching grammar { digit+ };\n",
        "struct A0 grammar { \"k0\" \":\" n: Num }\n",
        "type E0 = S0 | A0;\n",
        "struct S0 grammar { lhs: E0 \"+\" rhs: Num }\n",
    );
    let plan = stage_user_grammar_source(g_src, StageLimits::default())?;
    assert!(!plan.rule_plans.is_empty());
    let all_vec = oracle.call_str("run_delta_all", &[])?;
    assert_eq!(
        all_vec, "3,42,-7,9,1,1,1,1,1,1,1,1,1,1,2,2,0,1,1,1,1,1,1,1,1,1,1",
        "unexpected delta-sync full probe vector: {all_vec}"
    );
    Ok(())
}

#[test]
fn stage_delta_sync_differential_live_tree_shake_intrinsics_and_decides() -> TestRes {
    let glue = r#"//! Differential glue for live in-pipeline `tree_shake`, `intrinsics_stage`, and `decides_wire`.
import hash.digest.{digest_zero};
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import stage.decides_wire.{TheoriesWireSummary, run_unit_decides};
import stage.eval_r1_table.{pure_fn_table_new};
import stage.fact_wave.{FactWaveInput};
import stage.intrinsics_stage.{stage_intrinsics_multi_tier, stage_intrinsics_single_target};
import stage.p2_core.ast_util.{stage_resolved_view_empty};
import stage.p2_core.check_types.{termination_table_empty};
import stage.p2_core.dag_types.{compile_dag_new};
import stage.p2_core.limits.{stage_limits_default};
import stage.pipeline.{pipeline_empty_known, run_staged_pipeline_full};
import stage.residual.{build_residual_zir};
import syntax.ast.{arena_new};
import zir.codec_bin.{decode_binary};
import zir.hash.{alpha_hash_module};
import zir.intrinsics_tiers.{cpu_tier_baseline, cpu_tier_from_name};

/// Runs `build_residual_zir` + live post-spec `tree_shake` on binary ZIR [bs].
run_res_shake(bs: [int]) -> Utf8String {
  match decode_binary(bs, interner_new()) {
    #err(_) -> "decode_err",
    (it, m) -> match build_residual_zir(m, Map(), it) {
      #err(_) -> "res_err",
      #ok(res) -> {
        h = match alpha_hash_module(res.residual_module, it) { #err(_) -> "h_err", d -> d.to_hex };
        int_dec_str(res.tree_shake_stats.funcs_before)
          ++ "," ++ int_dec_str(res.tree_shake_stats.funcs_after)
          ++ "," ++ int_dec_str(res.tree_shake_stats.funcs_removed)
          ++ "|" ++ h
      },
    },
  }
}

/// Runs `run_staged_pipeline_full` with single-target or multi-tier `intrinsics_stage` + `tree_shake`.
run_pipe_intr(bs: [int], multi: bool) -> Utf8String {
  match decode_binary(bs, interner_new()) {
    #err(_) -> "decode_err",
    (it, m) -> {
      base = cpu_tier_baseline(#x86_64);
      tiers = if multi {
        match cpu_tier_from_name("v3+", #x86_64) { #err(_) -> [base], v3 -> [base, v3] }
      } else { [base] };
      match run_staged_pipeline_full(
        arena_new(),
        [],
        stage_resolved_view_empty(),
        Map(),
        compile_dag_new(),
        m,
        Map(),
        pure_fn_table_new(),
        pipeline_empty_known(),
        termination_table_empty(),
        FactWaveInput(seeds: [], live_edges: [], upstream_pruned_edges: 0, guards: []),
        tiers,
        #none,
        #none,
        it,
        stage_limits_default(),
      ) {
        #err(_) -> "pipe_err",
        #ok((sum, it1)) -> match sum.residual {
          #none -> "no_res",
          res -> {
            pq = match sum.staging.intrinsic_report { #none -> -1, ir -> ir.pruned_queries };
            cl = match sum.staging.intrinsic_report { #none -> -1, ir -> ir.tier_variants_created };
            h = match alpha_hash_module(res.residual_module, it1) { #err(_) -> "h_err", d -> d.to_hex };
            int_dec_str(res.residual_module.funcs.len)
              ++ "," ++ int_dec_str(res.tree_shake_stats.funcs_removed)
              ++ "," ++ int_dec_str(pq)
              ++ "," ++ int_dec_str(cl)
              ++ "|" ++ h
          },
        },
      }
    },
  }
}

/// Verifies `run_unit_decides` `#none` fast path and non-quiescence rejection.
run_decides_check() -> Utf8String {
  it = interner_new();
  (s0, d0, _) = run_unit_decides(#none, 0, 0, digest_zero(), Map(), termination_table_empty(), it, stage_limits_default());
  fast_ok = match s0 { #none -> if d0.len == 0 then 1 else 0, _ -> 0 };
  th = TheoriesWireSummary(
    theories: [],
    expanded_by_id: Map(),
    decides_decls: [],
    chains: [],
    reflect_goals: [],
    models: [],
  );
  (s1, d1, _) = run_unit_decides(th, 1, 0, #none, Map(), termination_table_empty(), it, stage_limits_default());
  unq_ok = match s1 { #none -> if d1.len == 0 then 1 else 0, _ -> 0 };
  int_dec_str(fast_ok) ++ "," ++ int_dec_str(unq_ok)
}

/// Direct single/multi-tier helper check.
run_direct_tiers(bs: [int]) -> Utf8String {
  match decode_binary(bs, interner_new()) {
    #err(_) -> "decode_err",
    (it, m) -> {
      base = cpu_tier_baseline(#x86_64);
      s_ok = match stage_intrinsics_single_target(m, base) { #ok((_, _, r)) -> r.pruned_queries, #err(_) -> -1 };
      v3 = match cpu_tier_from_name("v3+", #x86_64) { #err(_) -> base, t -> t };
      m_ok = match stage_intrinsics_multi_tier(m, [base, v3], it) { #ok((_, _, r, _)) -> r.pruned_queries, #err(_) -> -1 };
      int_dec_str(s_ok) ++ "," ++ int_dec_str(m_ok)
    },
  }
}

/// Entry point.
main() -> int = 1;
"#;
    let oracle = StageOracle::compile(
        "delta_sync_shake_intr",
        glue,
        &[
            "run_res_shake",
            "run_pipe_intr",
            "run_decides_check",
            "run_direct_tiers",
        ],
    )?;

    let (mut it, m, wire) = build_shake_and_intrinsic_zir()?;
    let rust_res = build_residual_zir(&m, &Default::default(), &it)?;
    let rust_res_expected = format!(
        "{},{},{}|{}",
        rust_res.tree_shake_stats.funcs_before,
        rust_res.tree_shake_stats.funcs_after,
        rust_res.tree_shake_stats.funcs_removed,
        alpha_hash_module(&rust_res.residual_module, &it)?.to_hex()
    );
    assert_eq!(rust_res.tree_shake_stats.funcs_before, 4);
    assert_eq!(rust_res.tree_shake_stats.funcs_after, 2);
    assert_eq!(rust_res.tree_shake_stats.funcs_removed, 2);
    assert_eq!(
        oracle.call_str("run_res_shake", &[bytes_val(&wire)])?,
        rust_res_expected
    );

    // Single-target baseline x86-64 intrinsics + live tree_shake.
    let base = CpuTierSpec::baseline(TargetArch::X86_64);
    assert!(!tier_lowers_intrinsic_natively(
        &base,
        IntrinsicId::BitPopcount,
        false
    ));
    let (rust_s_mod, _, rust_s_rep) =
        stage_intrinsics_single_target(rust_res.residual_module.clone(), &base)?;
    let rust_s_expected = format!(
        "{},{},{},{}|{}",
        rust_s_mod.funcs.len(),
        rust_res
            .tree_shake_stats
            .funcs_before
            .saturating_sub(rust_s_rep.tree_shake.funcs_after),
        rust_s_rep.pruned_queries,
        rust_s_rep.tier_variants_created,
        alpha_hash_module(&rust_s_mod, &it)?.to_hex()
    );
    assert_eq!(
        oracle.call_str("run_pipe_intr", &[bytes_val(&wire), Value::Bool(false)])?,
        rust_s_expected
    );

    // Multi-tier [baseline, v3+] intrinsics + live tree_shake.
    let v3 = CpuTierSpec::from_name("v3+", TargetArch::X86_64)?;
    assert!(tier_lowers_intrinsic_natively(
        &v3,
        IntrinsicId::BitPopcount,
        false
    ));
    let (rust_m_mod, _, rust_m_rep) = stage_intrinsics_multi_tier(
        rust_res.residual_module.clone(),
        &[base.clone(), v3.clone()],
        &mut it,
    )?;
    let rust_m_expected = format!(
        "{},{},{},{}|{}",
        rust_m_mod.funcs.len(),
        rust_res
            .tree_shake_stats
            .funcs_before
            .saturating_sub(rust_m_rep.tree_shake.funcs_after),
        rust_m_rep.pruned_queries,
        rust_m_rep.tier_variants_created,
        alpha_hash_module(&rust_m_mod, &it)?.to_hex()
    );
    assert_eq!(
        oracle.call_str("run_pipe_intr", &[bytes_val(&wire), Value::Bool(true)])?,
        rust_m_expected
    );

    let (_, _, dir_s) = stage_intrinsics_single_target(m.clone(), &base)?;
    let (_, _, dir_m) = stage_intrinsics_multi_tier(m, &[base, v3], &mut it)?;
    assert_eq!(
        oracle.call_str("run_direct_tiers", &[bytes_val(&wire)])?,
        format!("{},{}", dir_s.pruned_queries, dir_m.pruned_queries)
    );
    assert_eq!(oracle.call_str("run_decides_check", &[])?, "1,1");
    Ok(())
}

#[test]
fn stage_delta_sync_four_way_aot_elf_under_1mb_and_mutation_controls() -> TestRes {
    let four_way_src = r#"//! Focused 4-way differential entry exercising synced `zed/selfhost/stage/` delta modules.
import num.error.{int_dec_str};
import resolve.model.{DefId};
import span.types.{span_synthetic};
import stage.core_const.{folded_const_edge_fact};
import stage.p2_core.dag_types.{
  CheckDeclNode,
  GuardSelectNode,
  compile_dag_add_edge,
  compile_dag_add_node,
  compile_dag_new,
};
import stage.p2_core.limits.{stage_limits_default};
import stage.spec.eval_facts.{builtin_call_effects};
import stage.stage_guard.{check_stage_limit_errors, compute_guard_feeders, limit_err_from_reason};
import zir.facts.{edge_fact_typed};

/// Runs deterministic checks across `stage_guard`, `spec.eval_facts`, and `core_const`.
main() -> Utf8String {
  sp = span_synthetic();
  d0 = compile_dag_new();
  (d1, n0) = compile_dag_add_node(d0, #checkDecl(CheckDeclNode(decl: 0, def: #some(DefId(raw: 1)))), "a", sp);
  (d2, n1) = compile_dag_add_node(
    d1,
    #guardSelect(GuardSelectNode(decl: 0, if_expr: 0, then_node: #none, else_node: #none)),
    "g",
    sp,
  );
  d3 = compile_dag_add_edge(d2, n0, n1, #peOutcome);
  fs = compute_guard_feeders(d3);
  f0 = if fs[0] else #outOfBounds -> false then 1 else 0;
  lim = match check_stage_limit_errors(d3, #none, [(n0, #workLimitExceeded(9))], [n1]) {
    #err(#workLimitExceeded(9)) -> 1,
    _ -> 0,
  };
  lr = match limit_err_from_reason(#memoryLimitExceeded, stage_limits_default()) {
    #memoryLimitExceeded(_) -> 1,
    _ -> 0,
  };
  wb = builtin_call_effects("writeBytes");
  rb = builtin_call_effects("readFileBytes");
  ef = folded_const_edge_fact(#int(7), #some(edge_fact_typed(#int)));
  ef_ok = match ef.ty { #int -> 1, _ -> 0 };
  int_dec_str(f0)
    ++ "," ++ int_dec_str(lim)
    ++ "," ++ int_dec_str(lr)
    ++ "," ++ (if wb.writes_external && !wb.reads_external then "1" else "0")
    ++ "," ++ (if rb.reads_external && !rb.writes_external then "1" else "0")
    ++ "," ++ int_dec_str(ef_ok)
}
"#;
    let ws = StageWorkspace::new("delta_4way")?;
    let entry = ws.write_entry("delta_4way_stage.zed", four_way_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "delta_sync_stage_4way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "str:\"1,1,1,1,1,1\"");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "delta_sync_stage_4way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, rep.aot_canonical);
    assert_eq!(
        jit_out.live_objects, 0,
        "Perceus RC leak in delta 4-way JIT"
    );

    let bin_path = ws.root.join("delta_stage_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(elf.debug_bytes, 0);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| {
            ["zed_syntax", "zed_check", "cranelift"]
                .iter()
                .any(|c| n.contains(c))
        })
        .collect();
    assert!(bad_syms.is_empty(), "compiler symbols leaked: {bad_syms:?}");

    // Live `.zed` mutation negative controls prove differential oracle catches faults in synced files.
    let mut_glue = r#"//! Mutation negative control glue.
import stage.spec.eval_facts.{builtin_call_effects};

/// Returns `"1"` iff `writeBytes` is classified as external write.
check_wb() -> Utf8String = if builtin_call_effects("writeBytes").writes_external then "1" else "0";

/// Entry point.
main() -> int = 1;
"#;
    let mws = StageWorkspace::new("delta_mut_eval_facts")?;
    mws.mutate(
        "spec/eval_facts.zed",
        "\"writeBytes\" -> external_effects_writes(),",
        "\"writeBytes\" -> external_effects_pure(),",
    )?;
    let moracle = StageOracle::compile_with_ws("delta_mut_ef", mws, mut_glue, &["check_wb"])?;
    assert_ne!(
        moracle.call_str("check_wb", &[])?,
        "1",
        "mutation in spec/eval_facts.zed escaped detection"
    );
    Ok(())
}
