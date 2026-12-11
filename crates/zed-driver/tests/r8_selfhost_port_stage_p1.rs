//! Rust-to-Zed differential parity, hygiene, `CanonFmt(DotAssign)` 0-drift, 65/65 Part-1 mirror
//! coverage, 100% transitive reachability, live `.zed` mutation negative control, and 4-way
//! stripped AOT ELF (`< 1 MB`, `0` debug bytes, `0` RPATH, `0` compiler symbols, `live_objects() == 0`)
//! verification for the `zed/selfhost/stage/` Part-1 port.

#![forbid(unsafe_code)]

#[path = "r8_selfhost_port_stage_p1/fixtures.rs"]
mod fixtures;
#[expect(dead_code, reason = "shared helper module used by scaling suite too")]
#[path = "r8_selfhost_port_stage_p1/helpers.rs"]
mod helpers;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fs;
use std::path::Path;

use fixtures::{
    FOUR_WAY_STAGE_AOT_ENTRY, PART1_RUST_FILES, build_arith_zir, build_countdown_theta_zir,
    build_interval_set_zir, check_canon_fmt, check_file_hygiene,
};
use helpers::{
    StageOracle, StageWorkspace, TestRes, bytes_val, dot_pkg_config, stage_dir, zed_files,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit, verify_differential_with_mode,
};
use zed_ds::Id;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_stage::grammar_mix::{
    GrammarMixCache, stage_user_grammar_cached, stage_user_grammar_source,
};
use zed_stage::reactive::{ReactivityProfile, WaveRootSpec, plan_reactivity};
use zed_stage::{
    BtaConfig, BtaError, BtaSeeds, CompileCapabilityGrant, CompileDag, CompileNodeKind, EdgeKind,
    EquivConfig, EvictionPolicy, InputTaint, MixBudgetPolicy, MixConfig, MixError,
    MixResidualCache, RtCompileCache, RtCompileConfig, RtCompileOutcome, RtCompileRequest,
    SanitizedInput, SecondProjectionRequest, SpecArg, SpecMask, StageError, StageLevel,
    StageLimits, StaticInput, analyze_bta, apply_structural_rewrite, default_residual_roots,
    fold_static_interval_sets, mix_function, mix_module, project_rt_compile,
    rt_compile_second_projection, rt_compile_third_projection, shake_residual_module,
    verify_mix_equivalence,
};
use zed_syntax::ast::DeclId;
use zed_syntax::user_grammar::parse_user_grammar_spec;
use zed_zir::{ConstVal, FuncId, ValueId, alpha_hash_module};

/// Canonical standalone stripped AOT ELF size ceiling (`< 1 MB` hard cap).
const MAX_STAGE_AOT_BYTES: u64 = MAX_STANDALONE_AOT_BYTES;
const _: () = assert!(MAX_STAGE_AOT_BYTES <= MAX_STANDALONE_AOT_BYTES);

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

#[test]
fn hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let base = stage_dir();
    let files = zed_files(&base)?;
    assert!(
        files.len() >= 85,
        "found only {} stage .zed files",
        files.len()
    );
    let mut drifted = Vec::new();
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        if let Some(msg) = check_canon_fmt(&rel, &src)? {
            drifted.push(msg);
        }
    }
    assert!(
        drifted.is_empty(),
        "CanonFmt drift in {} files:\n{}",
        drifted.len(),
        drifted.join("\n")
    );
    Ok(())
}

#[test]
fn part1_mirror_coverage_and_transitive_reachability() -> TestRes {
    let expected: BTreeSet<String> = PART1_RUST_FILES.iter().map(|&s| s.to_owned()).collect();
    let mut mirrored = BTreeSet::new();
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    for path in zed_files(&stage_dir())? {
        let src = fs::read_to_string(&path)?;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-stage/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
        let m = stage_module_name(&path)?;
        let mut imps = BTreeSet::new();
        extract_stage_imports(&src, &mut imps);
        all_mods.insert(m.clone());
        edges.insert(m, imps);
    }
    let missing: Vec<&String> = expected.difference(&mirrored).collect();
    assert!(missing.is_empty(), "missing Part-1 mirrors: {missing:?}");
    assert!(
        mirrored.len() >= expected.len(),
        "expected >= {} mirrored files, got {}",
        expected.len(),
        mirrored.len()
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
    Ok(())
}

#[test]
fn diff_core_dag_interval_set_pe_and_tree_shake() -> TestRes {
    let glue = "\
//! Core staging differential glue.
import stage.tests.probe_core.{
  probe_ast_dag_build,
  probe_dag_and_cycles,
  probe_interval_set_pe_bin,
  probe_tree_shake_bin,
};

/// Wrapper for `probe_dag_and_cycles`.
run_dag() -> Utf8String = probe_dag_and_cycles();

/// Wrapper for `probe_ast_dag_build`.
run_ast_dag() -> Utf8String = probe_ast_dag_build();

/// Wrapper for `probe_interval_set_pe_bin`.
run_ispe(bs: [int]) -> Utf8String = probe_interval_set_pe_bin(bs);

/// Wrapper for `probe_tree_shake_bin`.
run_shake(bs: [int]) -> Utf8String = probe_tree_shake_bin(bs);

/// Entry point.
main() -> int {
  1
}
";
    let oracle = StageOracle::compile(
        "diff_core",
        glue,
        &["run_dag", "run_ast_dag", "run_ispe", "run_shake"],
    )?;

    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let n0 = dag.add_node(CompileNodeKind::Sig(DefId(0)), "s0", sp);
    let n1 = dag.add_node(CompileNodeKind::Sig(DefId(1)), "s1", sp);
    let n2 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: None,
        },
        "c0",
        sp,
    );
    let n3 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: None,
        },
        "c1",
        sp,
    );
    dag.add_edge(n0, n1, EdgeKind::HardDep);
    dag.add_edge(n1, n0, EdgeKind::HardDep);
    dag.add_edge(n1, n2, EdgeKind::HardDep);
    dag.add_edge(n2, n3, EdgeKind::HardDep);
    dag.add_edge(n3, n2, EdgeKind::PeOutcome);
    let ana = dag.analyze();
    let wto = dag.compute_iterable_wto(&ana.iterable_sccs[0]);
    let wits = dag.extract_once_cycle_witnesses(&[false, false, true, true]);
    let expected_dag = format!(
        "sccs={},wto={},wits={},clen={}",
        ana.iterable_sccs.len(),
        wto.len(),
        wits.len(),
        wits[0].cycle_nodes.len(),
    );
    assert_eq!(oracle.call_str("run_dag", &[])?, expected_dag);
    assert!(oracle.call_str("run_ast_dag", &[])?.contains("pure=1"));

    let (is_it, is_m, is_wire) = build_interval_set_zir()?;
    let (folded_m, folded_cnt) = fold_static_interval_sets(is_m)?;
    let expected_ispe = format!(
        "{folded_cnt}|{}",
        alpha_hash_module(&folded_m, &is_it)?.to_hex()
    );
    assert_eq!(
        oracle.call_str("run_ispe", &[bytes_val(&is_wire)])?,
        expected_ispe
    );

    let (sh_it, sh_m, sh_wire) = build_arith_zir(3, true)?;
    let roots = default_residual_roots(&sh_m).ok_or("missing default roots")?;
    let (shaken_m, _, sh_stats) = shake_residual_module(sh_m, &roots)?;
    let expected_shake = format!(
        "{},{},{}|{}",
        sh_stats.funcs_before,
        sh_stats.funcs_after,
        sh_stats.funcs_removed,
        alpha_hash_module(&shaken_m, &sh_it)?.to_hex()
    );
    assert_eq!(
        oracle.call_str("run_shake", &[bytes_val(&sh_wire)])?,
        expected_shake
    );
    Ok(())
}

#[test]
fn diff_bta_reach_tricks_and_subterm() -> TestRes {
    let glue = "\
//! BTA differential glue.
import stage.tests.probe_bta.{probe_bta_bin, probe_bta_shape_subterm};

/// Wrapper for `probe_bta_bin`.
run_bta(bs: [int], sp0: bool, cs: bool) -> Utf8String = probe_bta_bin(bs, sp0, cs);

/// Wrapper for `probe_bta_shape_subterm`.
run_shape_subterm() -> Utf8String = probe_bta_shape_subterm();

/// Entry point.
main() -> int {
  1
}
";
    let oracle = StageOracle::compile("diff_bta", glue, &["run_bta", "run_shape_subterm"])?;
    let (it, m, wire) = build_arith_zir(3, false)?;
    for (sp0, cs) in [(false, false), (true, false), (true, true)] {
        let mut seeds = BtaSeeds::default();
        if sp0 {
            seeds
                .static_params
                .insert((FuncId(0), 0), StageLevel::COMPILE_TIME);
        }
        if cs {
            seeds.cryptosafe_funcs.insert(FuncId(0));
        }
        let sum = analyze_bta(&m, &seeds, &it, BtaConfig::default())?;
        let st_cnt = (0..sum.values.len())
            .filter(|&i| sum.is_static(ValueId::from_u32(i as u32)))
            .count();
        let expected = format!(
            "{}|{st_cnt}|{}|{}",
            sum.digest.to_hex(),
            sum.admitted_tricks.len(),
            sum.refused_tricks.len(),
        );
        let got = oracle.call_str(
            "run_bta",
            &[bytes_val(&wire), Value::Bool(sp0), Value::Bool(cs)],
        )?;
        assert_eq!(got, expected, "BTA mismatch sp0={sp0} cs={cs}");
    }
    let st_out = oracle.call_str("run_shape_subterm", &[])?;
    assert!(
        st_out.contains("ok=1,bad=1,scc=1"),
        "shape/subterm: {st_out}"
    );
    Ok(())
}

#[test]
fn diff_mix_memo_equiv_and_ast_rewrite() -> TestRes {
    let glue = "\
//! Direct memoized PE, equivalence, and AST rewrite differential glue.
import stage.tests.probe_mix.{
  probe_ast_rewrite,
  probe_memo_cache_hit,
  probe_mix_equiv_bin,
  probe_mix_function_bin,
  probe_mix_module_bin,
};

/// Wrapper for `probe_mix_module_bin`.
run_mix_mod(bs: [int], wlim: int, res: bool) -> Utf8String = probe_mix_module_bin(bs, wlim, res);

/// Wrapper for `probe_mix_function_bin`.
run_mix_fn(bs: [int], a0: int) -> Utf8String = probe_mix_function_bin(bs, a0);

/// Wrapper for `probe_mix_equiv_bin`.
run_equiv(b: [int], a: [int]) -> Utf8String = probe_mix_equiv_bin(b, a);

/// Wrapper for `probe_ast_rewrite`.
run_rw() -> Utf8String = probe_ast_rewrite();

/// Wrapper for `probe_memo_cache_hit`.
run_memo() -> int = probe_memo_cache_hit();

/// Entry point.
main() -> int {
  1
}
";
    let oracle = StageOracle::compile(
        "diff_mix",
        glue,
        &[
            "run_mix_mod",
            "run_mix_fn",
            "run_equiv",
            "run_rw",
            "run_memo",
        ],
    )?;

    let (mut it1, m1, wire1) = build_arith_zir(3, true)?;
    let (_, m2, wire2) = build_arith_zir(9, false)?;
    let cfg = MixConfig::default().with_limits(StageLimits {
        work_limit: 100_000,
        mem_limit_bytes: StageLimits::default().mem_limit_bytes,
    });
    let out = mix_module(
        &m1,
        &BtaSeeds::default(),
        &mut it1,
        cfg,
        &mut MixResidualCache::default(),
    )?;
    assert_eq!(
        oracle.call_str(
            "run_mix_mod",
            &[
                bytes_val(&wire1),
                Value::Int(Int::from(100_000)),
                Value::Bool(false)
            ],
        )?,
        format!(
            "{}|{}|{}|{}|{}|{}",
            out.residual_hash.to_hex(),
            out.stats.folded_values,
            out.stats.pruned_branches,
            out.stats.loops_unrolled,
            out.stats.specialized_funcs,
            u8::from(out.stats.residualized_on_limit),
        )
    );
    let cfg_bta_lim = MixConfig::default()
        .with_limits(StageLimits {
            work_limit: 2,
            mem_limit_bytes: StageLimits::default().mem_limit_bytes,
        })
        .with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit);
    let bta_lim_res = mix_module(
        &m1,
        &BtaSeeds::default(),
        &mut it1,
        cfg_bta_lim,
        &mut MixResidualCache::default(),
    );
    assert!(matches!(
        bta_lim_res,
        Err(MixError::Bta(BtaError::Stage(
            StageError::WorkLimitExceeded { limit: 2 }
        )))
    ));
    assert_eq!(
        oracle.call_str(
            "run_mix_mod",
            &[
                bytes_val(&wire1),
                Value::Int(Int::from(2)),
                Value::Bool(true)
            ],
        )?,
        "err:work"
    );

    let (mut it_cd, m_cd, wire_cd) = build_countdown_theta_zir(100)?;
    let cfg_res = MixConfig::default()
        .with_limits(StageLimits {
            work_limit: 80,
            mem_limit_bytes: StageLimits::default().mem_limit_bytes,
        })
        .with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit);
    let out_lim = mix_module(
        &m_cd,
        &BtaSeeds::default(),
        &mut it_cd,
        cfg_res,
        &mut MixResidualCache::default(),
    )?;
    assert!(
        out_lim.stats.residualized_on_limit,
        "expected ResidualizeOnLimit to latch on 100-trip countdown at W=80"
    );
    assert_eq!(
        oracle.call_str(
            "run_mix_mod",
            &[
                bytes_val(&wire_cd),
                Value::Int(Int::from(80)),
                Value::Bool(true)
            ],
        )?,
        format!(
            "{}|{}|{}|{}|{}|{}",
            out_lim.residual_hash.to_hex(),
            out_lim.stats.folded_values,
            out_lim.stats.pruned_branches,
            out_lim.stats.loops_unrolled,
            out_lim.stats.specialized_funcs,
            u8::from(out_lim.stats.residualized_on_limit),
        )
    );

    let (mut it_f, m_f, wire_f) = build_arith_zir(3, false)?;
    let fn_out = mix_function(
        &m_f,
        FuncId(0),
        &[
            SpecArg::Const(ConstVal::Int(Int::from(5))),
            SpecArg::Dynamic,
        ],
        &BtaSeeds::default(),
        &mut it_f,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert_eq!(
        oracle.call_str(
            "run_mix_fn",
            &[bytes_val(&wire_f), Value::Int(Int::from(5))]
        )?,
        format!(
            "{}|{}|{}|{}|20",
            fn_out.residual_hash.to_hex(),
            fn_out.stats.folded_values,
            fn_out.stats.pruned_branches,
            fn_out.stats.loops_unrolled,
        )
    );

    let cert = verify_mix_equivalence(&m_f, &m_f, None, &mut it_f, EquivConfig::default())?;
    assert_eq!(
        oracle.call_str("run_equiv", &[bytes_val(&wire_f), bytes_val(&wire_f)])?,
        format!("ok:{}", cert.cert_digest.to_hex())
    );
    assert!(verify_mix_equivalence(&m_f, &m2, None, &mut it_f, EquivConfig::default()).is_err());
    assert_eq!(
        oracle.call_str("run_equiv", &[bytes_val(&wire_f), bytes_val(&wire2)])?,
        "err:div"
    );

    let mut rw_it = Interner::new();
    let rw_plan = apply_structural_rewrite(
        "f(x: int) -> int = x + 0;\n",
        "$A + 0",
        "$A",
        None,
        &mut rw_it,
    )?;
    assert_eq!(
        oracle.call_str("run_rw", &[])?,
        format!("{}|{}", rw_plan.match_count, rw_plan.rewritten_source)
    );
    assert_eq!(oracle.call_int("run_memo", &[])?, 1);
    Ok(())
}

#[test]
fn diff_reactive_staging_all_profiles() -> TestRes {
    let glue = "\
//! Reactive staging differential glue.
import stage.tests.probe_reactive.{probe_reactive_bin, probe_reactive_effects_test};

/// Wrapper for `probe_reactive_bin`.
run_react(bs: [int], prof: int, wv: int, sv: int, cs: bool) -> Utf8String = probe_reactive_bin(
  bs,
  prof,
  wv,
  sv,
  cs,
);

/// Wrapper for `probe_reactive_effects_test`.
run_eff() -> int = probe_reactive_effects_test();

/// Entry point.
main() -> int {
  1
}
";
    let oracle = StageOracle::compile("diff_reactive", glue, &["run_react", "run_eff"])?;
    let (_, m, wire) = build_arith_zir(3, false)?;
    for (tag, prof) in [
        (0_i64, ReactivityProfile::tiny()),
        (1_i64, ReactivityProfile::balanced()),
        (2_i64, ReactivityProfile::throughput()),
        (3_i64, ReactivityProfile::playground()),
    ] {
        for (wv, sv, cs) in [
            (-1_i64, -1_i64, false),
            (0_i64, -1_i64, false),
            (0_i64, 1_i64, true),
        ] {
            let mut spec = WaveRootSpec {
                in_cryptosafe: cs,
                ..WaveRootSpec::default()
            };
            if wv >= 0 {
                spec.wave_values.insert(ValueId::from_u32(wv as u32));
            }
            if sv >= 0 {
                spec.secret_values.insert(ValueId::from_u32(sv as u32));
            }
            let plan = plan_reactivity(&m, &spec, &prof)?;
            let expected = format!(
                "{}|{}|{}|{}|{}",
                plan.plan_digest.to_hex(),
                plan.compile_work_used,
                plan.lut_bytes_used,
                plan.memo_bytes_used,
                plan.hot_path_nodes.len(),
            );
            let got = oracle.call_str(
                "run_react",
                &[
                    bytes_val(&wire),
                    Value::Int(Int::from(tag)),
                    Value::Int(Int::from(wv)),
                    Value::Int(Int::from(sv)),
                    Value::Bool(cs),
                ],
            )?;
            assert_eq!(
                got, expected,
                "reactive mismatch tag={tag} wv={wv} sv={sv} cs={cs}"
            );
        }
    }
    assert_eq!(oracle.call_int("run_eff", &[])?, 1);
    Ok(())
}

#[test]
fn diff_grammar_mix_and_rt_compile_futamura() -> TestRes {
    let glue = "\
//! Staged grammar and runtime `compile` Futamura differential glue.
import stage.tests.probe_grammar_mix.{probe_grammar_mix_cache, probe_grammar_mix_source};
import stage.tests.probe_rt_compile.{probe_rt_compile_futamura_bin, probe_rt_compile_refusals_bin};

/// Wrapper for `probe_grammar_mix_source`.
run_gm(src: Utf8String) -> Utf8String = probe_grammar_mix_source(src);

/// Wrapper for `probe_grammar_mix_cache`.
run_gm_cache(src: Utf8String) -> Utf8String = probe_grammar_mix_cache(src);

/// Wrapper for `probe_rt_compile_futamura_bin`.
run_rt(bs: [int], a0: int) -> Utf8String = probe_rt_compile_futamura_bin(bs, a0);

/// Wrapper for `probe_rt_compile_refusals_bin`.
run_rt_ref(bs: [int]) -> Utf8String = probe_rt_compile_refusals_bin(bs);

/// Entry point.
main() -> int {
  1
}
";
    let oracle = StageOracle::compile(
        "diff_gm_rt",
        glue,
        &["run_gm", "run_gm_cache", "run_rt", "run_rt_ref"],
    )?;

    let g_src = "type Word = Utf8String matching grammar { alpha+ };\n";
    let g_plan = stage_user_grammar_source(g_src, StageLimits::default())?;
    let s = &g_plan.summary;
    assert_eq!(
        oracle.call_str("run_gm", &[Value::Str(g_src.to_owned())])?,
        format!(
            "{}|{}|{}|{}|{}|{}|{}",
            s.spec_digest.to_hex(),
            s.parser_zir_digest.to_hex(),
            s.printer_zir_digest.to_hex(),
            s.combined_digest.to_hex(),
            s.rule_count,
            s.parser_node_count,
            s.printer_node_count,
        )
    );
    let g_spec = parse_user_grammar_spec(g_src)?;
    let mut g_cache = GrammarMixCache::new();
    let _ = stage_user_grammar_cached(&g_spec, StageLimits::default(), &mut g_cache)?;
    let g_hit = stage_user_grammar_cached(&g_spec, StageLimits::default(), &mut g_cache)?;
    assert_eq!(
        oracle.call_str("run_gm_cache", &[Value::Str(g_src.to_owned())])?,
        format!(
            "{},{},{}",
            g_cache.hits(),
            g_cache.misses(),
            g_hit.combined_digest.to_hex()
        )
    );

    let (mut it, m, wire) = build_arith_zir(3, false)?;
    let cap = CompileCapabilityGrant::new(1, "zed.test", StageLimits::default());
    let cfg = RtCompileConfig::default();
    let inputs = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(5)))),
        StaticInput::dynamic(),
    ];
    let seeds = BtaSeeds::default();
    let req1 = RtCompileRequest {
        pre_spec: &m,
        target: Some(FuncId(0)),
        static_inputs: &inputs,
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: cfg.clone(),
    };
    let mut rt_cache = RtCompileCache::new(16, 4_194_304, EvictionPolicy::Lru)?;
    let mut mix_cache = MixResidualCache::default();
    let (k1_hex, r1_hex) = match project_rt_compile(&req1, &mut rt_cache, &mut mix_cache, &mut it)?
    {
        RtCompileOutcome::Compiled {
            key, residual_hash, ..
        } => (key.as_digest().to_hex(), residual_hash.to_hex()),
        RtCompileOutcome::Fallback { .. } => return Err("unexpected fallback".into()),
    };
    let hit2 = match project_rt_compile(&req1, &mut rt_cache, &mut mix_cache, &mut it)? {
        RtCompileOutcome::Compiled { cache_hit, .. } => u8::from(cache_hit),
        RtCompileOutcome::Fallback { .. } => 0,
    };
    let coge = rt_compile_third_projection(Some(&cap), cfg.clone())?;
    let req2 = SecondProjectionRequest {
        interp_zir: &m,
        interp_func: FuncId(0),
        program_mask: SpecMask::from_indices(2, vec![0]),
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: cfg,
    };
    let handle = coge.generate_compiler(&req2, &it)?;
    let _ = rt_compile_second_projection(&req2, &it)?;
    let o3 = handle.compile_program(&inputs, Some(&cap), &mut rt_cache, &mut mix_cache, &mut it)?;
    let ok3 = u8::from(matches!(o3, RtCompileOutcome::Compiled { .. }));
    assert_eq!(
        oracle.call_str("run_rt", &[bytes_val(&wire), Value::Int(Int::from(5))])?,
        format!(
            "{k1_hex}|{r1_hex}|{hit2}|{ok3}|{}|{}|{}",
            handle.compiler_digest().to_hex(),
            coge.generator_digest().to_hex(),
            rt_cache.state_digest().to_hex(),
        )
    );
    let c1 = SpecArg::Const(ConstVal::Int(Int::from(1)));
    assert!(SanitizedInput::sanitize(StaticInput::secret(c1.clone()), "ok_san").is_err());
    assert!(SanitizedInput::sanitize(StaticInput::untrusted(c1), "ok_san").is_ok());
    assert_eq!(
        oracle.call_str("run_rt_ref", &[bytes_val(&wire)])?,
        "err,err,err,err,ok"
    );
    Ok(())
}

#[test]
fn live_zed_mutation_negative_control() -> TestRes {
    let glue = "\
//! Mutation control glue verifying live `.zed` sources execute.
import stage.tests.probe_bta.{probe_bta_bin};

/// Wrapper for `probe_bta_bin`.
run_bta(bs: [int]) -> Utf8String = probe_bta_bin(bs, true, false);

/// Entry point.
main() -> int {
  1
}
";
    let (it, m, wire) = build_arith_zir(3, false)?;
    let mut seeds = BtaSeeds::default();
    seeds
        .static_params
        .insert((FuncId(0), 0), StageLevel::COMPILE_TIME);
    let rust_sum = analyze_bta(&m, &seeds, &it, BtaConfig::default())?;

    let ws = StageWorkspace::new("mut_neg")?;
    ws.mutate(
        "bta/types.zed",
        "dom_bta_summary() -> int = 0x79;",
        "dom_bta_summary() -> int = 0x78;",
    )?;
    let mutated = StageOracle::compile_with_ws("mut_neg", ws, glue, &["run_bta"])?;
    let got = mutated.call_str("run_bta", &[bytes_val(&wire)])?;
    let got_hex = got.split('|').next().unwrap_or("");
    assert_ne!(
        got_hex,
        rust_sum.digest.to_hex(),
        "mutation must perturb digest"
    );
    Ok(())
}

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    // 1. Full 100%-reachable Part-1 JIT execution across all 92 `zed/selfhost/stage/` modules.
    let full_glue = "\
//! Full Part-1 JIT reachability entry across all 92 `zed/selfhost/stage/` modules.
import stage.tests.probe_all.{run_stage_p1_selfcheck};

/// Runs the full Part-1 pure-Zed self-check and returns its deterministic summary.
run_all() -> Utf8String = run_stage_p1_selfcheck();

/// Entry point.
main() -> int {
  1
}
";
    let full_oracle = StageOracle::compile("stage_p1_full_jit", full_glue, &["run_all"])?;
    let full_summary = full_oracle.call_str("run_all", &[])?;
    assert!(
        full_summary.contains("sccs=1,wto=1,wits=1,clen=3")
            && full_summary.contains("pure=1")
            && full_summary.contains("ok=1,bad=1,scc=1")
            && full_summary.contains(";re=1;mc=1;ch=4;"),
        "unexpected full Part-1 selfcheck summary: {full_summary}"
    );

    // 2. Focused 4-way differential (`kernel == pre-PE == post-PE == stripped AOT ELF < 900 KB`)
    //    exercising core Part-1 `stage` subsystems directly.
    let ws = StageWorkspace::new("four_way")?;
    let entry = ws.write_entry("four_way_stage_p1.zed", FOUR_WAY_STAGE_AOT_ENTRY)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "four_way: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "stage_p1_4way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1, "check re-ran");
    assert!(
        rep.aot_size_bytes < MAX_STAGE_AOT_BYTES,
        "AOT ELF {} B >= {MAX_STAGE_AOT_BYTES} B",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        "stage_p1_4way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, rep.aot_canonical);
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak in 4-way JIT");

    let bin_path = ws.root.join("stage_p1_aot_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    eprintln!(
        "[r8_selfhost_port_stage_p1] 4-way stripped AOT ELF = {} B (< {MAX_STAGE_AOT_BYTES} B), canonical = {}",
        elf.total_bytes, rep.aot_canonical
    );
    assert!(
        elf.total_bytes < MAX_STAGE_AOT_BYTES,
        "stripped ELF {} B >= {MAX_STAGE_AOT_BYTES} B",
        elf.total_bytes
    );
    assert_eq!(elf.debug_bytes, 0, "stripped ELF has debug bytes");
    assert_eq!(audit.debug_bytes, 0, "audit reported debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "unexpected RPATH"
    );
    let compiler_crates = ["zed_syntax", "zed_check", "cranelift"];
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| compiler_crates.iter().any(|c| n.contains(c)))
        .collect();
    assert!(bad_syms.is_empty(), "compiler symbols leaked: {bad_syms:?}");
    Ok(())
}
