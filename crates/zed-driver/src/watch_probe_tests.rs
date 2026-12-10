//! Unit tests for `watch_probe`: cache methods, empty/parse/compile/impure
//! rejection paths, batch fallback, missing decl/JIT eval errors, and caching.

#![forbid(unsafe_code)]

use zed_codegen::JitModule;
use zed_hash::Digest;
use zed_stage::StageLimits;
use zed_syntax::SyntaxMode;
use zed_zir::{FuncDef, ModuleRcPlan, RegionId, ZirModule};

use super::{
    WatchProbeBatchReport, WatchProbeCache, WatchProbeError, WatchProbeSite,
    eval_compiled_probe_unit, eval_one_checked_probe, eval_probe_batch_with_config,
    evaluate_watch_probes, extract_watch_probes, find_probe_decl, resolve_probe_value,
};
use crate::pipeline::{CompileConfig, compile_source};

#[test]
fn watch_probe_cache_and_empty_parse_impure_rejection() {
    let mut cache = WatchProbeCache::default();
    assert!(cache.is_empty());
    assert_eq!(cache.len(), 0);

    // No valid probes -> early return on valid_sites.is_empty().
    let src_none = "double(x: int) -> int = x * 2;\n//>\n//> 1 +\n//> print(\"hi\")\n";
    let rep = evaluate_watch_probes(src_none, SyntaxMode::Legacy, &mut cache);
    assert!(rep.outcomes.is_empty());
    assert_eq!(rep.rejected.len(), 3);
    assert!(matches!(
        rep.rejected[0],
        WatchProbeError::EmptyProbe { .. }
    ));
    assert!(matches!(
        rep.rejected[1],
        WatchProbeError::ParseError { .. }
    ));
    assert!(matches!(
        rep.rejected[2],
        WatchProbeError::ImpureProbe { .. }
    ));

    // Valid probes without trailing newline populate cache, then hit cache on second run.
    let src_no_nl = "double(x: int) -> int = x * 2;\n//> double(21)";
    let r1 = evaluate_watch_probes(src_no_nl, SyntaxMode::Legacy, &mut cache);
    assert_eq!(r1.outcomes.len(), 1);
    assert!(!r1.outcomes[0].cache_hit);
    assert_eq!(r1.outcomes[0].value, "42");
    assert_eq!(cache.len(), 1);
    assert!(!cache.is_empty());

    let r2 = evaluate_watch_probes(src_no_nl, SyntaxMode::Legacy, &mut cache);
    assert_eq!(r2.outcomes.len(), 1);
    assert!(r2.outcomes[0].cache_hit);

    cache.clear();
    assert!(cache.is_empty());
}

#[test]
fn watch_probe_batch_fallback_compile_error_and_indirect_impurity() {
    let mut cache = WatchProbeCache::default();

    // Mixed valid + ill-typed probe exercises batch failure fallback into per-site compile.
    let src_mixed = concat!(
        "inc(x: int) -> int = x + 1;\n",
        "//> inc(4)\n",
        "//> unknown_symbol(1)\n",
    );
    let rep_mixed = evaluate_watch_probes(src_mixed, SyntaxMode::Legacy, &mut cache);
    assert_eq!(rep_mixed.outcomes.len(), 1);
    assert_eq!(rep_mixed.outcomes[0].value, "5");
    assert_eq!(rep_mixed.rejected.len(), 1);
    assert!(matches!(
        rep_mixed.rejected[0],
        WatchProbeError::CompileError { .. }
    ));

    // Lexical error in host source hits `Err(err)` arm in `eval_probe_batch` for both
    // batch (`sites.len() > 1`) and fallback single-site (`sites.len() == 1`).
    let src_lex = "bad = \"unterminated\n//> 1 + 2\n//> 3 + 4\n";
    let rep_lex = evaluate_watch_probes(src_lex, SyntaxMode::Legacy, &mut cache);
    assert!(rep_lex.outcomes.is_empty());
    assert_eq!(rep_lex.rejected.len(), 2);
    assert!(
        rep_lex
            .rejected
            .iter()
            .all(|e| matches!(e, WatchProbeError::CompileError { .. }))
    );

    // Indirectly impure function (writes stdout) passes AST check, rejected by type/ZIR purity check.
    let src_impure = concat!(
        "emit_side() -> int = { stdout <- \"side\"; 7 };\n",
        "//> emit_side()\n",
    );
    let rep_impure = evaluate_watch_probes(src_impure, SyntaxMode::Legacy, &mut cache);
    assert!(rep_impure.outcomes.is_empty());
    assert_eq!(rep_impure.rejected.len(), 1);
    assert!(matches!(
        rep_impure.rejected[0],
        WatchProbeError::ImpureProbe {
            writes_external: true,
            ..
        }
    ));

    // Block comments and triple-quoted strings mask `//>` lines.
    let src_masked = concat!(
        "/*\n//> 1\n*/\n",
        "s() -> str = \"\"\"\n//> 2\n\"\"\";\n",
        "/* outer /* inner */ still comment\n//> 3\n*/\n",
        "// regular comment //> 4\n",
        "t() -> str = \"escaped \\\" //> 5\";\n",
        "//> 99\n",
    );
    let sites = extract_watch_probes(src_masked);
    assert_eq!(sites.len(), 1);
    assert_eq!(sites[0].expr, "99");
}

#[test]
fn watch_probe_internal_missing_decl_and_jit_error_paths() {
    let src = "f(x: int) -> int = x + 1;\n";
    let unit = compile_source("w.zed", src, CompileConfig::default()).expect("compile");
    let res = unit.residual().expect("residual");
    let site = WatchProbeSite {
        line: 3,
        col: 1,
        line_span: (0, 0),
        expr: "f(1)".to_owned(),
    };
    let mut jit: Option<JitModule> = None;
    let mut cache = WatchProbeCache::default();
    let mut report = WatchProbeBatchReport::default();

    // Missing probe declaration (absent symbol AND existing non-function symbol `S`) hits both None paths.
    let src_s = "struct S { a: int }\nf(x: int) -> int = x + 1;\n";
    let unit_s = compile_source("ws.zed", src_s, CompileConfig::default()).expect("compile s");
    assert!(find_probe_decl(&unit_s, "__missing_probe").is_none());
    assert!(find_probe_decl(&unit_s, "S").is_none());

    // Tight work_limit on refinement constant forces compile_source_with_mode Err(DriverError::Stage(..)).
    let stage_const_src = "make_five() -> int = 2 + 3;\nk = make_five();\nexact: int[5..=5] = k;\n";
    let tight_cfg = CompileConfig {
        stage_limits: StageLimits {
            work_limit: 2,
            ..StageLimits::default()
        },
        ..CompileConfig::default()
    };
    let loop_site = WatchProbeSite {
        line: 4,
        col: 1,
        line_span: (0, 0),
        expr: "k".to_owned(),
    };
    let mut err_rep = WatchProbeBatchReport::default();
    let sites_two = vec![loop_site.clone(), loop_site.clone()];
    assert!(!eval_probe_batch_with_config(
        stage_const_src,
        &sites_two,
        SyntaxMode::Legacy,
        tight_cfg,
        &mut cache,
        &mut err_rep,
    ));
    assert!(!eval_probe_batch_with_config(
        stage_const_src,
        std::slice::from_ref(&loop_site),
        SyntaxMode::Legacy,
        tight_cfg,
        &mut cache,
        &mut err_rep,
    ));
    assert!(!err_rep.rejected.is_empty());

    // CompiledUnit with missing residual ZIR exercises the `unit.residual() == None` guard.
    let no_res_unit = compile_source(
        "err_only.zed",
        "bad(x: int) -> bool = x;\n",
        CompileConfig::default(),
    )
    .expect("compile err unit");
    assert!(no_res_unit.residual().is_none());
    let mut no_res_rep = WatchProbeBatchReport::default();
    eval_compiled_probe_unit(
        src,
        std::slice::from_ref(&site),
        &no_res_unit,
        SyntaxMode::Legacy,
        &mut cache,
        &mut no_res_rep,
    );
    assert_eq!(no_res_rep.rejected.len(), 1);
    assert!(matches!(
        no_res_rep.rejected[0],
        WatchProbeError::CompileError { .. }
    ));
    eval_one_checked_probe(
        src,
        "__missing_probe",
        &site,
        &unit,
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Digest::ZERO,
        SyntaxMode::Legacy,
        &mut jit,
        &mut cache,
        &mut report,
    );
    assert_eq!(report.rejected.len(), 1);
    assert!(matches!(
        report.rejected[0],
        WatchProbeError::CompileError { .. }
    ));

    // Malformed ZirModule triggers JitModule::compile error inside resolve_probe_value.
    let mut bad_zir = ZirModule::new();
    let f_sym = unit.interner.get("f").expect("f sym");
    bad_zir.funcs.push(FuncDef {
        name: f_sym,
        body: RegionId(999),
        exported: true,
        span: zed_span::Span::synthetic(),
    });
    let err_compile = resolve_probe_value(
        &mut jit,
        &unit,
        &bad_zir,
        &ModuleRcPlan::default(),
        f_sym,
        Digest::ZERO,
        7,
        &mut cache,
    );
    assert!(matches!(
        err_compile,
        Err(WatchProbeError::EvalError { line: 7, .. })
    ));

    // Calling a valid JIT module with a function needing 1 arg (passed 0 args) triggers invoke_probe_jit Err.
    let mut jit2: Option<JitModule> = None;
    let mut report2 = WatchProbeBatchReport::default();
    eval_one_checked_probe(
        src,
        "f",
        &site,
        &unit,
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Digest::ZERO,
        SyntaxMode::Legacy,
        &mut jit2,
        &mut cache,
        &mut report2,
    );
    assert_eq!(report2.rejected.len(), 1);
    assert!(matches!(
        report2.rejected[0],
        WatchProbeError::EvalError { .. }
    ));

    // Reusing already-compiled `jit2` takes the `Some(existing)` branch.
    let err_reuse = resolve_probe_value(
        &mut jit2,
        &unit,
        &res.residual_module,
        &res.residual_rc_plan,
        f_sym,
        Digest::ZERO,
        9,
        &mut cache,
    );
    assert!(matches!(
        err_reuse,
        Err(WatchProbeError::EvalError { line: 9, .. })
    ));
}
