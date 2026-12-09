//! Production entry-point checks, including source spans and linked imports.
#![forbid(unsafe_code)]

use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, compile_source_with_mode, compile_workspace_file,
};
use zed_syntax::SyntaxMode;

use super::{TempDir, TestRes};

#[test]
fn residual_views_and_mix_reduction_in_both_syntax_modes() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let src = "identity(x: int) -> int = (x + 0) * 1;\nview = identity::residual;\n";
        let unit = compile_source_with_mode("view.zed", src, CompileConfig::default(), mode)?;
        assert!(
            !unit.has_errors(),
            "{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing input")?;
        let res = unit.residual().ok_or("missing residual")?;
        let [view] = &unit.staged.staging.residual_views[..] else {
            return Err("missing introspection view".into());
        };
        assert_eq!(unit.staged.staging.bta_analyzed, elab.module.nodes.len());
        let query_graph = &unit
            .staged
            .staging
            .queried_residual
            .as_ref()
            .ok_or("missing queried graph")?
            .residual_module;
        assert_eq!(
            view.residual_digest,
            zed_zir::alpha_hash_module(query_graph, &unit.interner)?
        );
        assert_eq!(
            query_graph
                .funcs
                .get(view.func_id)
                .ok_or("missing queried function")?
                .body,
            view.body
        );
        assert!(unit.staged.staging.mix_nodes_eliminated > 0);
        assert!(res.residual_module.nodes.len() < elab.module.nodes.len());
        assert!(
            res.residual_module
                .nodes
                .iter_enumerated()
                .all(|(_, n)| !matches!(
                    n.kind,
                    zed_zir::NodeKind::Prim(zed_zir::PrimOp::Add | zed_zir::PrimOp::Mul)
                ))
        );
        for (bad, code) in [
            (
                "f(x: int) -> int = x; g() = f::residual;",
                "E_INTROSPECT_STAGE_VIOLATION",
            ),
            ("f(x: int) = x::residual;", "E_INTROSPECT_DECL_REQUIRED"),
            (
                "@cryptosafe\nf(x: int) -> int = x; v = f::residual;",
                "E_INTROSPECT_STAGE_VIOLATION",
            ),
            (
                "f(x: int with taint(#secret)) -> int = x; v = f::residual;",
                "E_INTROSPECT_STAGE_VIOLATION",
            ),
            (
                "f(x: int with taint(#untrusted)) -> int = x; v = f::residual;",
                "E_INTROSPECT_STAGE_VIOLATION",
            ),
            (
                "f(x: int) = x; v = f::residual; main() = v;",
                "E_INTROSPECT_STAGE_VIOLATION",
            ),
        ] {
            let bad = compile_source_with_mode("bad.zed", bad, CompileConfig::default(), mode)?;
            assert!(
                bad.diagnostics.as_slice().iter().any(|d| d.code.0 == code),
                "{:?}",
                bad.diagnostics
            );
        }
    }
    Ok(())
}

#[test]
fn workspace_frontiers_preserve_linked_code_and_diagnostics() -> TestRes {
    let tmp = TempDir::new("workspace-frontier")?;
    let entry = tmp.path.join("main.zed");
    std::fs::write(tmp.path.join("zed.manifest"), "version = \"0.1.0\";")?;
    std::fs::write(tmp.path.join("left.zed"), "value(x: int) -> int = x + 1;")?;
    std::fs::write(tmp.path.join("right.zed"), "value(x: int) -> int = x * 2;")?;
    for body in ["left.value(1) + right.value(20)", "\"wrong\""] {
        std::fs::write(
            &entry,
            format!("import left;\nimport right;\nmain() -> int = {body};"),
        )?;
        let mut first = None;
        for link_workers in [1, 2, 4] {
            let ws = compile_workspace_file(
                &entry,
                PackageConfig {
                    link_workers,
                    ..Default::default()
                },
            )?;
            assert_eq!(ws.unit_count(), 3);
            assert_eq!(ws.has_errors(), body == "\"wrong\"");
            let compiled = ws.compiled.as_ref().ok_or("missing compiled unit")?;
            assert_eq!(
                compiled.staged.staging.parallel_link_units,
                if link_workers > 1 { 2 } else { 0 }
            );
            let hash = compiled
                .residual()
                .map(|r| zed_zir::alpha_hash_module(&r.residual_module, &compiled.interner))
                .transpose()?;
            let artifact = (
                ws.render_diagnostics(DiagFormat::Plain),
                hash,
                ws.linked_source,
            );
            assert_eq!(first.get_or_insert_with(|| artifact.clone()), &artifact);
        }
    }
    Ok(())
}

#[test]
fn source_projection_returns_a_native_callable_and_rechecks_admission() -> TestRes {
    use zed_driver::{RtJitCompileOutcome, RtJitEngine, RunConfig};
    use zed_stage::rt_compile::{CompileCapabilityGrant, InputTaint, RtCompileConfig};
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let src = "add(x: int, y: int) -> int = x + y;";
        let mut unit = compile_source_with_mode("math.zed", src, CompileConfig::default(), mode)?;
        let mut engine = RtJitEngine::new(Default::default(), Default::default(), unit.atoms);
        let cap = CompileCapabilityGrant::new(1, "test", Default::default());
        let expr = "compile(add, 40)";
        let outcome = engine.compile_expression(
            &mut unit,
            expr,
            mode,
            InputTaint::Clean,
            Some(&cap),
            RtCompileConfig::default(),
        )?;
        let RtJitCompileOutcome::Compiled {
            key,
            target_func: Some(func),
            ..
        } = outcome
        else {
            return Err("missing native projection".into());
        };
        let result = engine.invoke_cached_func(
            key,
            func,
            &[zed_kernel::Value::Int(2.into())],
            &unit.interner,
            &RunConfig::default(),
        )?;
        assert_eq!(result.canonical, "int:42");
        assert_eq!(result.live_objects, 0);
        for (grant, taint) in [
            (None, InputTaint::Clean),
            (Some(&cap), InputTaint::Untrusted),
            (Some(&cap), InputTaint::Secret),
        ] {
            assert!(
                engine
                    .compile_expression(&mut unit, expr, mode, taint, grant, Default::default())
                    .is_err()
            );
        }
        for bad in [
            "",
            "add",
            "add(1)",
            "compile()",
            "compile(missing)",
            "compile(1)",
            "compile(add, x: 3)",
            "compile(add, true)",
            "compile(add, user_input)",
        ] {
            assert!(
                engine
                    .compile_expression(
                        &mut unit,
                        bad,
                        mode,
                        InputTaint::Clean,
                        Some(&cap),
                        Default::default()
                    )
                    .is_err(),
                "{bad}"
            );
        }
        assert_eq!(engine.telemetry().jit_compiles, 1);
    }
    Ok(())
}

#[test]
fn tight_limits_residualize_and_block_unverified_residual_views() -> TestRes {
    let tight = CompileConfig {
        stage_limits: zed_stage::StageLimits {
            work_limit: 2,
            mem_limit_bytes: 64 * 1024,
        },
        use_prelude: false,
        ..CompileConfig::default()
    };
    let ok_src = "k = (1 + 2) * (3 + 4) - 11;\nmain() -> int = 5 + k;\n";
    let ok_unit = compile_source_with_mode("tight.zed", ok_src, tight, SyntaxMode::Legacy)?;
    assert!(!ok_unit.has_errors(), "{:?}", ok_unit.diagnostics);
    assert_eq!(ok_unit.staged.staging.bta_analyzed, 0);
    let out = zed_driver::run_jit(&ok_unit, &Default::default(), None)?;
    assert_eq!((out.live_objects, out.canonical.as_str()), (0, "int:15"));

    let prot_src = "@cryptosafe\nf(x: int) -> int = x;\nview = f::residual;\n";
    let prot_unit = compile_source_with_mode("tight_cs.zed", prot_src, tight, SyntaxMode::Legacy)?;
    assert!(
        prot_unit
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.0 == "E_INTROSPECT_STAGE_VIOLATION"),
        "tight budget must fail closed on f::residual: {:?}",
        prot_unit.diagnostics
    );
    Ok(())
}

#[test]
fn residual_query_dead_arm_spec_dedup_and_secret_non_specialization() -> TestRes {
    let dead_arm_src =
        "f(x: int) -> int = x + 1;\nmain() -> int = if false { f::residual; 0 } else { f(41) };\n";
    let dead_unit = compile_source_with_mode(
        "dead_view.zed",
        dead_arm_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(!dead_unit.has_errors(), "{:?}", dead_unit.diagnostics);

    let dedup_src = "k = 1;\n\
                     scale(mode: int, x: int) -> int = if mode > 0 { x * 2 } else { x + 1 };\n\
                     main() -> int = scale(1, 5) + scale(2, 6);\n\
                     scale::residual;\n";
    let dedup_unit = compile_source_with_mode(
        "dedup_view.zed",
        dedup_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(!dedup_unit.has_errors(), "{:?}", dedup_unit.diagnostics);
    assert_eq!(dedup_unit.staged.staging.residual_views.len(), 1);
    assert!(
        dedup_unit.staged.staging.residual_views[0]
            .canonical_spec
            .is_some()
    );

    let unresolved_unit = compile_source_with_mode(
        "unresolved_view.zed",
        "v = missing_fn::residual;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(
        unresolved_unit
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.0 == "E_INTROSPECT_DECL_REQUIRED"),
        "{:?}",
        unresolved_unit.diagnostics
    );

    let missing_body_src = "local dead_helper(x: int) -> int = x + 1;\n\
                            main() -> int = 7;\n\
                            view = dead_helper::residual;\n";
    let missing_unit = compile_source_with_mode(
        "missing_body.zed",
        missing_body_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(
        missing_unit
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.0 == "E_INTROSPECT_STAGE_VIOLATION"),
        "{:?}",
        missing_unit.diagnostics
    );
    Ok(())
}

#[test]
fn secret_and_untrusted_params_never_specialize() -> TestRes {
    let sec_src = "sec_add(k: int with taint(#secret), y: int) -> int = k + y;\n\
                   unt_add(u: int with taint(#untrusted), y: int) -> int = u + y;\n\
                   main() -> int = sec_add(10, 20) + unt_add(5, 7);\n";
    let sec_unit = compile_source_with_mode(
        "sec_nospec.zed",
        sec_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(!sec_unit.has_errors(), "{:?}", sec_unit.diagnostics);
    assert_eq!(sec_unit.staged.staging.mix_specializations, 0);
    let out = zed_driver::run_jit(&sec_unit, &Default::default(), None)?;
    assert_eq!((out.live_objects, out.canonical.as_str()), (0, "int:42"));
    Ok(())
}

#[test]
fn compile_expression_enforces_taint_and_cryptosafe_guards() -> TestRes {
    use zed_driver::{RtJitEngine, RtJitError};
    use zed_stage::rt_compile::{
        CompileCapabilityGrant, InputTaint, RtCompileConfig, RtCompileError, RtCompileRefusal,
    };
    let src = "@cryptosafe\ncs_fn(x: int) -> int = x + 1;\n\
               sec_fn(x: int with taint(#secret), y: int) -> int = x + y;\n\
               unt_fn(x: int with taint(#untrusted), y: int) -> int = x + y;\n";
    let mut unit =
        compile_source_with_mode("sec.zed", src, CompileConfig::default(), SyntaxMode::Legacy)?;
    let mut engine = RtJitEngine::new(Default::default(), Default::default(), unit.atoms);
    let cap = CompileCapabilityGrant::new(7, "sec-test", Default::default());
    let cfg = RtCompileConfig::default();
    for (expr, untrusted) in [
        ("compile(cs_fn, 1)", false),
        ("compile(sec_fn, 1)", false),
        ("compile(unt_fn, 1)", true),
    ] {
        let res = engine.compile_expression(
            &mut unit,
            expr,
            SyntaxMode::Legacy,
            InputTaint::Clean,
            Some(&cap),
            cfg.clone(),
        );
        let ok = if untrusted {
            matches!(
                res,
                Err(RtJitError::RtCompile(RtCompileError::Refused(
                    RtCompileRefusal::TaintedStaticInput { index: Some(0) }
                )))
            )
        } else {
            matches!(
                res,
                Err(RtJitError::RtCompile(RtCompileError::Refused(
                    RtCompileRefusal::SecretInputForbidden { .. }
                )))
            )
        };
        assert!(ok, "{expr}: {res:?}");
    }
    Ok(())
}

#[test]
fn compile_expression_enforces_budget_and_compile_errors() -> TestRes {
    use zed_driver::{RtJitEngine, RtJitError};
    use zed_stage::rt_compile::{CompileCapabilityGrant, InputTaint, RtCompileConfig};
    let mode = SyntaxMode::Legacy;
    let mut unit = compile_source_with_mode(
        "add.zed",
        "add(x: int, y: int) -> int = x + y;\n",
        CompileConfig::default(),
        mode,
    )?;
    let mut engine = RtJitEngine::new(Default::default(), Default::default(), unit.atoms);
    let cap = CompileCapabilityGrant::new(7, "err-test", Default::default());
    let cfg = RtCompileConfig::default();
    let tiny = zed_stage::StageLimits {
        work_limit: 100,
        mem_limit_bytes: 4,
    };
    let tiny_cap = CompileCapabilityGrant::new(8, "tiny", tiny);
    assert!(matches!(
        engine.compile_expression(
            &mut unit,
            "compile(add, 40)",
            mode,
            InputTaint::Clean,
            Some(&tiny_cap),
            cfg.clone().with_limits(tiny),
        ),
        Err(RtJitError::Stage(
            zed_stage::StageError::MemoryLimitExceeded { limit: 4 }
        ))
    ));
    let mut bad_unit = compile_source_with_mode(
        "err.zed",
        "bad: int = true;\n",
        CompileConfig::default(),
        mode,
    )?;
    assert!(matches!(
        engine.compile_expression(
            &mut bad_unit,
            "compile(bad, 1)",
            mode,
            InputTaint::Clean,
            Some(&cap),
            cfg.clone()
        ),
        Err(RtJitError::Driver(
            zed_driver::DriverError::CompileFailed { .. }
        ))
    ));
    assert!(matches!(
        engine.compile_expression(
            &mut unit,
            "compile(add,",
            mode,
            InputTaint::Clean,
            Some(&cap),
            cfg
        ),
        Err(RtJitError::Driver(zed_driver::DriverError::Syntax(_)))
    ));
    Ok(())
}

#[test]
fn compile_expression_supports_scalar_and_string_literals() -> TestRes {
    use zed_driver::{RtJitCompileOutcome, RtJitEngine, RunConfig};
    use zed_stage::rt_compile::{CompileCapabilityGrant, InputTaint, RtCompileConfig};
    let src = "pick_bool(b: bool, x: int) -> int = if b { x + 1 } else { x - 1 };\n\
               greet(prefix: Utf8String, name: Utf8String) -> Utf8String = prefix ++ name;\n\
               scale_rat(k: rat, x: rat) -> rat = k + x;\n\
               add(x: int, y: int) -> int = x + y;\n";
    let mut unit = compile_source_with_mode(
        "lits.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let mut engine = RtJitEngine::new(Default::default(), Default::default(), unit.atoms);
    let cap = CompileCapabilityGrant::new(9, "lit-test", Default::default());

    for (expr, dyn_arg, want) in [
        (
            "compile(pick_bool, true)",
            zed_kernel::Value::Int(41.into()),
            "int:42",
        ),
        (
            "compile(greet, \"hi \")",
            zed_kernel::Value::Str("zed".to_owned()),
            "str:\"hi zed\"",
        ),
        (
            "compile(add, -2)",
            zed_kernel::Value::Int(44.into()),
            "int:42",
        ),
    ] {
        let RtJitCompileOutcome::Compiled {
            key,
            target_func: Some(func),
            ..
        } = engine.compile_expression(
            &mut unit,
            expr,
            SyntaxMode::Legacy,
            InputTaint::Clean,
            Some(&cap),
            RtCompileConfig::default(),
        )?
        else {
            return Err(format!("expected compiled outcome for {expr}").into());
        };
        let res = engine.invoke_cached_func(
            key,
            func,
            &[dyn_arg],
            &unit.interner,
            &RunConfig::default(),
        )?;
        assert_eq!((res.live_objects, res.canonical.as_str()), (0, want));
    }

    let rat_out = engine.compile_expression(
        &mut unit,
        "compile(scale_rat, 1.5r)",
        SyntaxMode::Legacy,
        InputTaint::Clean,
        Some(&cap),
        RtCompileConfig::default(),
    )?;
    assert!(matches!(rat_out, RtJitCompileOutcome::Compiled { .. }));
    Ok(())
}
