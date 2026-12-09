//! Source-level port parity and capability checks at the offline-to-live boundary.
#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, DriverError, OracleConfig, ReplayBoundaryMode, SyntaxMode, WaveBatch,
    WaveScriptStep, compile_source_with_mode, record_waves, replay_waves,
    verify_cli_differential_with_mode,
};
use zed_rt::{MockPortHost, PortCaps, PortError, ReplayWaveStamp};
use zed_zir::{NodeKind, PortOp};

#[test]
fn compiled_stdio_has_two_observable_pushes_in_each_tier() -> Result<(), Box<dyn Error>> {
    let cases = [
        (
            SyntaxMode::Legacy,
            "r5_legacy",
            include_str!("r5_legacy.zed"),
        ),
        (SyntaxMode::DotAssign, "r5_dot", include_str!("r5_dot.zed")),
    ];
    for (mode, tag, src) in cases {
        let unit =
            compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
        assert!(
            !unit.has_errors(),
            "{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        for module in [
            &unit.elaborated().ok_or("missing pre-PE module")?.module,
            &unit
                .residual()
                .ok_or("missing post-PE module")?
                .residual_module,
        ] {
            let targets: Vec<_> = module
                .nodes
                .as_slice()
                .iter()
                .filter_map(|node| match node.kind {
                    NodeKind::PortCall {
                        port,
                        op: PortOp::Push,
                    } => unit.interner.resolve(port),
                    _ => None,
                })
                .collect();
            assert_eq!(targets, ["stdout", "stderr"]);
        }
        let cfg = OracleConfig {
            port_caps: PortCaps::stdio()
                .with_log(true)
                .allow_read("fixtures")?
                .allow_write("out")?
                .allow_env("R5_INPUT")?
                .allow_proc_spawn(
                    zed_rt::port_proc::ProcGrant::new("/usr/bin/true")?.allow_env("R5_INPUT")?,
                ),
            ..OracleConfig::default()
        };
        let cfg_jit = zed_driver::RunConfig {
            port_caps: cfg.port_caps.clone(),
            ..Default::default()
        };
        let replay = zed_driver::port_replay::record_and_replay_cli(
            &unit,
            &["program", "input"],
            &cfg_jit,
            MockPortHost::new(cfg.port_caps.clone()),
        )?;
        assert_eq!(replay.events_verified, 2);
        assert_eq!(replay.run.live_objects, 0);
        assert_eq!(replay.stdout, b"input");
        assert_eq!(replay.stderr, b"diagnostic");
        let report =
            verify_cli_differential_with_mode(tag, src, &["program", "input"], &cfg, mode)?;
        for stdout in [
            report.kernel_stdout,
            report.jit_pre_pe_stdout,
            report.jit_post_pe_stdout,
            report.aot_stdout,
        ] {
            assert_eq!(stdout, b"input");
        }
        for stderr in [
            report.kernel_stderr,
            report.jit_pre_pe_stderr,
            report.jit_post_pe_stderr,
            report.aot_stderr,
        ] {
            assert_eq!(stderr, b"diagnostic");
        }
        assert_eq!(report.exit_code, 0);
        assert!(report.aot_size_bytes < 1_000_000);
        eprintln!(
            "{tag} four tiers agree, stripped ELF {} bytes",
            report.aot_size_bytes
        );
    }
    Ok(())
}

#[test]
fn continue_intersects_live_host_grants_at_the_wave_boundary() -> Result<(), Box<dyn Error>> {
    let caps = PortCaps::deny_all();
    let waves = [WaveBatch {
        stamp: ReplayWaveStamp::new(1, 0),
        input_digest: 9,
        steps: vec![WaveScriptStep::FileWrite {
            path: "out".into(),
            bytes: b"write".to_vec(),
        }],
    }];
    let (_, log, _) = record_waves(MockPortHost::new(caps.clone()), &[])?;
    let err = replay_waves(
        caps.clone(),
        &log.encode_v3(),
        &waves,
        ReplayBoundaryMode::Continue {
            stop_before_wave: Some(1),
        },
        Some(MockPortHost::new(caps.allow_write("out")?)),
        None,
    );
    assert!(matches!(
        err,
        Err(DriverError::Port(PortError::PermissionDenied { .. }))
    ));
    Ok(())
}

#[test]
fn clock_read_returns_one_recorded_pair_and_propagates_denial() -> Result<(), Box<dyn Error>> {
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ZirType, plan_module_rc};
    let mut names = zed_intern::Interner::new();
    let atoms = zed_codegen::AtomTable::from_interner(&mut names);
    let clock = names.intern("clock");
    let sp = zed_span::Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (main, region, _) = b.begin_function(names.intern("main"), &[], true, sp)?;
    b.set_entry(main);
    let (_, start) = b.emit_const(region, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, read) = b.emit_port_call(
        region,
        clock,
        PortOp::Read,
        &[start],
        &[EdgeFact::unknown(), EdgeFact::typed(ZirType::State(clock))],
        sp,
    )?;
    b.set_region_results(region, &[read[0]])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let jit = zed_codegen::JitModule::compile(
        &module,
        &rc,
        zed_codegen::JitConfig {
            atoms,
            ..Default::default()
        },
    )?;
    let limited = zed_rt::MainLimits::unbounded().with_steps(1);
    let host = MockPortHost::new(PortCaps::deny_all().with_clock(true));
    let mut ctx = zed_rt::RtContext::with_main_limits(limited).with_ports(Box::new(host));
    let reading = jit.call_entry_owned(&mut ctx)?;
    ctx.heap.release(reading)?;
    assert_eq!(jit.call_entry(&mut ctx)?, zed_rt::Word::atom(atoms.timeout));
    assert_eq!(ctx.heap.live_objects(), 0);
    for allow in [false, true] {
        let cfg = zed_driver::RunConfig {
            port_caps: PortCaps::deny_all().with_clock(allow),
            ..Default::default()
        };
        let host = MockPortHost::new(cfg.port_caps.clone()).with_clock(314, 27, 1);
        let (run, log) = zed_driver::run_zir_recorded(&module, &rc, atoms, &names, &cfg, host)?;
        assert_eq!(log.len(), usize::from(allow));
        if allow {
            assert_eq!(run.canonical, "tuple:(int:314,int:27)");
        } else {
            assert_eq!(run.surface, "#permissionDenied");
        }
        let replay = zed_driver::replay_zir(&module, &rc, atoms, &names, log, &cfg)?;
        assert_eq!(run.canonical, replay.run.canonical);
        assert_eq!(run.live_objects, 0);
        assert_eq!(replay.run.live_objects, 0);
    }
    Ok(())
}

#[test]
fn narrowing_mock_grants_preserves_files_and_revokes_logger_access() -> Result<(), Box<dyn Error>> {
    use zed_rt::RtPortHost;
    use zed_rt::port_log::LogKeypath;
    let caps = PortCaps::stdio().with_log(true).allow_read("work")?;
    let mut host = MockPortHost::new(caps)
        .with_file("work/data", b"retained")?
        .restrict_to(&PortCaps::deny_all().allow_read("work/data")?);
    assert_eq!(host.file_read("work/data")?, b"retained");
    assert!(host.file_read("work/other").is_err());
    assert!(host.stdout_write(b"denied").is_err());
    assert!(
        host.logger_mut()
            .log(LogKeypath::new(vec![2]), "denied")
            .is_err()
    );
    Ok(())
}

#[test]
fn cross_tier_replay_detects_a_changed_write_and_missing_entry() -> Result<(), Box<dyn Error>> {
    use zed_driver::port_replay::record_and_replay_cli;
    let compile = |s: &str| {
        compile_source_with_mode(
            "changed.zed",
            s,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )
    };
    let src = include_str!("r5_dot.zed");
    let mut unit = compile(src)?;
    unit.staged.residual = compile(&src.replace("diagnostic", "different"))?
        .staged
        .residual;
    let caps = PortCaps::stdio();
    for use_residual in [false, true] {
        let cfg = zed_driver::RunConfig {
            use_residual,
            port_caps: caps.clone(),
            ..Default::default()
        };
        let result = record_and_replay_cli(
            &unit,
            &["prog", "arg"],
            &cfg,
            MockPortHost::new(caps.clone()),
        );
        assert!(matches!(
            result,
            Err(DriverError::Port(PortError::ReplayMismatch { .. }))
        ));
    }
    unit.staged
        .residual
        .as_mut()
        .ok_or("missing residual")?
        .residual_module
        .entry = None;
    for use_residual in [false, true] {
        let cfg = zed_driver::RunConfig {
            use_residual,
            port_caps: caps.clone(),
            ..Default::default()
        };
        let result = record_and_replay_cli(
            &unit,
            &["prog", "arg"],
            &cfg,
            MockPortHost::new(caps.clone()),
        );
        assert!(matches!(result, Err(DriverError::MissingEntry)));
    }
    Ok(())
}

#[test]
fn replay_detects_changed_return_even_when_both_tiers_have_empty_logs() -> Result<(), Box<dyn Error>>
{
    use zed_driver::{RunConfig, compile_source, port_replay::record_and_replay_cli};
    let compile = |src: &str| compile_source("result.zed", src, CompileConfig::default());
    let mut unit = compile("main() -> int = 1;")?;
    unit.staged.residual = compile("main() -> int = 2;")?.staged.residual;
    let cfg = RunConfig {
        use_residual: false,
        ..Default::default()
    };
    let result = record_and_replay_cli(
        &unit,
        &["prog"],
        &cfg,
        MockPortHost::new(cfg.port_caps.clone()),
    );
    assert!(
        matches!(result, Err(DriverError::OracleMismatch { expected, actual, .. }) if expected == "int:1" && actual == "int:2")
    );
    Ok(())
}
