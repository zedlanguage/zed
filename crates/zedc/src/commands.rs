//! Subcommand handlers for `zedc` (`run`, `build`, `check`, `fmt`, `test`, `replay`).

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, bail};
use zed_driver::{
    AotOutputMode, BuildConfig, CompileConfig, DiagFormat, OptLevel, PortCaps, ReplayLog,
    RunConfig, StdPortHost, build_aot, compile_source, format_source, replay_jit, run_jit,
    run_jit_recorded, run_tests_source,
};

pub(crate) struct RunArgs<'a> {
    pub(crate) file: &'a Path,
    pub(crate) stack_limit: u32,
    pub(crate) replay_record: Option<&'a Path>,
    pub(crate) opt: OptLevel,
    pub(crate) enable_proof_opts: bool,
}

pub(crate) struct BuildArgs<'a> {
    pub(crate) file: &'a Path,
    pub(crate) output: &'a Path,
    pub(crate) strip: bool,
    pub(crate) emit_dwarf: bool,
    pub(crate) opt: OptLevel,
    pub(crate) stack_limit: u32,
    pub(crate) output_mode: AotOutputMode,
}

fn read_source(file: &Path) -> Result<(String, String)> {
    let source =
        fs::read_to_string(file).with_context(|| format!("failed to read `{}`", file.display()))?;
    Ok((file.display().to_string(), source))
}

fn write_bytes(path: &Path, data: &[u8]) -> Result<()> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create `{}`", parent.display()))?;
    }
    fs::write(path, data).with_context(|| format!("failed to write `{}`", path.display()))
}

fn default_cli_caps() -> PortCaps {
    PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        clock: true,
        ..PortCaps::default()
    }
}

pub(crate) fn cmd_run(args: &RunArgs<'_>) -> Result<String> {
    let (name, source) = read_source(args.file)?;
    let unit = compile_source(&name, &source, CompileConfig::default())?;
    let caps = default_cli_caps();
    let cfg = RunConfig {
        stack_limit: args.stack_limit,
        port_caps: caps.clone(),
        opt_level: args.opt,
        enable_proof_opts: args.enable_proof_opts,
        use_residual: true,
    };
    let out = if let Some(log_path) = args.replay_record {
        let (out, log) = run_jit_recorded(&unit, &cfg, StdPortHost::new(caps))?;
        write_bytes(log_path, &log.encode())?;
        out
    } else {
        run_jit(&unit, &cfg, Some(Box::new(StdPortHost::new(caps))))?
    };
    Ok(out.surface)
}

pub(crate) fn cmd_build(args: &BuildArgs<'_>) -> Result<String> {
    let (name, source) = read_source(args.file)?;
    let unit = compile_source(&name, &source, CompileConfig::default())?;
    let mut cfg = BuildConfig::new(args.output);
    cfg.strip = args.strip;
    cfg.emit_dwarf = args.emit_dwarf;
    cfg.opt_level = args.opt;
    cfg.stack_limit = args.stack_limit;
    cfg.port_caps = default_cli_caps();
    cfg.output_mode = args.output_mode;
    let built = build_aot(&unit, &cfg)?;
    Ok(format!(
        "built {} ({} bytes, stripped={}, dwarf_lines={})",
        built.binary.path.display(),
        built.binary.size_bytes,
        built.binary.stripped,
        built.debug_summary.line_rows,
    ))
}

pub(crate) fn cmd_check(file: &Path, format: DiagFormat) -> Result<String> {
    let (name, source) = read_source(file)?;
    let unit = compile_source(&name, &source, CompileConfig::default())?;
    let rendered = unit.render_diagnostics(format);
    if unit.has_errors() {
        bail!("{rendered}");
    }
    if format == DiagFormat::Json {
        Ok(rendered)
    } else {
        let summary = format!(
            "checked {} (0 errors, max_check_executions={})",
            file.display(),
            unit.metrics().max_check_executions,
        );
        if rendered.is_empty() {
            Ok(summary)
        } else {
            Ok(format!("{}\n{summary}", rendered.trim_end_matches('\n')))
        }
    }
}

pub(crate) fn cmd_fmt(file: &Path, check: bool) -> Result<String> {
    let (name, source) = read_source(file)?;
    let out = format_source(&name, &source)?;
    if check {
        if out.changed {
            bail!(
                "formatting check failed: `{}` needs formatting",
                file.display()
            );
        }
        return Ok(format!("{} is formatted", file.display()));
    }
    if out.changed {
        write_bytes(file, out.formatted.as_bytes())?;
        Ok(format!("formatted {}", file.display()))
    } else {
        Ok(format!("{} unchanged", file.display()))
    }
}

pub(crate) fn cmd_test(file: &Path, stack_limit: u32) -> Result<String> {
    let (name, source) = read_source(file)?;
    let cfg = RunConfig {
        stack_limit,
        ..RunConfig::default()
    };
    let report = run_tests_source(&name, &source, &cfg)?;
    let mut out = String::new();
    for case in &report.cases {
        if case.passed {
            let _ = writeln!(out, "PASS {}", case.name);
        } else {
            let _ = writeln!(
                out,
                "FAIL {}: expected {}, got {}",
                case.name, case.expected, case.actual
            );
        }
    }
    let _ = write!(
        out,
        "test result: {} passed, {} failed",
        report.passed, report.failed
    );
    if report.failed > 0 {
        bail!("{out}");
    }
    Ok(out)
}

pub(crate) fn cmd_replay(file: &Path, log_path: &Path, stack_limit: u32) -> Result<String> {
    let (name, source) = read_source(file)?;
    let raw = fs::read(log_path)
        .with_context(|| format!("failed to read replay log `{}`", log_path.display()))?;
    let log = ReplayLog::decode(&raw)
        .with_context(|| format!("invalid replay log `{}`", log_path.display()))?;
    let unit = compile_source(&name, &source, CompileConfig::default())?;
    let cfg = RunConfig {
        stack_limit,
        port_caps: default_cli_caps(),
        ..RunConfig::default()
    };
    let out = replay_jit(&unit, log, &cfg)?;
    Ok(format!(
        "{}\nreplayed {} ({} events verified)",
        out.run.surface,
        file.display(),
        out.events_verified,
    ))
}

#[cfg(test)]
mod tests {
    use crate::{CliDiagFormat, CliOptLevel, CliOutputMode, Command, execute};

    use super::*;

    #[test]
    fn all_commands_execute_happy_and_error_paths() {
        let dir = std::env::temp_dir().join(format!("zedc-cmd-unit-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let src = dir.join("u.zed");
        fs::write(
            &src,
            "inc(x: int) -> int = x+1 test { 1 -> 2 }\nmain() -> int = inc(41);\n",
        )
        .unwrap();

        assert!(
            execute(Command::Fmt {
                file: src.clone(),
                check: true
            })
            .is_err()
        );
        assert!(
            execute(Command::Fmt {
                file: src.clone(),
                check: false
            })
            .is_ok()
        );
        assert!(
            execute(Command::Fmt {
                file: src.clone(),
                check: true
            })
            .is_ok()
        );
        assert!(
            execute(Command::Fmt {
                file: src.clone(),
                check: false
            })
            .is_ok()
        );
        assert!(
            execute(Command::Check {
                file: src.clone(),
                format: CliDiagFormat::Plain
            })
            .is_ok()
        );
        assert!(
            execute(Command::Check {
                file: src.clone(),
                format: CliDiagFormat::Json
            })
            .is_ok()
        );
        let warn_f = dir.join("warn.zed");
        fs::write(&warn_f, "main() -> int = (1 + 2) else #divByZero -> 0;\n").unwrap();
        let wp = execute(Command::Check {
            file: warn_f.clone(),
            format: CliDiagFormat::Plain,
        })
        .unwrap();
        assert!(wp.contains("warning[") && wp.contains("0 errors"));
        let wa = execute(Command::Check {
            file: warn_f,
            format: CliDiagFormat::Ansi,
        })
        .unwrap();
        assert!(wa.contains("\x1b[") && wa.contains("0 errors"));
        assert!(
            execute(Command::Test {
                file: src.clone(),
                stack_limit: 64
            })
            .is_ok()
        );

        let log = dir.join("sub/r.zedrlog");
        assert_eq!(
            execute(Command::Run {
                file: src.clone(),
                stack_limit: 64,
                replay_record: Some(log.clone()),
                opt: CliOptLevel::Fast,
                no_proof_opts: false,
            })
            .unwrap(),
            "42"
        );
        assert_eq!(
            execute(Command::Run {
                file: src.clone(),
                stack_limit: 64,
                replay_record: None,
                opt: CliOptLevel::Speed,
                no_proof_opts: true,
            })
            .unwrap(),
            "42"
        );
        let rep = execute(Command::Replay {
            file: src.clone(),
            log,
            stack_limit: 64,
        })
        .unwrap();
        assert!(rep.contains("0 events verified"));

        let out_bin = dir.join("u_bin");
        let built = execute(Command::Build {
            file: src.clone(),
            output: out_bin,
            strip: true,
            no_dwarf: false,
            opt: CliOptLevel::Speed,
            stack_limit: 64,
            output_mode: CliOutputMode::Print,
        })
        .unwrap();
        assert!(built.contains("stripped=true"));

        let bad = dir.join("bad.zed");
        fs::write(&bad, "f(x: int) -> int = x + 1\ntest { 1 -> 9 }\n").unwrap();
        assert!(
            execute(Command::Test {
                file: bad.clone(),
                stack_limit: 64
            })
            .is_err()
        );
        fs::write(&bad, "main() -> bool = 1;\n").unwrap();
        assert!(
            execute(Command::Check {
                file: bad.clone(),
                format: CliDiagFormat::Plain
            })
            .is_err()
        );
        assert!(
            execute(Command::Check {
                file: bad.clone(),
                format: CliDiagFormat::Ansi
            })
            .is_err()
        );
        assert!(
            execute(Command::Run {
                file: bad.clone(),
                stack_limit: 64,
                replay_record: None,
                opt: CliOptLevel::Fast,
                no_proof_opts: false,
            })
            .is_err()
        );
        assert!(
            execute(Command::Build {
                file: bad,
                output: dir.join("never_bin"),
                strip: false,
                no_dwarf: true,
                opt: CliOptLevel::Fast,
                stack_limit: 64,
                output_mode: CliOutputMode::Silent,
            })
            .is_err()
        );

        let missing = dir.join("missing.zed");
        assert!(
            execute(Command::Check {
                file: missing.clone(),
                format: CliDiagFormat::Plain
            })
            .is_err()
        );
        assert!(
            execute(Command::Run {
                file: missing.clone(),
                stack_limit: 64,
                replay_record: None,
                opt: CliOptLevel::Fast,
                no_proof_opts: false,
            })
            .is_err()
        );
        assert!(
            execute(Command::Build {
                file: missing.clone(),
                output: dir.join("m_bin"),
                strip: true,
                no_dwarf: false,
                opt: CliOptLevel::Fast,
                stack_limit: 64,
                output_mode: CliOutputMode::Print,
            })
            .is_err()
        );
        assert!(
            execute(Command::Fmt {
                file: missing.clone(),
                check: false
            })
            .is_err()
        );
        assert!(
            execute(Command::Test {
                file: missing.clone(),
                stack_limit: 64
            })
            .is_err()
        );
        assert!(
            execute(Command::Replay {
                file: missing.clone(),
                log: dir.join("sub/r.zedrlog"),
                stack_limit: 64
            })
            .is_err()
        );
        assert!(
            execute(Command::Replay {
                file: src.clone(),
                log: missing,
                stack_limit: 64
            })
            .is_err()
        );
        // Exercise recorded-run failure, replay-log write failure, bad-source test/replay/fmt.
        assert!(
            execute(Command::Run {
                file: dir.join("bad.zed"),
                stack_limit: 64,
                replay_record: Some(dir.join("never.zedrlog")),
                opt: CliOptLevel::Fast,
                no_proof_opts: false,
            })
            .is_err()
        );
        assert!(
            execute(Command::Run {
                file: src.clone(),
                stack_limit: 64,
                replay_record: Some(dir.clone()),
                opt: CliOptLevel::Fast,
                no_proof_opts: false,
            })
            .is_err()
        );
        assert!(
            execute(Command::Test {
                file: dir.join("bad.zed"),
                stack_limit: 64
            })
            .is_err()
        );
        assert!(
            execute(Command::Replay {
                file: dir.join("bad.zed"),
                log: dir.join("sub/r.zedrlog"),
                stack_limit: 64
            })
            .is_err()
        );
        let syntax_err = dir.join("syntax_err.zed");
        fs::write(&syntax_err, "main( -> = ;\n").unwrap();
        assert!(
            execute(Command::Fmt {
                file: syntax_err,
                check: false
            })
            .is_err()
        );
        let bad_log = dir.join("bad.zedrlog");
        fs::write(&bad_log, b"JUNK").unwrap();
        assert!(
            execute(Command::Replay {
                file: src.clone(),
                log: bad_log,
                stack_limit: 64
            })
            .is_err()
        );
        assert!(write_bytes(&dir, b"x").is_err());
        assert!(write_bytes(&src.join("child"), b"x").is_err());
        let _ = fs::remove_dir_all(&dir);
    }
}
