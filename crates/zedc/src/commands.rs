//! Subcommand helpers for `zedc` (`fmt`, `test`, `replay`, and shared I/O).

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, bail};
use zed_driver::{
    AotOutputMode, FormatFileStatus, OptLevel, PackageConfig, PortCaps, ReplayLog, RunConfig,
    compile_workspace_file, format_path, replay_jit, run_tests_file,
};

pub(crate) struct RunArgs<'a> {
    pub(crate) file: &'a Path,
    pub(crate) stack_limit: u32,
    pub(crate) replay_record: Option<&'a Path>,
    pub(crate) opt: OptLevel,
    pub(crate) enable_proof_opts: bool,
    pub(crate) remarks: Option<&'a str>,
    pub(crate) deny_warnings: bool,
}

pub(crate) struct BuildArgs<'a> {
    pub(crate) file: &'a Path,
    pub(crate) output: &'a Path,
    pub(crate) strip: bool,
    pub(crate) emit_dwarf: bool,
    pub(crate) opt: OptLevel,
    pub(crate) stack_limit: u32,
    pub(crate) output_mode: AotOutputMode,
    pub(crate) remarks: Option<&'a str>,
    pub(crate) deny_warnings: bool,
    pub(crate) cpu_tiers: Option<&'a str>,
}

pub(crate) fn read_source(file: &Path) -> Result<(String, String)> {
    let source =
        fs::read_to_string(file).with_context(|| format!("failed to read `{}`", file.display()))?;
    Ok((file.display().to_string(), source))
}

pub(crate) fn write_bytes(path: &Path, data: &[u8]) -> Result<()> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create `{}`", parent.display()))?;
    }
    fs::write(path, data).with_context(|| format!("failed to write `{}`", path.display()))
}

pub(crate) fn default_cli_caps() -> PortCaps {
    PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        clock: true,
        ..PortCaps::default()
    }
}

pub(crate) fn cmd_fmt(path: &Path, check: bool) -> Result<String> {
    let is_dir = fs::metadata(path).map(|m| m.is_dir()).unwrap_or(false);
    let report = format_path(path, check)?;
    if !is_dir && let [single] = report.files.as_slice() {
        return match &single.status {
            FormatFileStatus::Formatted => Ok(format!("formatted {}", single.path.display())),
            FormatFileStatus::Unchanged if check => {
                Ok(format!("{} is formatted", single.path.display()))
            }
            FormatFileStatus::Unchanged => Ok(format!("{} unchanged", single.path.display())),
            FormatFileStatus::NeedsFormat => bail!(
                "formatting check failed: `{}` needs formatting",
                single.path.display()
            ),
            FormatFileStatus::Failed(msg) => bail!("{msg}"),
        };
    }
    let summary = report.render_summary(check);
    if !report.is_clean(check) {
        bail!("{summary}");
    }
    Ok(summary)
}

pub(crate) fn cmd_test(file: &Path, stack_limit: u32) -> Result<String> {
    let cfg = RunConfig {
        stack_limit,
        ..RunConfig::default()
    };
    let report = run_tests_file(file, &cfg)?;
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
    let raw = fs::read(log_path)
        .with_context(|| format!("failed to read replay log `{}`", log_path.display()))?;
    let log = ReplayLog::decode(&raw)
        .with_context(|| format!("invalid replay log `{}`", log_path.display()))?;
    let ws = compile_workspace_file(file, PackageConfig::default())?;
    let unit = ws.require_compiled()?;
    let cfg = RunConfig {
        stack_limit,
        port_caps: default_cli_caps(),
        ..RunConfig::default()
    };
    let out = replay_jit(unit, log, &cfg)?;
    Ok(format!(
        "{}\nreplayed {} ({} events verified)",
        out.run.surface,
        file.display(),
        out.events_verified,
    ))
}

#[cfg(test)]
mod format_cli_tests {
    use std::ffi::OsString;
    use std::fs;
    use std::path::PathBuf;

    use clap::Parser;

    use crate::{Cli, CliDiagFormat, Command, normalize_top_level_format_args};

    use super::cmd_fmt;

    fn parse_cli(args: &[&str]) -> anyhow::Result<Cli> {
        let normalized = normalize_top_level_format_args(args.iter().map(OsString::from));
        Ok(Cli::try_parse_from(normalized)?)
    }

    #[test]
    fn top_level_format_flag_normalizes_all_permutations_without_check_conflict() {
        let p1 = parse_cli(&["zedc", "--format", "src"]).unwrap();
        assert!(matches!(
            p1.command,
            Command::Fmt { ref file, check: false } if file == &PathBuf::from("src")
        ));

        let p2 = parse_cli(&["zedc", "--format=src/a.zed"]).unwrap();
        assert!(matches!(
            p2.command,
            Command::Fmt { ref file, check: false } if file == &PathBuf::from("src/a.zed")
        ));

        let p3 = parse_cli(&["zedc", "--format", "--check", "src"]).unwrap();
        assert!(matches!(
            p3.command,
            Command::Fmt { ref file, check: true } if file == &PathBuf::from("src")
        ));

        let p4 = parse_cli(&["zedc", "--format", "src", "--check"]).unwrap();
        assert!(matches!(
            p4.command,
            Command::Fmt { ref file, check: true } if file == &PathBuf::from("src")
        ));

        let p5 = parse_cli(&["zedc", "--check", "--format", "src"]).unwrap();
        assert!(matches!(
            p5.command,
            Command::Fmt { ref file, check: true } if file == &PathBuf::from("src")
        ));

        let p6 = parse_cli(&["zedc", "--check", "--format=src"]).unwrap();
        assert!(matches!(
            p6.command,
            Command::Fmt { ref file, check: true } if file == &PathBuf::from("src")
        ));

        // Subcommand `check <file> --format json` MUST stay untouched!
        let p7 = parse_cli(&["zedc", "check", "app.zed", "--format", "json"]).unwrap();
        assert!(matches!(
            p7.command,
            Command::Check {
                format: CliDiagFormat::Json,
                ..
            }
        ));

        // No-args / empty `--format=` normalize cleanly and fail clap parsing.
        assert!(parse_cli(&["zedc"]).is_err());
        assert!(parse_cli(&["zedc", "--format"]).is_err());
    }

    #[test]
    fn cmd_fmt_handles_directory_tree_and_per_file_failure_isolation() {
        let dir = std::env::temp_dir().join(format!("zedc-cmd-fmt-tree-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        // Missing path exercises `format_path(path, check)?` error return.
        assert!(cmd_fmt(&dir.join("missing.zed"), false).is_err());

        let good = dir.join("good.zed");
        let broken = dir.join("broken.zed");
        fs::write(&good, "f(x:int)->int = x+1;\n").unwrap();
        fs::write(&broken, "bad(x = ;\n").unwrap();

        // Single broken file fails without touching disk.
        assert!(cmd_fmt(&broken, false).is_err());
        assert_eq!(fs::read_to_string(&broken).unwrap(), "bad(x = ;\n");

        // Directory `--check` fails and leaves both files untouched.
        let chk_err = cmd_fmt(&dir, true).unwrap_err().to_string();
        assert!(chk_err.contains("1 need formatting, 1 failed"));
        assert_eq!(fs::read_to_string(&good).unwrap(), "f(x:int)->int = x+1;\n");

        // Directory format formats `good.zed`, leaves `broken.zed` untouched, exits non-zero.
        let fmt_err = cmd_fmt(&dir, false).unwrap_err().to_string();
        assert!(fmt_err.contains("1 formatted, 0 unchanged, 1 failed"));
        assert_eq!(
            fs::read_to_string(&good).unwrap(),
            "f(x: int) -> int = x + 1;\n"
        );
        assert_eq!(fs::read_to_string(&broken).unwrap(), "bad(x = ;\n");

        // Removing broken file lets both format and `--check` succeed cleanly.
        fs::remove_file(&broken).unwrap();
        let ok_fmt = cmd_fmt(&dir, false).unwrap();
        assert!(ok_fmt.contains("0 formatted, 1 unchanged, 0 failed"));
        let ok_chk = cmd_fmt(&dir, true).unwrap();
        assert!(ok_chk.contains("1 formatted, 0 need formatting, 0 failed"));

        let _ = fs::remove_dir_all(&dir);
    }
}
