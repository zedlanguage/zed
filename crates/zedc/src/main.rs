//! Thin command-line driver binary (`zedc`) for the Zed compiler (`R1-09`).
//!
//! Supports `run`, `build`, `check`, `fmt`, `test`, `replay`, and `info` with
//! zero hidden global state and `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

mod commands;

use std::path::PathBuf;

use anyhow::Result;
use clap::{Parser, Subcommand, ValueEnum};
use zed_driver::{AotOutputMode, DEFAULT_STACK_LIMIT, DiagFormat, OptLevel};

use crate::commands::{
    BuildArgs, RunArgs, cmd_build, cmd_check, cmd_fmt, cmd_replay, cmd_run, cmd_test,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub(crate) enum CliDiagFormat {
    Plain,
    Ansi,
    Json,
}

impl From<CliDiagFormat> for DiagFormat {
    fn from(value: CliDiagFormat) -> Self {
        match value {
            CliDiagFormat::Plain => Self::Plain,
            CliDiagFormat::Ansi => Self::Ansi,
            CliDiagFormat::Json => Self::Json,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub(crate) enum CliOptLevel {
    Fast,
    Speed,
}

impl From<CliOptLevel> for OptLevel {
    fn from(value: CliOptLevel) -> Self {
        match value {
            CliOptLevel::Fast => Self::Fast,
            CliOptLevel::Speed => Self::Speed,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub(crate) enum CliOutputMode {
    Print,
    Silent,
    ExitCode,
}

impl From<CliOutputMode> for AotOutputMode {
    fn from(value: CliOutputMode) -> Self {
        match value {
            CliOutputMode::Print => Self::PrintResult,
            CliOutputMode::Silent => Self::Silent,
            CliOutputMode::ExitCode => Self::ExitCode,
        }
    }
}

#[derive(Debug, Parser)]
#[command(
    name = "zedc",
    version,
    about = "The Zed programming language compiler"
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
pub(crate) enum Command {
    /// Compile and run a Zed file natively via Cranelift JIT.
    Run {
        /// Path to the `.zed` source file.
        file: PathBuf,
        /// Maximum recursion call depth before `#stackOverflow`.
        #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
        stack_limit: u32,
        /// Optional path to write a deterministic `ZEDRLOG1` port replay log.
        #[arg(long)]
        replay_record: Option<PathBuf>,
        /// Cranelift optimization level (`fast` or `speed`).
        #[arg(long, value_enum, default_value_t = CliOptLevel::Fast)]
        opt: CliOptLevel,
        /// Disable proof-driven lowering optimizations.
        #[arg(long)]
        no_proof_opts: bool,
    },
    /// Compile a Zed file into a standalone native ELF executable via LLD.
    Build {
        /// Path to the `.zed` source file.
        file: PathBuf,
        /// Destination executable path.
        #[arg(short = 'o', long = "output")]
        output: PathBuf,
        /// Strip symbol and debug tables (`--strip-all`) for minimal `< 1 MB` binaries.
        #[arg(long)]
        strip: bool,
        /// Disable DWARF5 debug-line section emission.
        #[arg(long)]
        no_dwarf: bool,
        /// Cranelift optimization level (`fast` or `speed`).
        #[arg(long, value_enum, default_value_t = CliOptLevel::Speed)]
        opt: CliOptLevel,
        /// Maximum recursion call depth baked into the executable.
        #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
        stack_limit: u32,
        /// Executable output protocol (`print`, `silent`, or `exit-code`).
        #[arg(long, value_enum, default_value_t = CliOutputMode::Print)]
        output_mode: CliOutputMode,
    },
    /// Run interleaved type checking and partial evaluation, rendering diagnostics.
    Check {
        /// Path to the `.zed` source file.
        file: PathBuf,
        /// Diagnostic rendering format (`plain`, `ansi`, or `json`).
        #[arg(long, value_enum, default_value_t = CliDiagFormat::Plain)]
        format: CliDiagFormat,
    },
    /// Canonically format a Zed source file in `O(n)` time.
    Fmt {
        /// Path to the `.zed` source file.
        file: PathBuf,
        /// Verify formatting without modifying the file on disk.
        #[arg(long)]
        check: bool,
    },
    /// Execute inline `test { ... }` declarations natively via Cranelift JIT.
    Test {
        /// Path to the `.zed` source file.
        file: PathBuf,
        /// Maximum recursion call depth per test case.
        #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
        stack_limit: u32,
    },
    /// Deterministically replay a Zed file against a recorded `ZEDRLOG1` log.
    Replay {
        /// Path to the `.zed` source file.
        file: PathBuf,
        /// Path to the recorded `.zedrlog` file.
        log: PathBuf,
        /// Maximum recursion call depth during replay.
        #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
        stack_limit: u32,
    },
    /// Print compiler version metadata.
    Info,
}

pub(crate) fn execute(command: Command) -> Result<String> {
    match command {
        Command::Run {
            file,
            stack_limit,
            replay_record,
            opt,
            no_proof_opts,
        } => cmd_run(&RunArgs {
            file: &file,
            stack_limit,
            replay_record: replay_record.as_deref(),
            opt: opt.into(),
            enable_proof_opts: !no_proof_opts,
        }),
        Command::Build {
            file,
            output,
            strip,
            no_dwarf,
            opt,
            stack_limit,
            output_mode,
        } => cmd_build(&BuildArgs {
            file: &file,
            output: &output,
            strip,
            emit_dwarf: !no_dwarf,
            opt: opt.into(),
            stack_limit,
            output_mode: output_mode.into(),
        }),
        Command::Check { file, format } => cmd_check(&file, format.into()),
        Command::Fmt { file, check } => cmd_fmt(&file, check),
        Command::Test { file, stack_limit } => cmd_test(&file, stack_limit),
        Command::Replay {
            file,
            log,
            stack_limit,
        } => cmd_replay(&file, &log, stack_limit),
        Command::Info => Ok(format!("zedc {}", env!("CARGO_PKG_VERSION"))),
    }
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    let out = execute(cli.command)?;
    if !out.is_empty() {
        println!("{out}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cli_enum_conversions_and_info_parse() {
        let info = execute(Command::Info).unwrap();
        assert!(info.starts_with("zedc "));
        let parsed = Cli::try_parse_from(["zedc", "info"]).unwrap();
        assert!(matches!(parsed.command, Command::Info));
        assert_eq!(DiagFormat::from(CliDiagFormat::Plain), DiagFormat::Plain);
        assert_eq!(DiagFormat::from(CliDiagFormat::Ansi), DiagFormat::Ansi);
        assert_eq!(DiagFormat::from(CliDiagFormat::Json), DiagFormat::Json);
        assert_eq!(OptLevel::from(CliOptLevel::Fast), OptLevel::Fast);
        assert_eq!(OptLevel::from(CliOptLevel::Speed), OptLevel::Speed);
        assert_eq!(
            AotOutputMode::from(CliOutputMode::Print),
            AotOutputMode::PrintResult
        );
        assert_eq!(
            AotOutputMode::from(CliOutputMode::Silent),
            AotOutputMode::Silent
        );
        assert_eq!(
            AotOutputMode::from(CliOutputMode::ExitCode),
            AotOutputMode::ExitCode
        );
    }
}
