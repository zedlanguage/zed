//! Thin command-line driver binary (`zedc`) for the Zed compiler (`R1-09`, `R2-03`, `R3-02h`).
//!
//! Supports `run`, `build`, `check`, `fmt`, `test`, `replay`, `pin`, `info`,
//! and canonical-source agent commands `skills`, `view`, `query`, `edit`,
//! `dev`, `mem`, `size`, `targets`, and `explain` with zero hidden global state
//! and `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

mod agent_commands;
#[cfg(test)]
mod agent_commands_tests;
mod commands;
#[cfg(test)]
mod commands_tests;
mod inspect_commands;
mod pkg_commands;
mod rewrite_commands;
#[cfg(test)]
mod rewrite_commands_tests;

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::Result;
use clap::{Parser, Subcommand, ValueEnum};
use zed_driver::{AotOutputMode, DEFAULT_STACK_LIMIT, DiagFormat, OptLevel, SyntaxMode};

use crate::agent_commands::{
    DevArgs, EditArgs, QueryArgs, SkillsArgs, ViewArgs, cmd_dev, cmd_edit, cmd_query, cmd_skills,
    cmd_view,
};
use crate::commands::{BuildArgs, CliExitCode, RunArgs, cmd_fmt, cmd_replay, cmd_test};
pub(crate) use crate::commands::{format_json_error_payload, normalize_top_level_format_args};
use crate::inspect_commands::{
    ExplainArgs, InspectArgs, MemArgs, SizeArgs, TargetsArgs, cmd_explain, cmd_inspect, cmd_mem,
    cmd_size, cmd_targets,
};
use crate::pkg_commands::{CheckOpts, cmd_build_pkg, cmd_check_pkg, cmd_pin, cmd_run_pkg};
use crate::rewrite_commands::{RewriteArgs, cmd_rewrite};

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
    about = "The Zed programming language compiler",
    after_help = "Shorthand: `zedc --format [--check] <PATH>` is equivalent to `zedc fmt [--check] <PATH>`."
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
pub(crate) enum Command {
    /// Compile and run a Zed file or multi-unit package natively via Cranelift JIT.
    Run {
        /// Path to the `.zed` entry source file.
        file: PathBuf,
        /// Maximum recursion call depth before `#stackOverflow`.
        #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
        stack_limit: u32,
        /// Optional path to write a deterministic `ZEDRLOG2` port replay log (decodes legacy `ZEDRLOG1`).
        #[arg(long)]
        replay_record: Option<PathBuf>,
        /// Cranelift optimization level (`fast` or `speed`).
        #[arg(long, value_enum, default_value_t = CliOptLevel::Fast)]
        opt: CliOptLevel,
        /// Disable proof-driven lowering optimizations.
        #[arg(long)]
        no_proof_opts: bool,
        /// Require every reachable import and lockfile entry to carry a valid BLAKE3 pin.
        #[arg(long)]
        verify_pins: bool,
        /// Opt-in optimization remarks (`none`, `all`, `opt`, `reuse`, `tailcall`).
        #[arg(long)]
        remarks: Option<String>,
        /// Treat `Severity::Warning` diagnostics as fatal errors (never triggered by `Severity::Remark`).
        #[arg(long)]
        deny_warnings: bool,
        /// Parse using default-local / dot-exposed assignment syntax (`SyntaxMode::DotAssign`).
        #[arg(long)]
        dot_assign: bool,
        /// Program CLI arguments forwarded to `main(m: MainArgs)` (`m.args[1..]`) after `--`.
        #[arg(last = true)]
        args: Vec<String>,
    },
    /// Compile a Zed file or multi-unit package into a standalone native ELF executable via LLD.
    Build {
        /// Path to the `.zed` entry source file.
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
        /// Explicit target selection (`cpu`, `wasm`, `gpu`, `cluster`, `hdl`, `c-library`, `mcu`).
        #[arg(long)]
        target: Option<String>,
        /// Explicit backend selection (`cranelift`, `pure-zed`, `mlir-llvm`, `wami`).
        #[arg(long)]
        backend: Option<String>,
        /// Emit structured JSON when reporting a `TargetBlocker` refusal.
        #[arg(long)]
        json: bool,
        /// Require every reachable import and lockfile entry to carry a valid BLAKE3 pin.
        #[arg(long)]
        verify_pins: bool,
        /// Opt-in optimization remarks (`none`, `all`, `opt`, `reuse`, `tailcall`).
        #[arg(long)]
        remarks: Option<String>,
        /// Treat `Severity::Warning` diagnostics as fatal errors (never triggered by `Severity::Remark`).
        #[arg(long)]
        deny_warnings: bool,
        /// Optional comma-separated CPU tiers (`baseline,v3`, `baseline,v3,v4`, `multi`).
        #[arg(long)]
        cpu_tiers: Option<String>,
        /// Parse using default-local / dot-exposed assignment syntax (`SyntaxMode::DotAssign`).
        #[arg(long)]
        dot_assign: bool,
    },
    /// Run multi-unit loading, grant/pin verification, and interleaved checking.
    Check {
        /// Path to the `.zed` entry source file.
        file: PathBuf,
        /// Diagnostic rendering format (`plain`, `ansi`, or `json`).
        #[arg(long, value_enum, default_value_t = CliDiagFormat::Plain)]
        format: CliDiagFormat,
        /// Shorthand for `--format json` (and JSON output for `--fix-plan`).
        #[arg(long)]
        json: bool,
        /// Emit a non-mutating verified repair plan filtered by `--max-safety`.
        #[arg(long)]
        fix_plan: bool,
        /// Maximum `RepairSafety` tier admitted into `--fix-plan`.
        #[arg(long)]
        max_safety: Option<String>,
        /// Require every reachable import and lockfile entry to carry a valid BLAKE3 pin.
        #[arg(long)]
        verify_pins: bool,
        /// Cranelift optimization level used when collecting opt-in `--remarks` (`fast` or `speed`).
        #[arg(long, value_enum, default_value_t = CliOptLevel::Fast)]
        opt: CliOptLevel,
        /// Opt-in optimization remarks (`none`, `all`, `opt`, `reuse`, `tailcall`).
        #[arg(long)]
        remarks: Option<String>,
        /// Treat `Severity::Warning` diagnostics as fatal errors (never triggered by `Severity::Remark`).
        #[arg(long)]
        deny_warnings: bool,
        /// Parse using default-local / dot-exposed assignment syntax (`SyntaxMode::DotAssign`).
        #[arg(long)]
        dot_assign: bool,
    },
    /// Compute, write, or verify framed BLAKE3 `@hash` import pins and `zed.pins`.
    Pin {
        /// Path to a `.zed` entry file or package directory containing `zed.manifest`.
        path: PathBuf,
        /// Verify existing pins without modifying any files on disk.
        #[arg(long)]
        check: bool,
        /// Update stale `@hash` and `zed.pins` entries to match current contents.
        #[arg(long)]
        repin: bool,
    },
    /// Canonically format a Zed source file or directory tree in `O(n)` time.
    Fmt {
        /// Path to a `.zed` source file or directory tree.
        file: PathBuf,
        /// Verify formatting without modifying files on disk.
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
    /// Deterministically replay a Zed file against a recorded `ZEDRLOG2` log (decodes legacy `ZEDRLOG1`).
    Replay {
        /// Path to the `.zed` source file.
        file: PathBuf,
        /// Path to the recorded `.zedrlog` file.
        log: PathBuf,
        /// Maximum recursion call depth during replay.
        #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
        stack_limit: u32,
    },
    /// Serve version-locked, ring-accurate embedded agent documentation.
    Skills(SkillsArgs),
    /// Scoped, token-efficient source inspection with deterministic `#handle` tags.
    View(ViewArgs),
    /// Exact resolved structural queries (`--refs`, `--calls`, `--uses-port`, `--handle`).
    Query(QueryArgs),
    /// Hash-guarded checked atomic semantic edits over canonical `.zed` source.
    Edit(EditArgs),
    /// Stateless single-shot agent check returning diagnostics, outline, symbols, and fingerprints.
    Dev(DevArgs),
    /// Project `zed-zir::ModuleRcPlan` value representations and Perceus RC/reuse counts.
    Mem(MemArgs),
    /// Report per-function / runtime-helper byte sizes and shortest reachability retention chains.
    Size(SizeArgs),
    /// Display the 7-target capability matrix, backend lifecycles, and toolchain readiness.
    Targets(TargetsArgs),
    /// Offline lookup of any permanent diagnostic rule contract and repair safety tier.
    Explain(ExplainArgs),
    /// Inspect per-function lowered Cranelift IR (`clif`) and native target `vcode`.
    Inspect(InspectArgs),
    /// Structural `$A..$Z` AST rewrite-by-example with optional proof-backed `--verify-equiv`.
    Rewrite(RewriteArgs),
    /// Print compiler version metadata.
    Info,
}

pub(crate) fn execute(command: Command) -> Result<String> {
    match command {
        Command::Run { .. } | Command::Check { .. } => execute_pkg_command(command),
        Command::Build {
            file,
            output,
            strip,
            no_dwarf,
            opt,
            stack_limit,
            output_mode,
            target,
            backend,
            json,
            verify_pins,
            remarks,
            deny_warnings,
            cpu_tiers,
            dot_assign,
        } => {
            let args = BuildArgs {
                file: &file,
                output: &output,
                strip,
                emit_dwarf: !no_dwarf,
                opt: opt.into(),
                stack_limit,
                output_mode: output_mode.into(),
                remarks: remarks.as_deref(),
                deny_warnings,
                cpu_tiers: cpu_tiers.as_deref(),
                syntax_mode: syntax_mode_flag(dot_assign),
            };
            cmd_build_pkg(
                &args,
                verify_pins,
                target.as_deref(),
                backend.as_deref(),
                json,
            )
        }
        Command::Pin { path, check, repin } => cmd_pin(&path, check, repin),
        Command::Fmt { file, check } => cmd_fmt(&file, check),
        Command::Test { file, stack_limit } => cmd_test(&file, stack_limit),
        Command::Replay {
            file,
            log,
            stack_limit,
        } => cmd_replay(&file, &log, stack_limit),
        Command::Skills(args) => cmd_skills(args),
        Command::View(args) => cmd_view(args),
        Command::Query(args) => cmd_query(args),
        Command::Edit(args) => cmd_edit(args),
        Command::Dev(args) => cmd_dev(args),
        Command::Mem(args) => cmd_mem(args),
        Command::Size(args) => cmd_size(args),
        Command::Targets(args) => cmd_targets(args),
        Command::Explain(args) => cmd_explain(args),
        Command::Inspect(args) => cmd_inspect(args),
        Command::Rewrite(args) => cmd_rewrite(args),
        Command::Info => Ok(format!("zedc {}", env!("CARGO_PKG_VERSION"))),
    }
}

fn execute_pkg_command(command: Command) -> Result<String> {
    match command {
        Command::Run {
            file,
            stack_limit,
            replay_record,
            opt,
            no_proof_opts,
            verify_pins,
            remarks,
            deny_warnings,
            dot_assign,
            args: cli_args,
        } => {
            let args = RunArgs {
                file: &file,
                stack_limit,
                replay_record: replay_record.as_deref(),
                opt: opt.into(),
                enable_proof_opts: !no_proof_opts,
                remarks: remarks.as_deref(),
                deny_warnings,
                syntax_mode: syntax_mode_flag(dot_assign),
                cli_args: &cli_args,
            };
            cmd_run_pkg(&args, verify_pins)
        }
        Command::Check {
            file,
            format,
            json,
            fix_plan,
            max_safety,
            verify_pins,
            opt,
            remarks,
            deny_warnings,
            dot_assign,
        } => cmd_check_pkg(&CheckOpts {
            file: &file,
            format: format.into(),
            verify_pins,
            fix_plan,
            max_safety: max_safety.as_deref(),
            json,
            opt: opt.into(),
            remarks: remarks.as_deref(),
            deny_warnings,
            syntax_mode: syntax_mode_flag(dot_assign),
        }),
        _ => Ok(String::new()),
    }
}

pub(crate) fn command_wants_json(command: &Command) -> bool {
    match command {
        Command::Build { json, .. } => *json,
        Command::Check { format, json, .. } => *json || *format == CliDiagFormat::Json,
        Command::Skills(a) => a.json,
        Command::View(a) => a.json,
        Command::Query(a) => a.json,
        Command::Edit(a) => a.json,
        Command::Dev(a) => a.json,
        Command::Mem(a) => a.json,
        Command::Size(a) => a.json,
        Command::Targets(a) => a.json,
        Command::Explain(a) => a.json,
        Command::Inspect(a) => a.json,
        Command::Rewrite(a) => a.json,
        Command::Run { .. }
        | Command::Pin { .. }
        | Command::Fmt { .. }
        | Command::Test { .. }
        | Command::Replay { .. }
        | Command::Info => false,
    }
}

const fn syntax_mode_flag(dot_assign: bool) -> SyntaxMode {
    if dot_assign {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse_from(normalize_top_level_format_args(std::env::args_os()));
    let wants_json = command_wants_json(&cli.command);
    match execute(cli.command) {
        Ok(out) => {
            if !out.is_empty() {
                println!("{out}");
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            if let Some(code) = err.downcast_ref::<CliExitCode>() {
                return ExitCode::from(code.0);
            }
            let msg = format!("{err:#}");
            if wants_json {
                eprintln!("{}", format_json_error_payload(&msg));
            } else {
                eprintln!("Error: {msg}");
            }
            ExitCode::FAILURE
        }
    }
}
