//! Library core for the `zedc` compiler CLI (`R1-09`, `R2-03`, `R3-02h`, `R9-04c`).
#![forbid(unsafe_code)]

#[cfg(test)]
mod a9_commands_tests;
#[cfg(test)]
mod a9_edge_tests;
mod abi_and_proof;
mod agent_commands;
#[cfg(test)]
mod agent_commands_tests;
mod agent_review_cmd;
mod agent_review_extract;
mod agent_review_pack;
mod bench_cmd;
mod bench_eval;
mod commands;
#[cfg(test)]
mod commands_tests;
mod cover_and_ports;
mod diff_commands;
mod doc_commands;
mod gpu_commands;
mod incremental_cmd;
mod info_and_test;
mod inspect_commands;
mod live_debug_commands;
mod lsp_commands;
mod lsp_json;
mod lsp_session_rpc;
pub mod mcp_patch_rpc;
mod merge_driver;
mod pkg_commands;
mod port_cli;
mod protocol_commands;
mod pure_zed_cmd;
mod repl;
pub mod repl_cmd;
mod repl_multiline;
mod rewrite_commands;
#[cfg(test)]
mod rewrite_commands_tests;
#[cfg(test)]
mod wave1b_cov_tests;
use anyhow::Result;
use clap::{Args, Parser, Subcommand};
use std::path::PathBuf;
use std::process::ExitCode;
use zed_driver::{DEFAULT_STACK_LIMIT, MiddleEndLevel, SyntaxMode};

use crate::abi_and_proof::{AbiArgs, ProofArgs, cmd_abi, cmd_proof};
use crate::agent_commands::{
    DevArgs, EditArgs, QueryArgs, SkillsArgs, ViewArgs, cmd_dev, cmd_edit, cmd_query, cmd_skills,
    cmd_view,
};
use crate::agent_review_cmd::{
    CheckExeArgs, ContextArgs, SkillArgs, SpecArgs, cmd_check_exe, cmd_context, cmd_skill, cmd_spec,
};
use crate::commands::{BuildArgs, CliExitCode, RunArgs, cmd_fmt, cmd_replay};
pub(crate) use crate::commands::{
    CliDiagFormat, CliOptLevel, CliOutputMode, command_wants_json, format_json_error_payload,
    normalize_top_level_format_args,
};
use crate::cover_and_ports::{CoverArgs, PortsArgs, cmd_cover, cmd_ports};
use crate::diff_commands::{DiffArgs, cmd_diff};
use crate::doc_commands::{DocArgs, cmd_doc};
use crate::info_and_test::{InfoArgs, TestArgs, cmd_info, cmd_test_ext};
use crate::inspect_commands::{
    ExplainArgs, InspectArgs, MemArgs, SizeArgs, TargetsArgs, cmd_explain, cmd_inspect, cmd_mem,
    cmd_size, cmd_targets,
};
use crate::live_debug_commands::{LiveDebugArgs, cmd_live_debug};
use crate::lsp_commands::{LspArgs, cmd_lsp};
use crate::merge_driver::{MergeDriverArgs, cmd_merge_driver};
use crate::pkg_commands::{CheckOpts, cmd_build_pkg, cmd_check_pkg, cmd_pin, cmd_run_pkg};
use crate::port_cli::RunPortArgs;
use crate::protocol_commands::{KernelArgs, McpArgs, cmd_kernel, cmd_mcp};
use crate::rewrite_commands::{RewriteArgs, cmd_rewrite};

#[derive(Debug, Parser)]
#[command(
    name = "zedc",
    version,
    about = "The Zed programming language compiler",
    after_help = "Shorthand: `zedc --format [--check] <PATH>` is equivalent to `zedc fmt [--check] <PATH>`."
)]
struct Cli {
    /// Select the compilation target for build or run.
    #[arg(id = "compilation_target", long = "target", global = true)]
    target: Option<String>,
    #[command(flatten)]
    device: gpu_commands::DeviceArgs,
    /// Build a WASI Preview 1 command (default for --target wasm).
    #[arg(long, global = true, conflicts_with = "standalone")]
    wasi: bool,
    /// Build a core Wasm module for a browser or other embedding host.
    #[arg(long, global = true)]
    standalone: bool,
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
pub(crate) enum Command {
    /// Compile and run a Zed file or multi-unit package natively via Cranelift JIT.
    Run {
        file: PathBuf,
        #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
        stack_limit: u32,
        #[arg(long, alias = "record-log")]
        replay_record: Option<PathBuf>,
        #[command(flatten)]
        port: RunPortArgs,
        #[arg(long, value_enum, default_value_t = CliOptLevel::Release)]
        opt: CliOptLevel,
        #[arg(long)]
        no_proof_opts: bool,
        #[arg(long)]
        verify_pins: bool,
        #[arg(long)]
        remarks: Option<String>,
        #[arg(long)]
        deny_warnings: bool,
        #[arg(long)]
        dot_assign: bool,
        #[arg(long)]
        interp: bool,
        #[arg(long)]
        diff_interp: bool,
        #[arg(from_global)]
        debug_nan_origin: bool,
        #[arg(last = true)]
        args: Vec<String>,
    },
    /// Compile a Zed file or multi-unit package into a standalone native ELF executable via LLD.
    Build(BuildCliArgs),
    /// Run multi-unit loading, grant/pin verification, and interleaved checking.
    Check {
        file: PathBuf,
        #[arg(long, value_enum, default_value_t = CliDiagFormat::Plain)]
        format: CliDiagFormat,
        #[arg(long)]
        json: bool,
        #[arg(long)]
        fix_plan: bool,
        #[arg(long)]
        max_safety: Option<String>,
        #[arg(long)]
        verify_pins: bool,
        #[arg(long, value_enum, default_value_t = CliOptLevel::Fast)]
        opt: CliOptLevel,
        #[arg(long)]
        remarks: Option<String>,
        #[arg(long)]
        deny_warnings: bool,
        #[arg(long)]
        dot_assign: bool,
        /// Verify workspace units through the `DirtyConeEngine` incremental session.
        #[arg(long)]
        incremental: bool,
    },
    /// Compute, write, or verify framed BLAKE3 `@hash` import pins and `zed.pins`.
    Pin {
        path: PathBuf,
        #[arg(long)]
        check: bool,
        #[arg(long)]
        repin: bool,
    },
    /// Canonically format a Zed source file or directory tree in `O(n)` time.
    Fmt {
        file: PathBuf,
        #[arg(long)]
        check: bool,
    },
    /// Execute inline `test { ... }` tables (`--only`, `--skip`, `--replay-only`, `--mutate`).
    Test(TestArgs),
    /// Deterministically replay a Zed file against a recorded `ZEDRLOG3`/`ZEDRLOG2` log.
    Replay {
        file: PathBuf,
        log: PathBuf,
        #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
        stack_limit: u32,
        #[arg(long)]
        dot_assign: bool,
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
    /// Extended analysis, docs, diff, ABI, proof, merge, protocol, and info commands.
    #[command(flatten)]
    Tooling(ToolingCommand),
}

#[derive(Debug, Args)]
pub(crate) struct BuildCliArgs {
    pub(crate) file: PathBuf,
    #[arg(short = 'o', long = "output", default_value = "", value_parser = pure_zed_cmd::parse_opt_output)]
    pub(crate) output: PathBuf,
    #[arg(long)]
    pub(crate) strip: bool,
    #[arg(long)]
    pub(crate) no_dwarf: bool,
    #[arg(long, value_enum, default_value_t = CliOptLevel::Release)]
    pub(crate) opt: CliOptLevel,
    #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
    pub(crate) stack_limit: u32,
    #[arg(long, value_enum, default_value_t = CliOutputMode::Print)]
    pub(crate) output_mode: CliOutputMode,
    #[arg(id = "compilation_target", from_global)]
    pub(crate) target: Option<String>,
    #[arg(from_global)]
    pub(crate) backend: Option<String>,
    #[arg(long)]
    pub(crate) json: bool,
    #[arg(long)]
    pub(crate) verify_pins: bool,
    #[arg(long)]
    pub(crate) remarks: Option<String>,
    #[arg(long)]
    pub(crate) deny_warnings: bool,
    #[arg(long)]
    pub(crate) cpu_tiers: Option<String>,
    #[arg(long)]
    pub(crate) dot_assign: bool,
    #[arg(long)]
    pub(crate) c_library: bool,
    #[arg(long)]
    pub(crate) debug: bool,
    #[arg(long)]
    pub(crate) debug_info: bool,
    #[arg(long)]
    pub(crate) strict: bool,
}

#[derive(Debug, Subcommand)]
pub(crate) enum ToolingCommand {
    /// Generate API documentation (honoring `@docHidden`) and test executable doc fences.
    Doc(DocArgs),
    /// Alpha-invariant semantic diff comparing declarations, types, and breaking impact.
    Diff(DiffArgs),
    /// Thin stdio Model Context Protocol (MCP) facade over live compiler queries.
    Mcp(McpArgs),
    /// Stdio Language Server Protocol server with live comment auto-wrap/unwrap.
    Lsp(LspArgs),
    /// Canonical declaration-level Git 3-way semantic merge driver.
    #[command(name = "merge-driver")]
    MergeDriver(MergeDriverArgs),
    /// Manage canonical `zed.proof` witness artifacts (`update`, `check`, `inspect`).
    Proof(ProofArgs),
    /// Emit canonical C ABI JSON metadata or C11 headers (`zedc abi dump`).
    Abi(AbiArgs),
    /// Execute branch and function probes and audit failure-atom exit sites.
    Cover(CoverArgs),
    /// Linear `O(|V| + |E|)` call-graph capability and port reachability audit.
    Ports(PortsArgs),
    /// Interactive JSON-framed execution and inspection kernel.
    Kernel(KernelArgs),
    /// Print compiler version, target triple, prelude BLAKE3 digest, and workspace configuration.
    Info(InfoArgs),
    /// Time-travel `Replay`/`Continue` checkpoint resume and `--debug-nan-origin` inspector.
    #[command(name = "live-debug")]
    LiveDebug(LiveDebugArgs),
    /// Print concise summary or full version-pinned `design/ZED_AUTHORING_PROMPT.md`.
    Skill(SkillArgs),
    /// Extract compiler-verified function signatures, effects, capabilities, and contracts.
    Spec(SpecArgs),
    /// Token-budgeted `O(V + E)` BFS dependency-graph digest of signatures, effects, and contracts.
    Context(ContextArgs),
    /// Audit a standalone AOT ELF binary (`< 1 MB`, `0` compiler symbols, `0` RPATHs).
    #[command(name = "check-exe")]
    CheckExe(CheckExeArgs),
}

pub(crate) fn execute(command: Command) -> Result<String> {
    match command {
        Command::Run { .. } | Command::Check { .. } => execute_pkg_command(command, false),
        Command::Build(args) => execute_build_command(args),
        Command::Pin { path, check, repin } => cmd_pin(&path, check, repin),
        Command::Fmt { file, check } => cmd_fmt(&file, check),
        Command::Test(args) => cmd_test_ext(args),
        Command::Replay {
            file,
            log,
            stack_limit,
            dot_assign,
        } => cmd_replay(&file, &log, stack_limit, syntax_mode_flag(dot_assign)),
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
        Command::Tooling(tool) => execute_tooling_command(tool),
    }
}

fn execute_tooling_command(command: ToolingCommand) -> Result<String> {
    match command {
        ToolingCommand::Doc(args) => cmd_doc(args),
        ToolingCommand::Diff(args) => cmd_diff(args),
        ToolingCommand::Mcp(args) => cmd_mcp(args),
        ToolingCommand::Lsp(args) => cmd_lsp(args),
        ToolingCommand::MergeDriver(args) => cmd_merge_driver(args),
        ToolingCommand::Proof(args) => cmd_proof(args),
        ToolingCommand::Abi(args) => cmd_abi(args),
        ToolingCommand::Cover(args) => cmd_cover(args),
        ToolingCommand::Ports(args) => cmd_ports(args),
        ToolingCommand::Kernel(args) => cmd_kernel(args),
        ToolingCommand::Info(args) => cmd_info(args),
        ToolingCommand::LiveDebug(args) => cmd_live_debug(args),
        ToolingCommand::Skill(args) => cmd_skill(args),
        ToolingCommand::Spec(args) => cmd_spec(args),
        ToolingCommand::Context(args) => cmd_context(args),
        ToolingCommand::CheckExe(args) => cmd_check_exe(args),
    }
}

fn execute_pkg_command(command: Command, wasm: bool) -> Result<String> {
    match command {
        Command::Run {
            file,
            stack_limit,
            replay_record,
            port,
            opt,
            no_proof_opts,
            verify_pins,
            remarks,
            deny_warnings,
            dot_assign,
            interp,
            diff_interp,
            debug_nan_origin,
            args: cli_args,
        } => {
            let mut args = RunArgs {
                file: &file,
                stack_limit,
                replay_record: replay_record.as_deref(),
                port,
                opt: opt.into(),
                middle_end: opt.middle_end(),
                enable_proof_opts: !no_proof_opts,
                remarks: remarks.as_deref(),
                deny_warnings,
                syntax_mode: syntax_mode_flag(dot_assign),
                interp,
                diff_interp,
                debug_nan_origin,
                cli_args: &cli_args,
            };
            if wasm {
                commands::run_wasm(&args, verify_pins)
            } else {
                gpu_commands::run_cpu(&mut args, verify_pins)
            }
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
            incremental,
        } => cmd_check_pkg(&CheckOpts {
            file: &file,
            format: format.into(),
            verify_pins,
            fix_plan,
            max_safety: max_safety.as_deref(),
            json,
            opt: opt.into(),
            middle_end: opt.middle_end(),
            remarks: remarks.as_deref(),
            deny_warnings,
            syntax_mode: syntax_mode_flag(dot_assign),
            incremental,
        }),
        _ => Ok(String::new()),
    }
}

fn execute_build_command(b: BuildCliArgs) -> Result<String> {
    let target = gpu_commands::target_id(b.target.as_deref());
    if target == Some("wasm") {
        return commands::build_wasm(&b, false);
    }
    if target == Some("gpu") || gpu_commands::is_mlir(b.backend.as_deref()) {
        return gpu_commands::build(b);
    }
    if pure_zed_cmd::is_pure_zed(b.backend.as_deref()) {
        return pure_zed_cmd::cmd_build_pure_zed(&b, false);
    }
    let middle_end = match b.opt {
        CliOptLevel::Off => MiddleEndLevel::Off,
        _ if b.debug => MiddleEndLevel::Debug,
        opt => opt.middle_end(),
    };
    let args = BuildArgs {
        file: &b.file,
        output: &b.output,
        strip: b.strip,
        emit_dwarf: !b.no_dwarf,
        no_dwarf_explicit: b.no_dwarf,
        opt: b.opt.into(),
        middle_end,
        enable_proof_opts: true,
        stack_limit: b.stack_limit,
        output_mode: b.output_mode.into(),
        remarks: b.remarks.as_deref(),
        deny_warnings: b.deny_warnings,
        cpu_tiers: b.cpu_tiers.as_deref(),
        syntax_mode: syntax_mode_flag(b.dot_assign),
        c_library: b.c_library,
        debug: b.debug,
        debug_info: b.debug_info,
        strict: b.strict,
    };
    cmd_build_pkg(
        &args,
        b.verify_pins,
        b.target.as_deref(),
        b.backend.as_deref(),
        b.json,
    )
}

pub(crate) const fn syntax_mode_flag(_dot_assign: bool) -> SyntaxMode {
    SyntaxMode::DotAssign
}

/// Runs the `zedc` CLI entrypoint against `std::env::args_os()`.
pub fn run_cli() -> ExitCode {
    let (result, wants_json) = repl::cli::dispatch();
    match result {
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

#[doc(hidden)]
pub use agent_review_pack::bench_extract_spec_and_context;
#[doc(hidden)]
pub use cover_and_ports::bench_cover_probes;
#[doc(hidden)]
pub use info_and_test::verdict::{bench_verdict_index, bench_verdict_lookup};
pub use lsp_commands::LspServer;
pub use port_cli::{
    bench_a9_audit_zir_ports, bench_a9_build_export_spec, bench_a9_collect_public_doc_items,
    bench_a9_has_doc_hidden, bench_a9_merge_three_way, bench_lsp_non_comment_reflow_check,
};
#[doc(hidden)]
pub use repl::bench_repl_session;
