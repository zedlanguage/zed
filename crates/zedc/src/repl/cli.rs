//! Compose interactive and file-oriented commands with the common target dispatcher.
#![forbid(unsafe_code)]
use crate::bench_cmd::{BenchArgs, TestBenchOptions, cmd_bench};
use crate::diff_commands::{DiffExtraOptions, cmd_diff_with_options};
use crate::info_and_test::{CacheOptions, HardeningOptions, PropertyOptions};
use crate::{Cli, Command, ToolingCommand, command_wants_json, normalize_top_level_format_args};
use anyhow::Result;
use clap::{Args, CommandFactory, FromArgMatches};

pub(crate) fn dispatch() -> (Result<String>, bool) {
    let mut json = false;
    let result = execute(&mut json);
    (result, json)
}

fn execute(json: &mut bool) -> Result<String> {
    let command = Cli::command()
        .subcommand(super::ReplArgs::augment_args(
            clap::Command::new("repl").about("Evaluate an incremental JIT session"),
        ))
        .subcommand(BenchArgs::augment_args(clap::Command::new("bench").about(
            "Run 1x -> 8x hardware-PMU and heap-allocation scaling verdicts",
        )))
        .mut_subcommand("test", |c| {
            HardeningOptions::augment_args(TestBenchOptions::augment_args(
                PropertyOptions::augment_args(CacheOptions::augment_args(c)),
            ))
        })
        .mut_subcommand("diff", DiffExtraOptions::augment_args)
        .mut_subcommand("doc", CacheOptions::augment_args);
    let matches = command.get_matches_from(normalize_top_level_format_args(std::env::args_os()));
    if let Some(args) = matches.subcommand_matches("repl") {
        let opts: super::ReplArgs = parsed(args);
        *json = opts.json;
        return super::run(opts);
    }
    if let Some(args) = matches.subcommand_matches("bench") {
        let opts: BenchArgs = parsed(args);
        *json = opts.json;
        return cmd_bench(opts);
    }
    let cli = parsed::<Cli>(&matches);
    *json = command_wants_json(&cli.command);
    if cli.target.is_none()
        && !cli.wasi
        && !cli.standalone
        && let Some((_, m)) = matches.subcommand()
    {
        match cli.command {
            Command::Test(args) => {
                let cache = parsed::<CacheOptions>(m);
                let props = parsed::<PropertyOptions>(m);
                let bench = parsed::<TestBenchOptions>(m);
                let hardening = parsed::<HardeningOptions>(m);
                return crate::info_and_test::test_with_all_options(
                    args, cache, props, bench, hardening,
                );
            }
            Command::Tooling(ToolingCommand::Diff(args)) => {
                let extra = parsed::<DiffExtraOptions>(m);
                return cmd_diff_with_options(args, extra);
            }
            Command::Tooling(ToolingCommand::Doc(args)) => {
                let cache = parsed::<CacheOptions>(m);
                return crate::doc_commands::doc_with_options(args, cache);
            }
            _ => {}
        }
    }
    crate::commands::execute_target(cli)
}

// Use the same parse-error exit as clap::Parser for the augmented command tree.
fn parsed<T: FromArgMatches>(matches: &clap::ArgMatches) -> T {
    match T::from_arg_matches(matches) {
        Ok(value) => value,
        Err(error) => error.exit(),
    }
}
