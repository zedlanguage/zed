//! Thin binary entrypoint for the `zedc` compiler CLI.

#![forbid(unsafe_code)]

use std::process::ExitCode;

fn main() -> ExitCode {
    zedc::run_cli()
}
