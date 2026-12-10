//! Thin binary entrypoint for the `zedc` compiler CLI.

#![forbid(unsafe_code)]

use std::process::ExitCode;

fn main() -> ExitCode {
    if std::env::args_os().nth(1).as_deref()
        == Some(std::ffi::OsStr::new(zed_rt::ZED_ISOLATE_WORKER_ARG))
    {
        return ExitCode::from(zed_rt::run_ffi_isolate_child_worker() as u8);
    }
    zedc::run_cli()
}
