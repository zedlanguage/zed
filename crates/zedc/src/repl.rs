//! Transactional interactive compilation and execution.
#![forbid(unsafe_code)]
pub(crate) mod cli;
pub(crate) mod native;
mod session;

use anyhow::Result;
use clap::Args;
use std::io::{self, BufRead, IsTerminal, Write};
use zed_driver::DEFAULT_STACK_LIMIT;

#[derive(Args)]
pub(super) struct ReplArgs {
    /// Suppress terminal prompts.
    #[arg(long)]
    batch: bool,
    /// Emit one JSON object per response.
    #[arg(long)]
    json: bool,
    /// Parse dot assignment syntax.
    #[arg(long)]
    dot_assign: bool,
    /// Maximum recursion depth.
    #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
    stack_limit: u32,
}

fn run(args: ReplArgs) -> Result<String> {
    let input = io::stdin();
    let prompt = !args.batch && input.is_terminal();
    run_io(
        &args,
        prompt,
        &mut input.lock(),
        &mut io::stdout().lock(),
        &mut io::stderr().lock(),
    )
}

pub(crate) fn run_io(
    args: &ReplArgs,
    prompt: bool,
    reader: &mut dyn BufRead,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Result<String> {
    let mut session =
        session::Session::new(crate::syntax_mode_flag(args.dot_assign), args.stack_limit);
    let mut lines = reader.lines();
    loop {
        if prompt {
            write!(err, "zed> ")?;
            err.flush()?;
        }
        let Some(line) = lines.next().transpose()? else {
            break;
        };
        let line = line.trim();
        if matches!(line, ":q" | ":quit") {
            break;
        }
        if line.is_empty() {
            continue;
        }
        match session.submit(line) {
            Ok(reply) if args.json => writeln!(
                out,
                "{}",
                serde_json::json!({"ok":true,"result":reply.text,"cached":reply.cached})
            ),
            Ok(reply) => writeln!(out, "{}", reply.text),
            Err(e) if args.json => writeln!(
                out,
                "{}",
                serde_json::json!({"ok":false,"error":format!("{e:#}")})
            ),
            Err(e) => writeln!(out, "error: {e:#}"),
        }?;
        out.flush()?;
    }
    Ok(String::new())
}

pub use session::bench_repl_session;

#[cfg(test)]
mod tests;
