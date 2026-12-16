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
pub(crate) struct ReplArgs {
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

impl ReplArgs {
    pub(crate) const fn scripted(dot_assign: bool, json: bool, stack_limit: u32) -> Self {
        Self {
            batch: true,
            json,
            dot_assign,
            stack_limit,
        }
    }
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
    const MAX_REPL_LINE_BYTES: usize = 4 * 1024 * 1024;
    let mut multi = crate::repl_cmd::MultiLineBuffer::new();
    let mut raw_buf = Vec::new();
    loop {
        if prompt {
            write!(err, "{}", if multi.is_pending() { "... " } else { "zed> " })?;
            err.flush()?;
        }
        let next_line =
            crate::lsp_workspace::read_bounded_line(reader, &mut raw_buf, MAX_REPL_LINE_BYTES)?
                .map(|s| s.trim_end_matches(['\r', '\n']).to_owned());
        let next_chunk = match next_line {
            Some(raw) => match multi.push_line(&raw) {
                crate::repl_cmd::MultiLineStatus::Incomplete => continue,
                crate::repl_cmd::MultiLineStatus::Complete(s) => s,
            },
            None => match multi.flush_eof() {
                Some(s) => s,
                None => break,
            },
        };
        let line = next_chunk.trim();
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
