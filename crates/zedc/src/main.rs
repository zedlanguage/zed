//! Thin command-line entrypoint for the `zedc` compiler binary.

use std::path::PathBuf;

use anyhow::{Context, Result};
use clap::{Parser, Subcommand};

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
enum Command {
    /// Lex and type-check a Zed source file.
    Check {
        /// Path to the `.zed` source file.
        file: PathBuf,
    },
    /// Print compiler version.
    Info,
}

fn render_summary(
    file: &std::path::Path,
    source: &str,
    summary: &zed_driver::CheckSummary,
) -> String {
    let mut rendered = String::new();
    for diag in &summary.diagnostics {
        rendered.push_str(&zed_diag::render(diag, &file.display().to_string(), source));
    }
    rendered.push_str(&format!(
        "checked {} ({} tokens, {} diagnostics)",
        file.display(),
        summary.token_count,
        summary.diagnostics.len()
    ));
    rendered
}

fn execute(command: Command) -> Result<String> {
    match command {
        Command::Check { file } => {
            let source = std::fs::read_to_string(&file)
                .with_context(|| format!("failed to read `{}`", file.display()))?;
            let summary = zed_driver::check_source(&source)
                .with_context(|| format!("failed to check `{}`", file.display()))?;
            Ok(render_summary(&file, &source, &summary))
        }
        Command::Info => Ok(format!("zedc {}", env!("CARGO_PKG_VERSION"))),
    }
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    let out = execute(cli.command)?;
    println!("{out}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cli_info_and_check_commands_work() {
        let info = execute(Command::Info).unwrap();
        assert!(info.starts_with("zedc "));

        let parsed = Cli::try_parse_from(["zedc", "info"]).unwrap();
        assert!(matches!(parsed.command, Command::Info));

        let tmp = std::env::temp_dir().join("zedc_cli_unit_test.zed");
        std::fs::write(&tmp, "x = 40 + 2;\n").unwrap();
        let out = execute(Command::Check { file: tmp.clone() }).unwrap();
        let _ = std::fs::remove_file(&tmp);
        assert!(out.contains("6 tokens, 0 diagnostics"));

        let missing = execute(Command::Check {
            file: PathBuf::from("/nonexistent/zedc_missing_unit_test.zed"),
        });
        assert!(missing.is_err());

        let bad_tmp = std::env::temp_dir().join("zedc_cli_bad_unit_test.zed");
        std::fs::write(&bad_tmp, "x = @;\n").unwrap();
        let bad = execute(Command::Check {
            file: bad_tmp.clone(),
        });
        let _ = std::fs::remove_file(&bad_tmp);
        assert!(bad.is_err());

        let with_diag = zed_driver::CheckSummary {
            token_count: 1,
            diagnostics: vec![zed_diag::Diagnostic::error(
                "E1",
                zed_span::Span::synthetic(),
                "sample error",
            )],
        };
        let rendered = render_summary(std::path::Path::new("a.zed"), "x\n", &with_diag);
        assert!(rendered.contains("error[E1]: sample error"));
    }
}
