//! Markdown documentation hygiene scanner for `xtask check-dag` (`RUST_STANDARDS.md`).
//!
//! Scans tracked Markdown documentation under `docs/` and `design/` for AI vendor/model names
//! (including numbered worker labels) while leaving technical prose intact.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

const BANNED_MODEL_NAMES: &str =
    "carbon fable astra claude codex gemini opus sonnet anthropic openai";

/// Returns `true` when lowercase `word` is a banned AI vendor/model name or numbered variant.
pub(crate) fn is_banned_model_token(word: &str) -> bool {
    BANNED_MODEL_NAMES.split(' ').any(|m| {
        word == m
            || word
                .strip_prefix(m)
                .is_some_and(|r| !r.is_empty() && r.bytes().all(|b| b.is_ascii_digit()))
    })
}

/// Scans Markdown files under `docs/` and `design/` for AI vendor/model names.
pub(crate) fn check_docs_model_names(root: &Path) -> Result<()> {
    for sub in ["docs", "design"] {
        let base = root.join(sub);
        if !base.is_dir() {
            continue;
        }
        for path in collect_md_files(&base)? {
            let text = std::fs::read_to_string(&path)
                .with_context(|| format!("failed to read {}", path.display()))?;
            if let Some((line, tok)) = find_banned_model_in_markdown(&text) {
                bail!(
                    "banned AI vendor/model name `{tok}` in {}:{line}",
                    path.display(),
                );
            }
        }
    }
    Ok(())
}

fn collect_md_files(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&cur) else {
            bail!("failed to read directory {}", cur.display());
        };
        let mut entries = Vec::new();
        for entry in rd {
            let entry = entry.context("failed to read directory entry")?;
            let ft = entry
                .file_type()
                .context("failed to stat directory entry")?;
            entries.push((entry.path(), ft.is_dir()));
        }
        entries.sort();
        for (path, is_dir) in entries {
            if is_dir {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("md") {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Scans plain Markdown text and returns `Some((1_based_line, token))` on the first AI model token.
pub(crate) fn find_banned_model_in_markdown(src: &str) -> Option<(usize, String)> {
    for (idx, line) in src.lines().enumerate() {
        let mut cur = String::new();
        for ch in line.chars() {
            if ch.is_ascii_alphanumeric() {
                cur.push(ch.to_ascii_lowercase());
            } else if !cur.is_empty() {
                if is_banned_model_token(&cur) {
                    return Some((idx + 1, cur));
                }
                cur.clear();
            }
        }
        if !cur.is_empty() && is_banned_model_token(&cur) {
            return Some((idx + 1, cur));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn docs_model_scanner_catches_exact_and_numbered_variants() {
        assert!(is_banned_model_token("gemini"));
        assert!(is_banned_model_token("gemini1"));
        assert!(!is_banned_model_token("carbonated"));
        assert_eq!(find_banned_model_in_markdown("ok line\nclean"), None);
        assert_eq!(
            find_banned_model_in_markdown("clean\nagent gemini2 ran"),
            Some((2, "gemini2".to_owned()))
        );
        assert_eq!(
            find_banned_model_in_markdown("tail claude"),
            Some((1, "claude".to_owned()))
        );
        let tmp = std::env::temp_dir().join(format!("xtask_docs_hyg_{}", std::process::id()));
        let sub = tmp.join("docs/sub");
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::write(sub.join("ok.md"), "clean doc\n").unwrap();
        std::fs::write(sub.join("skip.txt"), "gemini1\n").unwrap();
        assert!(check_docs_model_names(&tmp).is_ok());
        std::fs::write(sub.join("bad.md"), "via opus\n").unwrap();
        assert!(check_docs_model_names(&tmp).is_err());
        let _ = std::fs::remove_file(sub.join("bad.md"));
        assert!(collect_md_files(&tmp.join("does_not_exist")).is_err());
        #[cfg(unix)]
        {
            let _ = std::os::unix::fs::symlink(sub.join("missing_target"), sub.join("broken.md"));
            assert!(check_docs_model_names(&tmp).is_err());
        }
        let _ = std::fs::remove_dir_all(&tmp);
    }
}
