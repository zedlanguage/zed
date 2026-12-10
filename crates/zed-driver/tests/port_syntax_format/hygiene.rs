//! Hygiene, style, size-cap, and stripped standalone AOT ELF audit helpers for
//! `r8_selfhost_port_syntax_format`.

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, inspect_elf64};

use super::TestRes;

const BANNED_SUBSTRINGS: &str = concat!(
    "gol",
    "den|se",
    "am|lev",
    "erag|guard",
    "rail|single source of tr",
    "uth|rus",
    "sian doll|to",
    "do|fix",
    "me|unimple",
    "mented|/ho",
    "me/|cla",
    "ude|anthro",
    "pic|open",
    "ai|gem",
    "ini|cod",
    "ex"
);

const BANNED_WORDS: &str = concat!(
    "ga",
    "te ga",
    "tes ga",
    "ted st",
    "ub st",
    "ubs place",
    "holder pos",
    "itional g",
    "pt x",
    "xx"
);

pub(super) fn is_fn_start(line: &str) -> bool {
    let body = line.strip_prefix("local ").unwrap_or(line);
    let ident_len = body
        .bytes()
        .take_while(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'_')
        .count();
    ident_len > 0 && body.as_bytes()[0].is_ascii_lowercase() && body[ident_len..].starts_with('(')
}

fn is_type_start(line: &str) -> bool {
    let body = line.strip_prefix("local ").unwrap_or(line);
    body.starts_with("struct ") || body.starts_with("type ")
}

fn check_line(at: &str, line: &str) {
    let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let low = line.to_ascii_lowercase();
    assert!(line.chars().count() <= 110, "[{at}] > 110 columns");
    let words: Vec<&str> = low.split(|c| !ident(c)).collect();
    let bad = BANNED_SUBSTRINGS.split('|').find(|b| low.contains(b));
    let bad = bad.or_else(|| BANNED_WORDS.split(' ').find(|b| words.contains(b)));
    assert!(bad.is_none(), "[{at}] contains banned {bad:?}");
    let sq = line.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(!sq.contains("else _ ->"), "[{at}] `else _ ->`");
    assert!(
        !sq.starts_with("local ") || !line.starts_with(' '),
        "[{at}] `local` in a block"
    );
}

pub(super) fn check_file_rules(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "[{rel}] {} LOC > 500", lines.len());
    assert!(src.starts_with("//!"), "[{rel}] missing //! module doc");
    let header: Vec<&str> = lines
        .iter()
        .take_while(|l| l.starts_with("//!"))
        .copied()
        .collect();
    assert!(
        header
            .iter()
            .any(|l| l.contains("Mirrors: crates/zed-syntax/src/")),
        "[{rel}] module doc has no `Mirrors: crates/zed-syntax/src/` line"
    );
    for (i, line) in lines.iter().enumerate() {
        check_line(&format!("{rel}:{}", i + 1), line);
    }
    let starts: Vec<usize> = (0..lines.len())
        .filter(|&i| is_fn_start(lines[i]) || is_type_start(lines[i]))
        .collect();
    for (k, &s_idx) in starts.iter().enumerate() {
        assert!(
            s_idx > 0 && lines[s_idx - 1].starts_with("///"),
            "[{rel}:{}] decl without ///",
            s_idx + 1
        );
        if !is_fn_start(lines[s_idx]) {
            continue;
        }
        let mut end = starts.get(k + 1).copied().unwrap_or(lines.len()) - 1;
        while end > s_idx && (lines[end].trim().is_empty() || lines[end].starts_with("//")) {
            end -= 1;
        }
        assert!(
            end - s_idx < 80,
            "[{rel}:{}] function spans {} lines >= 80",
            s_idx + 1,
            end - s_idx + 1
        );
    }
}

pub(super) fn audit_stripped_elf(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF {} B >= 1 MB",
        audit.total_bytes
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] non-zero debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected RPATHs"
    );
    let info = inspect_elf64(elf_bytes)?;
    let names = info.defined.iter().map(|s| s.name.as_str());
    for sym in names.chain(info.undefined.iter().map(String::as_str)) {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(&bad.to_ascii_lowercase()),
                "[{tag}] symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}
