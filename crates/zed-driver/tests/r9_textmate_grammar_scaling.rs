#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmarks for the Zed TextMate grammar
//! (`editors/textmate/zed.tmLanguage.json`):
//! 1. Linear `O(N)` structural TextMate tokenization over `N = 64 -> 512` rich
//!    post-`R9-04` functions (`WorkExpectation::Linear`, `BytesExpectation::MustAllocate`).
//! 2. Constant-time `O(1)` zero-allocation scope lookup over `N = 64 -> 512`
//!    grammar repository tables (`WorkExpectation::Sublinear { max_ratio: 1.5 }`,
//!    `BytesExpectation::ExpectZero`).
//! 3. Negative controls proving quadratic rule rescan fails `WorkLimitExceeded`
//!    and heap allocation inside `ExpectZero` fails `UnexpectedAllocation`.

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_hash::FxHashMap;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum ScopeKind {
    DocComment = 1,
    LineComment = 2,
    BlockComment = 3,
    StringLit = 4,
    NumberLit = 5,
    Atom = 6,
    Annotation = 7,
    Infix = 8,
    MetaRead = 9,
    DotExposed = 10,
    Keyword = 11,
    PosKeyword = 12,
    Operator = 13,
    TypeName = 14,
    PrimedVar = 15,
    Ident = 16,
}

#[derive(Clone, Copy, Debug)]
struct SpanToken {
    start: u32,
    end: u32,
    scope: ScopeKind,
}

struct CompiledTables {
    keywords: FxHashMap<String, ScopeKind>,
    types: FxHashMap<String, ScopeKind>,
    repo_scopes: FxHashMap<String, u16>,
}

const RESERVED_KWS: &str = "as asc break desc div else emit false for grammar if import in initial interface into is law local loop match matching mod not proof return struct test this true type unordered until while with without";

const BUILTIN_TYPES: &str = "int rat bool char32 f16 bf16 f32 f64 i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 Never Utf8String Bytes Set Seq Stream Fixed Quant Ptr Proof MainArgs";

fn load_grammar_tables() -> Result<CompiledTables, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("failed to locate repo root")?;
    let raw = fs::read_to_string(root.join("editors/textmate/zed.tmLanguage.json"))?;
    let mut keywords = FxHashMap::default();
    for kw in RESERVED_KWS.split_ascii_whitespace() {
        assert!(raw.contains(kw), "grammar missing reserved keyword `{kw}`");
        keywords.insert(kw.to_string(), ScopeKind::Keyword);
    }
    let mut types = FxHashMap::default();
    for ty in BUILTIN_TYPES.split_ascii_whitespace() {
        let covered = raw.contains(ty)
            || ((ty.starts_with('i') || ty.starts_with('u'))
                && ty[1..].parse::<u16>().is_ok_and(|w| (1..=128).contains(&w))
                && raw.contains("[iu](?:12[0-8]|1[01][0-9]|[1-9][0-9]?)"));
        assert!(covered, "grammar missing builtin type `{ty}`");
        types.insert(ty.to_string(), ScopeKind::TypeName);
    }
    let mut repo_scopes = FxHashMap::default();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if let Some(scope) = trimmed
            .strip_prefix("\"name\": \"")
            .and_then(|rest| rest.strip_suffix("\","))
        {
            repo_scopes.insert(scope.to_string(), u16::try_from(idx).unwrap_or(u16::MAX));
        }
    }
    Ok(CompiledTables {
        keywords,
        types,
        repo_scopes,
    })
}

fn build_synthetic_zed(fn_count: usize) -> String {
    let mut out = String::with_capacity(fn_count * 384);
    for i in 0..fn_count {
        out.push_str("/// Doc comment for fn_");
        out.push_str(&i.to_string());
        out.push('\n');
        out.push_str("/* outer /* nested */ comment */\n");
        out.push_str("@checked fn_");
        out.push_str(&i.to_string());
        out.push_str("(xs: Seq(f64), flag: bool) -> int {\n");
        out.push_str("  v = if flag then 0.1r else 1.0f64;\n");
        out.push_str("  r = outer.then(xs::len) + (a ~plus~ b);\n");
        out.push_str("  loop {\n");
        out.push_str("    initial .acc: int = 0xFF_00 with carryForward;\n");
        out.push_str("    acc' = acc + 1;\n");
        out.push_str("    .out = \"val=${acc}\\n\\u{202E}\" ++ #ok;\n");
        out.push_str("  }\n");
        out.push_str("  s = xs >< (+) tree;\n");
        out.push_str("  p <- r + s;\n}\n");
    }
    out
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn scan_block_comment(bytes: &[u8], start: usize) -> usize {
    let (mut i, mut depth) = (start + 2, 1usize);
    while i + 1 < bytes.len() && depth > 0 {
        if bytes[i] == b'/' && bytes[i + 1] == b'*' {
            depth += 1;
            i += 2;
        } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}

fn scan_string_lit(bytes: &[u8], start: usize) -> usize {
    let triple = bytes[start..].starts_with(b"\"\"\"");
    let mut i = start + if triple { 3 } else { 1 };
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i = (i + 2).min(bytes.len());
        } else if triple && bytes[i..].starts_with(b"\"\"\"") {
            return i + 3;
        } else if !triple && (bytes[i] == b'"' || bytes[i] == b'\n') {
            return if bytes[i] == b'"' { i + 1 } else { i };
        } else {
            i += 1;
        }
    }
    i
}

fn scan_word_or_number(
    bytes: &[u8],
    start: usize,
    tables: &CompiledTables,
    prev_dot: bool,
) -> (usize, ScopeKind) {
    let b = bytes[start];
    if b.is_ascii_digit() {
        let mut i = start + 1;
        while i < bytes.len()
            && (is_ident_cont(bytes[i])
                || (bytes[i] == b'.' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)))
        {
            i += 1;
        }
        return (i, ScopeKind::NumberLit);
    }
    let mut i = start + 1;
    while i < bytes.len() && is_ident_cont(bytes[i]) {
        i += 1;
    }
    if bytes.get(i) == Some(&b'\'') {
        return (i + 1, ScopeKind::PrimedVar);
    }
    let word = std::str::from_utf8(&bytes[start..i]).unwrap_or("");
    let scope = if let Some(&k) = tables.keywords.get(word) {
        k
    } else if !prev_dot
        && matches!(
            word,
            "then" | "where" | "carryForward" | "tree" | "compensated"
        )
    {
        ScopeKind::PosKeyword
    } else if let Some(&t) = tables.types.get(word) {
        t
    } else if b.is_ascii_uppercase() {
        ScopeKind::TypeName
    } else {
        ScopeKind::Ident
    };
    (i, scope)
}

fn operator_len(rest: &[u8]) -> usize {
    if rest.starts_with(b"->?")
        || rest.starts_with(b"&&&")
        || rest.starts_with(b"|||")
        || rest.starts_with(b"..<")
        || rest.starts_with(b"..=")
        || rest.starts_with(b"...")
    {
        3
    } else if rest.starts_with(b"<-")
        || rest.starts_with(b"><")
        || rest.starts_with(b"->")
        || rest.starts_with(b"*.")
        || rest.starts_with(b"?.")
        || rest.starts_with(b"++")
        || rest.starts_with(b"==")
        || rest.starts_with(b"!=")
        || rest.starts_with(b"<=")
        || rest.starts_with(b">=")
        || rest.starts_with(b"..")
    {
        2
    } else {
        1
    }
}

fn scan_symbol_or_punct(bytes: &[u8], i: usize, prev_non_ws: u8) -> Option<(usize, ScopeKind)> {
    let b = bytes[i];
    if matches!(b, b'#' | b'@') {
        let mut j = i + 1;
        while j < bytes.len() && is_ident_cont(bytes[j]) {
            j += 1;
        }
        return Some((
            j,
            if b == b'#' {
                ScopeKind::Atom
            } else {
                ScopeKind::Annotation
            },
        ));
    }
    if b == b'~' {
        let mut j = i + 1;
        while j < bytes.len() && bytes[j] != b'~' && bytes[j] != b'\n' {
            j += 1;
        }
        return Some((
            j + usize::from(bytes.get(j) == Some(&b'~')),
            ScopeKind::Infix,
        ));
    }
    if b == b':' && bytes.get(i + 1) == Some(&b':') {
        let mut j = i + 2;
        while j < bytes.len() && is_ident_cont(bytes[j]) {
            j += 1;
        }
        return Some((j, ScopeKind::MetaRead));
    }
    if b == b'.'
        && !is_ident_cont(prev_non_ws)
        && !matches!(prev_non_ws, b')' | b']' | b'}' | b'\'' | b'"' | b'.')
        && bytes.get(i + 1).is_some_and(u8::is_ascii_alphabetic)
    {
        let mut j = i + 1;
        while j < bytes.len() && is_ident_cont(bytes[j]) {
            j += 1;
        }
        return Some((j, ScopeKind::DotExposed));
    }
    None
}

fn tokenize_zed_textmate(src: &str, tables: &CompiledTables) -> Vec<SpanToken> {
    let bytes = src.as_bytes();
    let mut toks = Vec::with_capacity(bytes.len() / 5 + 16);
    let (mut i, mut prev_non_ws) = (0usize, b'\n');
    while i < bytes.len() {
        let b = bytes[i];
        if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            i += 1;
            continue;
        }
        let start = i;
        let (end, scope) = if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            let is_doc = bytes.get(i + 2) == Some(&b'/') && bytes.get(i + 3) != Some(&b'/');
            let mut j = i + 2;
            while j < bytes.len() && bytes[j] != b'\n' {
                j += 1;
            }
            (
                j,
                if is_doc {
                    ScopeKind::DocComment
                } else {
                    ScopeKind::LineComment
                },
            )
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            (scan_block_comment(bytes, i), ScopeKind::BlockComment)
        } else if b == b'"' {
            (scan_string_lit(bytes, i), ScopeKind::StringLit)
        } else if let Some(hit) = scan_symbol_or_punct(bytes, i, prev_non_ws) {
            hit
        } else if b.is_ascii_alphanumeric() || b == b'_' {
            scan_word_or_number(bytes, i, tables, prev_non_ws == b'.')
        } else {
            (i + operator_len(&bytes[i..]), ScopeKind::Operator)
        };
        toks.push(SpanToken {
            start: u32::try_from(start).unwrap_or(u32::MAX),
            end: u32::try_from(end).unwrap_or(u32::MAX),
            scope,
        });
        prev_non_ws = bytes[end.saturating_sub(1)];
        i = end;
    }
    toks
}

fn build_scope_map(tables: &CompiledTables, size: usize) -> (FxHashMap<String, u16>, Vec<String>) {
    let mut map = tables.repo_scopes.clone();
    for idx in 0..size {
        map.insert(
            format!("scope.synthetic.rule_{idx}.zed"),
            u16::try_from(idx).unwrap_or(u16::MAX),
        );
    }
    let probes: Vec<String> = (0..256)
        .map(|k| format!("scope.synthetic.rule_{}.zed", k % 64))
        .collect();
    (map, probes)
}

fn log_report(r: &ScalingReport) {
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={} ({} -> {} B)",
        r.name,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.metric,
        r.bytes_ratio
            .map_or_else(|| "0->0".to_string(), |br| format!("{br:.2}x")),
        r.bytes_small,
        r.bytes_large,
    );
}

#[test]
fn textmate_grammar_linear_tokenization_and_o1_lookup() -> BenchRes {
    let tables = load_grammar_tables()?;

    let lin = check_scaling(
        "textmate_tokenize_linear",
        64,
        5,
        build_synthetic_zed,
        |src| {
            let toks = tokenize_zed_textmate(src, &tables);
            let first = toks.first().map_or(0, |t| (t.start ^ t.end) as usize);
            let last = toks.last().map_or(0, |t| t.scope as usize);
            black_box(toks.len() ^ first ^ last);
        },
    )?;
    log_report(&lin);
    lin.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    lin.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        lin.work_ratio <= PREFERRED_RATIO,
        "linear tokenization work ratio {:.2}x exceeded ceiling",
        lin.work_ratio
    );
    if let Some(br) = lin.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "byte ratio {br:.2}x > {PREFERRED_RATIO}x"
        );
    }

    let o1 = check_scaling(
        "textmate_scope_lookup_o1_zero_alloc",
        64,
        5,
        |n| build_scope_map(&tables, n),
        |(map, probes)| {
            let mut acc = 0usize;
            for key in probes {
                if let Some(&id) = map.get(key.as_str()) {
                    acc = acc.wrapping_add(usize::from(id));
                }
            }
            black_box(acc);
        },
    )?;
    log_report(&o1);
    o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn textmate_grammar_scaling_negative_controls() -> BenchRes {
    // Negative control A: deliberate O(N^2) rule rescan must fail WorkLimitExceeded.
    let quad = check_scaling(
        "neg_ctrl_quadratic_rescan",
        64,
        5,
        build_synthetic_zed,
        |src| {
            let bytes = src.as_bytes();
            let mut acc = 0u64;
            let mut i = 0usize;
            while i < bytes.len() {
                for &b in &bytes[i..] {
                    acc = acc.wrapping_add(u64::from(b));
                }
                i += 128;
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail WorkLimitExceeded, got: {quad:?}"
    );

    // Negative control B: deliberate allocation must fail ExpectZero.
    let alloc_rep = check_scaling(
        "neg_ctrl_expect_zero_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected ExpectZero negative control to fail UnexpectedAllocation"
    );
    Ok(())
}
