//! Curated differential test inputs for the pure-Zed formatter, comment reflow, and corpus port.

use std::error::Error;
use std::fs;
use std::path::Path;

use super::repo_root;

/// Collects every `.zed` file under `rel_dir` sorted by repo-relative path.
pub(super) fn zed_sources(rel_dir: &str) -> Result<Vec<(String, String)>, Box<dyn Error>> {
    let root = repo_root();
    let mut stack = vec![root.join(rel_dir)];
    let mut files = Vec::new();
    while let Some(dir) = stack.pop() {
        if !dir.exists() {
            continue;
        }
        for item in fs::read_dir(&dir)? {
            let path = item?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "zed") {
                let rel = path
                    .strip_prefix(&root)?
                    .to_string_lossy()
                    .replace('\\', "/");
                let text = fs::read_to_string(&path)?;
                files.push((rel, text));
            }
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(files)
}

/// Bounds total input bytes in debug builds while running the full set in release/bench-test builds.
pub(super) fn budget(
    mut files: Vec<(String, String)>,
    debug_bytes: usize,
) -> Vec<(String, String)> {
    if !cfg!(debug_assertions) {
        return files;
    }
    let mut out = Vec::new();
    let mut total = 0usize;
    for item in files.drain(..) {
        if total + item.1.len() > debug_bytes && !out.is_empty() {
            continue;
        }
        total += item.1.len();
        out.push(item);
    }
    out
}

/// Tricky Legacy-mode modules covering precedence, comments, trivia, types, patterns, specs, and laws.
pub(super) const LEGACY_MODULES: &[&str] = &[
    "//! Module doc\n/// Add two integers.\nadd(x: int, y: int) -> int = x + y;\n",
    "local helper(a: int, b: int = 0) -> int {\n  local t = a * (b + 1);\n  if t > 0 then t else -t\n}\n",
    "struct Pair(A, B) { first: A, second: B, law sym(p: Pair(A, B)) = p.first == p.first }\n",
    "interface Eq(A) { eq: (A, A) -> bool, law refl(x: A) = eq(x, x) }\n",
    "type Opt(A) = A | #none;\ntype Pos = int[1..];\ntype Ranged = 0 .. 10 -> int;\n",
    "f(x: int) -> int {\n  // leading comment\n  y = (if x > 0 { x } else { 0 }) + 1; // trailing comment\n  match y {\n    0 -> 1,\n    // middle comment\n    n where n > 0 -> n * 2,\n    _ -> 0,\n  }\n  // dangling comment\n}\n",
    "g(xs: [int]) -> int {\n  a = 1 + 2 * 3 - 4 / 2;\n  b = (a < 10) == (a <= 20);\n  c = @pure @inline(1) (-a);\n  d = [for x in xs where x > 0 x * 2];\n  e = \"\"\"hello ${a} world\nline2\"\"\";\n  a + d.len\n}\n",
    "h(n: int) -> int {\n  loop i {\n    initial acc = 0;\n    while i < n;\n    acc' = acc + i;\n  }.acc\n}\n",
    "proof p_add(x: int) -> x + 0 == x = by reflexivity;\nlaw l_comm(a: int, b: int) = a + b == b + a;\n",
    "struct Tok grammar { A = 'a'+ 'b' }\ntype StrTok = Utf8String matching grammar Tok;\n",
    "chain(xs: [int]) -> int = xs.map((x: int) -> x + 1).filter((x: int) -> x > 0).len;\n",
    "par(a: bool, b: bool, c: bool) -> bool = (a &&& b) ||| (b &&& c);\n",
    "err_else(x: int | #err) -> int = (if true then x else #err) else #err -> 0;\n",
];

/// Tricky `DotAssign`-mode modules covering dot exposure, destructuring, punning, ack-push, and comments.
pub(super) const DOT_ASSIGN_MODULES: &[&str] = &[
    "//! DotAssign module doc\n/// Sums range.\nsum(n: int) -> int {\n  // loop comment\n  loop i {\n    initial .acc = 0;\n    initial cur = 1;\n    while i < n;\n    acc' = acc + cur;\n    cur' = cur + 1;\n  }.acc\n}\n",
    "f(x: int, y: int) -> { a: int, b: int } {\n  .(a, b) = (x + 1, y + 2);\n  { c, .d, e: .z, f: _ } = { c: a, d: b, e: a + b, f: 0 };\n  t = call(x: x, y: y, other: a);\n  .res = t + d + z;\n  { a:, b: res }\n}\n",
    "g(a: int, b: int) -> int {\n  if a > b {\n    // then branch comment\n    a - b\n  } else {\n    // else branch comment\n    b - a\n  }\n}\n",
    "h(x: int) -> int = if x > 0 then x else if x < 0 then -x else 0;\n",
    "indexed(n: int) -> int {\n  .dp[i in 0..<n] = i * i with dp[0] = 0;\n  dp[0] else #outOfBounds -> 0\n}\n",
    "ack_demo(port: int, msg: int) -> int {\n  .ack = port <- msg;\n  ack\n}\n",
    "rec_upd(r: { x: int, y: int }) -> { x: int, y: int } = r with { x = r.x + 1, y = r.y * 2 };\n",
    "sort_args(xs: [int]) -> [int] = sort(xs, asc x, desc y);\n",
    "erased_fn(@erased proof_tok: int, (a, b): (int, int)) -> int = a + b;\n",
    "wide_call(alpha_long: int, beta_long: int, gamma_long: int, delta_long: int, epsilon_long: int, zeta_long: int) -> int = compute_something_with_long_name(alpha_long:, beta_long:, gamma_long:, delta_long:, epsilon_long:, zeta_long:);\n",
];

/// Expressions exercised by `format_expr`, `format_expr_with_mode`, and `infix_operand_needs_parens`.
pub(super) const EXPRS: &[&str] = &[
    "1 + 2 * 3",
    "(1 + 2) * 3",
    "if x > 0 then x else -x",
    "(if x > 0 { x } else { 0 }) + 1",
    "a < b == c <= d",
    "@pure (-x)",
    "@tag (x + 1)",
    "f(x: x, y: 2)",
    "match x { 0 -> 1, n where n > 0 -> n, _ -> -1 }",
    "a &&& b ||| c",
    "0..<10",
    "x else #none -> 0",
    "r with { a = 1, b = 2 }",
    "\"\"\"hi ${x} bye\"\"\"",
    "{ .a = 1; b = a + 2; b }",
];

/// Types exercised by `format_type`.
pub(super) const TYPES: &[&str] = &[
    "int",
    "int | #none",
    "A & B | C",
    "(int, Utf8String) -> bool",
    "int ->? Utf8String",
    "0 .. 10 -> int",
    "int[0..][< 100]",
    "{ x: int, y: Utf8String }",
    "[int]",
    "A \\ B",
    "~#err",
    "int with eq(1)",
    "(x: int where x > 0)",
];

/// Patterns exercised by `format_pat`.
pub(super) const PATS: &[&str] = &[
    "_",
    "x",
    "42",
    "-7",
    "#ok(x)",
    "#pair(a, b)",
    "(a, _, (c, d))",
    "[a, b, ...rest]",
    "{ x, y: z, ... }",
    "0..=9",
    "a | b | c",
    "x @ #some(y)",
];

/// Block expressions wrapping one statement each for `format_stmt` / `format_stmt_with_mode`.
pub(super) const STMT_BLOCKS: &[&str] = &[
    "{ x = 1 + 2; x }",
    "{ .x = 1 + 2; x }",
    "{ .(a, b) = (1, 2); a }",
    "{ { a, .b, c: .d } = r; b }",
    "{ local y = 3; y }",
    "{ (if true { 1 } else { 2 }); 0 }",
    "{ .ack = p <- 1; ack }",
];

/// Comment reflow block inputs `(prefix, lines, indent, max_width)`.
pub(super) const REFLOW_BLOCK_CASES: &[(&str, &[&str], usize, usize)] = &[
    (
        "///",
        &[
            "This is a long documentation comment paragraph that should wrap cleanly across",
            "multiple lines while collapsing redundant whitespace and preserving inline `code spans`",
            "and [Markdown links](https://example.com/path/to/doc) without splitting them.",
        ],
        0,
        60,
    ),
    (
        "//!",
        &[
            "# Heading Title",
            "",
            "- First bullet item with a long explanation that wraps with hanging indentation under the marker.",
            "  continued here.",
            "- Second item.",
            "",
            "```zed",
            "  verbatim_code(1,   2,   3)   // untouched spacing",
            "```",
        ],
        2,
        55,
    ),
    (
        "//",
        &[
            "> Quoted prose inside a blockquote that should reflow smoothly within the narrowed",
            "> blockquote column budget while keeping leading markers canonical.",
        ],
        4,
        50,
    ),
];

/// Cursor-preserving comment reflow inputs `(source, cursor_line, cursor_col, max_width)`.
pub(super) const REFLOW_CURSOR_CASES: &[(&str, usize, usize, usize)] = &[
    (
        "/// First line of a comment paragraph that exceeds the target width by quite a few characters.\n/// Second line continues here.\nf() -> int = 1;\n",
        0,
        24,
        50,
    ),
    (
        "  /// - Bullet list item with extra prose that wraps cleanly when edited at the cursor position.\n  ///   continuation text.\n",
        0,
        15,
        45,
    ),
    (
        "/// > Blockquote prose line that is intentionally long enough to trigger cursor-preserving reflow.\n/// > More quoted text.\n",
        0,
        18,
        45,
    ),
    ("f(x: int) -> int = x + 1;\n", 0, 5, 80),
    ("/// ```\n/// code_block()\n/// ```\n", 1, 8, 40),
];

/// Snapshots a real on-disk directory tree (such as `zed/corpus`) into parallel string arrays
/// for passing into `probe_corpus_load_and_verify`.
pub(super) struct DiskCorpusSnapshot {
    pub(super) dir_keys: Vec<String>,
    pub(super) dir_vals: Vec<String>,
    pub(super) file_keys: Vec<String>,
    pub(super) file_vals: Vec<String>,
}

pub(super) fn snapshot_disk_corpus(
    disk_root: &Path,
    virtual_root: &str,
) -> Result<DiskCorpusSnapshot, Box<dyn Error>> {
    let mut dir_keys = Vec::new();
    let mut dir_vals = Vec::new();
    let mut file_keys = Vec::new();
    let mut file_vals = Vec::new();
    let mut stack = vec![(disk_root.to_path_buf(), virtual_root.to_owned())];
    while let Some((real_dir, vdir)) = stack.pop() {
        let mut children = Vec::new();
        let mut entries: Vec<std::path::PathBuf> = fs::read_dir(&real_dir)?
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .map(|e| e.path())
            .collect();
        entries.sort();
        for p in entries {
            let Some(name) = p.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if name == "ref" {
                continue;
            }
            let vpath = format!("{vdir}/{name}");
            children.push(vpath.clone());
            if p.is_dir() {
                stack.push((p, vpath));
            } else if p.is_file() {
                let text = fs::read_to_string(&p)?;
                file_keys.push(vpath);
                file_vals.push(text);
            }
        }
        dir_keys.push(vdir);
        dir_vals.push(children.join("\n"));
    }
    Ok(DiskCorpusSnapshot {
        dir_keys,
        dir_vals,
        file_keys,
        file_vals,
    })
}
