//! Differential inputs: every real `.zed` file of `zed/corpus` and `zed/selfhost`, plus short
//! malformed snippets that reach the lexer and parser error paths.

use super::*;

/// Returns `(repo-relative path, text)` for every `.zed` file under `dir`, sorted by path.
pub(super) fn zed_sources(dir: &str) -> Result<Vec<(String, String)>, Box<dyn Error>> {
    let root = repo_root();
    let mut out = Vec::new();
    let mut stack = vec![root.join(dir)];
    while let Some(d) = stack.pop() {
        for ent in fs::read_dir(&d)? {
            let path = ent?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
                let rel = path.strip_prefix(&root)?.to_string_lossy().into_owned();
                out.push((rel, fs::read_to_string(&path)?));
            }
        }
    }
    out.sort();
    assert!(!out.is_empty(), "no .zed files under {dir}");
    Ok(out)
}

/// Returns every corpus file followed by every self-hosted file.
pub(super) fn all_sources() -> Result<Vec<(String, String)>, Box<dyn Error>> {
    let mut out = zed_sources("zed/corpus")?;
    out.extend(zed_sources("zed/selfhost")?);
    Ok(out)
}

/// Malformed or unusual modules: lexer errors, unclosed delimiters, recovery, depth limits.
pub(super) const BAD_MODULES: &[&str] = &[
    "f() -> int = 1 +;",
    "f( -> int = 1;",
    "f() -> int { (1, 2 ;",
    "x = \"unterminated",
    "x = \"\\q bad escape\";",
    "x = 0x;",
    "x = 1e;",
    "x = 12_;",
    "/* open comment",
    "x = 'a';",
    "x = \u{feff}1;",
    "x = \u{fdd0};",
    "x = \"a{b\";",
    "x = \"a{1 + }b\";",
    "struct { a: int }",
    "type = int;",
    "f() -> int = match 1 { 1 -> 2 3 -> 4 };",
    "f() -> int = if true then 1;",
    "f() -> int = if true { 1 } else 2;",
    "f() -> int { loop i { while i < 3; } }",
    "f() -> int { loop i { initial .a = 0; a' = a + 1; }.a }",
    "f() -> int { x = 1 x }",
    "import ;",
    "import a.{b, };",
    "@@@ f() -> int = 1;",
    "f() -> int = ((((((((((((((((((((((((((((((((1))))))))))))))))))))))))))))))));",
    "",
    "   \n\t\n",
    "}",
    "f() -> int = [1, 2,, 3];",
    "f(a: int, a: int) -> int = a;",
    "f() -> int = x.;",
    "f() -> int = #;",
    "f() -> (int, = 1;",
    "f() -> int | = 1;",
    "f() -> int = match x { (a, -> 1 };",
    "f(@erased p: int, x: int) -> int = x;",
    "f(@erased (a, b): (int, int)) -> int = a;",
    "f() -> int { local x = 1; x }",
    ".x = 1;",
    "f() -> int { ._ = 1; 0 }",
    "f() -> int { .(.a, b) = (1, 2); a }",
    "f() -> int { .(_, _) = (1, 2); 0 }",
    "f() -> int = a else 0;",
    "f(g: (a: int, int) -> int) -> int = 0;",
    "f() -> int = .x;",
    "f() -> int { loop { initial .a = 0; .a' = a + 1; }.a }",
    "f() -> int = if true then 1 else { 2 };",
    "f() -> int = if true { 1 } else then 2;",
    "f() -> int = if true then { 1 } else { 2 };",
    "f() -> int { a = x\n .b = 1; a }",
    "f() -> int = a && b &&& c;",
    "f() -> int = 1 == 2 == 3;",
    "f() -> int = if { x = 1; x } then 1 else 2;",
    "f() -> int { a: 1, b: 2 }",
    "f() -> int = { 1 -> 2, 3 };",
    "f() -> int { loop { initial _ = 0; break 1; } }",
    "f() -> int { loop { local initial x = 0; x' = x + 1; } }",
    "f() -> int { loop { initial a[0] = 0 with carryForward; a'[0] = 1; } }",
    "x = \u{202E}1;",
    "x = e\u{0301};",
    "/* a /* b",
    "x = \"\"\"\n  a\n b\n  \"\"\";",
    "x = 007;",
    "x = 1 ~if~ 2;",
];

/// Builds a module that nests `depth` parentheses, to reach the parse depth limit.
pub(super) fn deep_parens(depth: usize) -> String {
    format!("f() -> int = {}1{};", "(".repeat(depth), ")".repeat(depth))
}

/// Expression, type and pattern fragments for the standalone entry points.
pub(super) const EXPRS: &[&str] = &[
    "1 + 2 * 3",
    "a.b(c, d: 1)[2]",
    "if a then b else c",
    "match x { #a -> 1, _ -> 2 }",
    "(x) => x + 1",
    "\"s{1}t\"",
    "[1, 2, 3].len",
    "a and b or not c",
    "1 +",
    "a b",
    "",
];
pub(super) const TYPES: &[&str] = &[
    "int",
    "[int]",
    "(int, Utf8String)",
    "int | #none",
    "(int) -> int",
    "Map(int, [Utf8String])",
    "1..10",
    "not #a",
    "int |",
    "(",
    "",
];
pub(super) const PATS: &[&str] = &[
    "x",
    "_",
    "(a, b)",
    "#ok(v)",
    "#pt(x: 1, y)",
    "1..3",
    "#a | #b",
    "[a, b]",
    "(a,",
    "#",
    "",
];

/// Raw string literals for the decoder: escapes, holes, multi-line indentation and rejected forms.
pub(super) const STRING_LITERALS: &[&str] = &[
    "\"plain\"",
    "\"\"",
    "\"tab\\tnl\\ncr\\rnul\\0\"",
    "\"quote\\\" back\\\\ dollar\\$\"",
    "\"\\u{41}\\u{1F600}\\u{0}\"",
    "\"hole ${x} kept\"",
    "\"\"\"\n  two\n    lines\n  \"\"\"",
    "\"\"\"\n  a\n b\n  \"\"\"",
    "\"bad \\q\"",
    "\"\\u{110000}\"",
    "\"\\u{}\"",
    "\"\\u{D800}\"",
    "\"unterminated",
    "plain",
    "\"é ü 中\"",
];

/// The real grammars under `zed/grammar`, as `(name, text)`.
pub(super) fn grammars() -> Result<Vec<(String, String)>, Box<dyn Error>> {
    let mut out = Vec::new();
    for name in ["lexical.peg", "syntax.peg", "notation.peg"] {
        out.push((
            name.to_owned(),
            fs::read_to_string(repo_root().join("zed/grammar").join(name))?,
        ));
    }
    // Malformed grammars reach the parse and verify error paths.
    for (i, bad) in BAD_GRAMMARS.iter().enumerate() {
        out.push((format!("bad grammar {i}"), (*bad).to_owned()));
    }
    Ok(out)
}

/// Grammars with syntax errors, duplicate and undefined rules, and left recursion.
const BAD_GRAMMARS: &[&str] = &[
    "A = 'a' |",
    "A = ( 'a'",
    "A = 'a'\nA = 'b'",
    "A = B",
    "A = A 'a' | 'b'",
    "A = B 'x'\nB = A | 'y'",
    "A = 'unterminated",
    "",
];

/// Keeps an evenly spaced subset of `texts` whose total size stays within `debug_bytes` in debug
/// builds and within `release_bytes` otherwise, so each test stays under its time limit.
pub(super) fn budget(
    texts: Vec<(String, String)>,
    debug_bytes: usize,
    release_bytes: usize,
) -> Vec<(String, String)> {
    let limit = if cfg!(debug_assertions) {
        debug_bytes
    } else {
        release_bytes
    };
    let total: usize = texts.iter().map(|(_, t)| t.len()).sum();
    let stride = total.div_ceil(limit.max(1)).max(1);
    let mut used = 0;
    let mut out = Vec::new();
    for (k, (tag, text)) in texts.into_iter().enumerate() {
        if k % stride == 0 && used + text.len() <= limit {
            used += text.len();
            out.push((tag, text));
        }
    }
    out
}

/// One PEG differential batch: `(tag, grammar, start rule, inputs)`.
pub(super) type PegRunBatch = (String, String, String, Vec<String>);

/// `(tag, grammar, start rule, inputs)` batches: the lexical grammar over real files and malformed
/// modules, plus small grammars that fail to match, name an unknown start rule, or fail to compile.
pub(super) fn peg_runs() -> Result<Vec<PegRunBatch>, Box<dyn Error>> {
    let lexical = fs::read_to_string(repo_root().join("zed/grammar/lexical.peg"))?;
    let corpus = budget(zed_sources("zed/corpus")?, LEXICAL_DEBUG_BYTES, usize::MAX);
    let mut real: Vec<String> = corpus.into_iter().map(|(_, t)| t).collect();
    real.extend(BAD_MODULES.iter().map(|m| (*m).to_owned()));
    let small = "S = 'a'* 'b'\nT = S S";
    let strs = |xs: &[&str]| xs.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
    Ok(vec![
        (
            "lexical Source".to_owned(),
            lexical,
            "Source".to_owned(),
            real,
        ),
        (
            "small S".to_owned(),
            small.to_owned(),
            "S".to_owned(),
            strs(&["aab", "aa", ""]),
        ),
        (
            "small T".to_owned(),
            small.to_owned(),
            "T".to_owned(),
            strs(&["abab", "ab"]),
        ),
        (
            "small U".to_owned(),
            small.to_owned(),
            "U".to_owned(),
            strs(&["a"]),
        ),
        (
            "compile error".to_owned(),
            "S = U".to_owned(),
            "S".to_owned(),
            strs(&["x"]),
        ),
    ])
}

/// Corpus bytes the lexical grammar runs over in debug builds.
const LEXICAL_DEBUG_BYTES: usize = 4_000;

/// Module pairs for structural equality: every corpus file against the next one (a mismatch), against
/// itself with extra blank lines (equal), and against itself with one operator changed (a mismatch
/// deep inside the tree).
pub(super) fn eq_pairs() -> Result<Vec<(String, String)>, Box<dyn Error>> {
    let corpus = budget(zed_sources("zed/corpus")?, EQ_DEBUG_BYTES, usize::MAX);
    let mut out = Vec::new();
    for (k, (_, a)) in corpus.iter().enumerate() {
        let next = &corpus[(k + 1) % corpus.len()].1;
        out.push((a.clone(), next.clone()));
        out.push((a.clone(), a.replace(";\n", ";\n\n")));
        if let Some(at) = a.rfind(" + ") {
            out.push((a.clone(), format!("{} - {}", &a[..at], &a[at + 3..])));
        }
    }
    for (a, b) in EQ_SNIPPETS {
        out.push(((*a).to_owned(), (*b).to_owned()));
    }
    Ok(out)
}

/// Corpus bytes the structural-equality pairs are built from in debug builds.
const EQ_DEBUG_BYTES: usize = 4_000;

/// Small pairs aimed at single node kinds.
const EQ_SNIPPETS: &[(&str, &str)] = &[
    ("f() -> int = 1;", "f() -> int = 2;"),
    ("f() -> int = 1;", "g() -> int = 1;"),
    ("f(a: int) -> int = a;", "f(b: int) -> int = b;"),
    ("type T = int | #none;", "type T = int | #some;"),
    ("struct S { a: int }", "struct S { a: bool }"),
    ("f() -> int { x = 1; x }", "f() -> int { y = 1; y }"),
    ("f() -> [int] = [1, 2];", "f() -> [int] = [1, 2, 3];"),
    ("import a.b.{c};", "import a.b.{d};"),
    (
        "f() -> int = match x { #a -> 1, _ -> 2 };",
        "f() -> int = match x { #a -> 1, _ -> 3 };",
    ),
    (
        "f() -> int { loop i { initial .a = 0; while i < 3; a' = a + 1; }.a }",
        "f() -> int { loop i { initial .a = 0; while i < 4; a' = a + 1; }.a }",
    ),
];
