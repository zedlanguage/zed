#![forbid(unsafe_code)]
//! Automated validation suite for the Zed TextMate grammar and editor package
//! (`editors/textmate/`): strict RFC-8259 JSON duplicate-key checks, manifest
//! and language-configuration schema validation, repository reachability,
//! Oniguruma fixed-length lookbehind & ReDoS static analysis, exact 36-keyword
//! and 6-positional-word parity with `zed-syntax`, and live Node.js TextMate
//! state-stack tokenization across every construct and `zed/corpus/`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{Keyword, lex};

type TestRes = Result<(), String>;

#[derive(Debug, Clone)]
enum JsonVal {
    Null,
    Bool,
    Num,
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self, ctx: &str) -> Result<&BTreeMap<String, JsonVal>, String> {
        match self {
            Self::Obj(map) => Ok(map),
            _ => Err(format!("{ctx}: expected JSON object")),
        }
    }

    fn as_arr(&self, ctx: &str) -> Result<&[JsonVal], String> {
        match self {
            Self::Arr(items) => Ok(items),
            _ => Err(format!("{ctx}: expected JSON array")),
        }
    }

    fn as_str(&self, ctx: &str) -> Result<&str, String> {
        match self {
            Self::Str(s) => Ok(s),
            _ => Err(format!("{ctx}: expected JSON string")),
        }
    }

    fn field(&self, key: &str, ctx: &str) -> Result<&JsonVal, String> {
        self.as_obj(ctx)?
            .get(key)
            .ok_or_else(|| format!("{ctx}: missing required field `{key}`"))
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    const fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn parse_doc(src: &'a str) -> Result<JsonVal, String> {
        let mut parser = Self::new(src);
        let val = parser.parse_value()?;
        parser.skip_ws();
        if parser.pos != parser.bytes.len() {
            return Err(format!("trailing JSON bytes at offset {}", parser.pos));
        }
        Ok(val)
    }

    fn skip_ws(&mut self) {
        while matches!(self.bytes.get(self.pos), Some(b' ' | b'\n' | b'\r' | b'\t')) {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect_byte(&mut self, want: u8) -> Result<(), String> {
        match self.peek() {
            Some(got) if got == want => {
                self.pos += 1;
                Ok(())
            }
            Some(got) => Err(format!(
                "JSON byte mismatch at {}: expected {:?}, got {:?}",
                self.pos, want as char, got as char
            )),
            None => Err(format!("unexpected EOF expecting {:?}", want as char)),
        }
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b't') => self.parse_lit(b"true", JsonVal::Bool),
            Some(b'f') => self.parse_lit(b"false", JsonVal::Bool),
            Some(b'n') => self.parse_lit(b"null", JsonVal::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(other) => Err(format!(
                "unexpected JSON byte {:?} at {}",
                other as char, self.pos
            )),
            None => Err("unexpected EOF in JSON value".to_string()),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at {}", self.pos))
        }
    }

    fn parse_number(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let d_start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        if self.pos == d_start {
            return Err(format!("invalid JSON number at {start}"));
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let _raw = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| format!("UTF-8 number error: {e}"))?;
        Ok(JsonVal::Num)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                self.push_escape(&mut out)?;
                continue;
            }
            if b < 0x20 {
                return Err(format!("unescaped control byte 0x{b:02X} at {}", self.pos));
            }
            let rest = std::str::from_utf8(&self.bytes[self.pos..])
                .map_err(|e| format!("invalid UTF-8 at {}: {e}", self.pos))?;
            let ch = rest
                .chars()
                .next()
                .ok_or_else(|| "unexpected EOF in string".to_string())?;
            out.push(ch);
            self.pos += ch.len_utf8();
        }
        Err("unterminated JSON string".to_string())
    }

    fn push_escape(&mut self, out: &mut String) -> Result<(), String> {
        let esc = self
            .peek()
            .ok_or_else(|| "unterminated JSON escape".to_string())?;
        self.pos += 1;
        match esc {
            b'"' => out.push('"'),
            b'\\' => out.push('\\'),
            b'/' => out.push('/'),
            b'b' => out.push('\u{0008}'),
            b'f' => out.push('\u{000C}'),
            b'n' => out.push('\n'),
            b'r' => out.push('\r'),
            b't' => out.push('\t'),
            b'u' => {
                let hex = self
                    .bytes
                    .get(self.pos..self.pos + 4)
                    .ok_or_else(|| format!("short \\u escape at {}", self.pos))?;
                let hex_str =
                    std::str::from_utf8(hex).map_err(|e| format!("bad \\u UTF-8: {e}"))?;
                let code = u32::from_str_radix(hex_str, 16)
                    .map_err(|e| format!("bad \\u hex `{hex_str}`: {e}"))?;
                let ch =
                    char::from_u32(code).ok_or_else(|| format!("invalid scalar U+{code:04X}"))?;
                out.push(ch);
                self.pos += 4;
            }
            other => return Err(format!("invalid JSON escape \\{}", other as char)),
        }
        Ok(())
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'[')?;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("expected `,` or `]` at {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'{')?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':')?;
            let val = self.parse_value()?;
            if map.insert(key.clone(), val).is_some() {
                return Err(format!("duplicate JSON object key `{key}`"));
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => return Err(format!("expected `,` or `}}` at {}", self.pos)),
            }
        }
    }
}

fn repo_root() -> Result<PathBuf, String> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .ok_or_else(|| "unable to resolve workspace root from CARGO_MANIFEST_DIR".to_string())
}

fn load_json(path: &Path) -> Result<JsonVal, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    JsonParser::parse_doc(&raw).map_err(|e| format!("parse {}: {e}", path.display()))
}

fn validate_scope_name(scope: &str, ctx: &str) -> TestRes {
    if scope.is_empty() {
        return Err(format!("{ctx}: empty scope name"));
    }
    let valid_end = scope.ends_with(".zed") || scope.ends_with(".zed.embedded");
    if !valid_end {
        return Err(format!("{ctx}: scope `{scope}` must end with `.zed`"));
    }
    if !scope
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
    {
        return Err(format!("{ctx}: scope `{scope}` has invalid characters"));
    }
    Ok(())
}

fn check_regex_quantifier(
    b: u8,
    i: usize,
    bytes: &[u8],
    group_stack: &mut [(bool, bool)],
    pat: &str,
    ctx: &str,
) -> TestRes {
    if b == b'?' && i > 0 && bytes[i - 1] == b'(' {
        return Ok(());
    }
    if group_stack.iter().any(|&(lb, _)| lb) {
        return Err(format!(
            "{ctx}: variable-length quantifier `{}` inside lookbehind in `{pat}`",
            b as char
        ));
    }
    if matches!(b, b'*' | b'+')
        && let Some(parent) = group_stack.last_mut()
    {
        parent.1 = true;
    }
    Ok(())
}

fn validate_oniguruma_regex(pat: &str, ctx: &str) -> TestRes {
    if pat.is_empty() {
        return Err(format!("{ctx}: empty regex pattern"));
    }
    for bad in ["(?P<", "(?P=", "(?(", "\\K"] {
        if pat.contains(bad) {
            return Err(format!("{ctx}: non-Oniguruma sequence `{bad}` in `{pat}`"));
        }
    }
    let bytes = pat.as_bytes();
    let (mut i, mut in_class) = (0usize, false);
    let mut group_stack: Vec<(bool, bool)> = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' {
            if i + 1 >= bytes.len() {
                return Err(format!("{ctx}: trailing backslash in `{pat}`"));
            }
            i += 2;
            continue;
        }
        if in_class {
            in_class = b != b']';
            i += 1;
            continue;
        }
        match b {
            b'[' => in_class = true,
            b'(' => {
                let is_lb = bytes[i..].starts_with(b"(?<=") || bytes[i..].starts_with(b"(?<!");
                group_stack.push((is_lb, false));
                if is_lb {
                    i += 4;
                    continue;
                }
            }
            b')' => {
                let (_, inner_q) = group_stack
                    .pop()
                    .ok_or_else(|| format!("{ctx}: unmatched `)` in `{pat}`"))?;
                let next_is_repeat = matches!(bytes.get(i + 1), Some(b'*' | b'+' | b'{'));
                if inner_q && next_is_repeat {
                    return Err(format!(
                        "{ctx}: nested quantifier risk in `{pat}` near byte {i}"
                    ));
                }
                if (inner_q || next_is_repeat)
                    && let Some(parent) = group_stack.last_mut()
                {
                    parent.1 = true;
                }
            }
            b'*' | b'+' | b'?' | b'{' => {
                check_regex_quantifier(b, i, bytes, &mut group_stack, pat, ctx)?;
            }
            _ => {}
        }
        i += 1;
    }
    if in_class {
        return Err(format!("{ctx}: unclosed character class in `{pat}`"));
    }
    if !group_stack.is_empty() {
        return Err(format!("{ctx}: unclosed group `(` in `{pat}`"));
    }
    Ok(())
}

type RuleGraph<'a> = (BTreeSet<String>, Vec<(String, &'a str)>);

fn collect_rule_graph<'a>(
    root_patterns: &'a [JsonVal],
    repo: &'a BTreeMap<String, JsonVal>,
) -> Result<RuleGraph<'a>, String> {
    let mut visited = BTreeSet::new();
    let mut regexes = Vec::new();
    let mut work: Vec<(String, &'a JsonVal)> = root_patterns
        .iter()
        .enumerate()
        .map(|(idx, v)| (format!("patterns[{idx}]"), v))
        .collect();

    while let Some((ctx, node)) = work.pop() {
        let obj = node.as_obj(&ctx)?;
        if let Some(inc) = obj.get("include") {
            let target = inc.as_str(&format!("{ctx}.include"))?;
            if let Some(name) = target.strip_prefix('#') {
                let def = repo
                    .get(name)
                    .ok_or_else(|| format!("{ctx}: unresolved include `{target}`"))?;
                if visited.insert(name.to_string()) {
                    work.push((format!("repository.{name}"), def));
                }
            } else if target != "$self" {
                return Err(format!("{ctx}: unsupported include `{target}`"));
            }
        }
        for scope_key in ["name", "contentName"] {
            if let Some(v) = obj.get(scope_key) {
                validate_scope_name(v.as_str(&format!("{ctx}.{scope_key}"))?, &ctx)?;
            }
        }
        for rx_key in ["match", "begin", "end"] {
            if let Some(v) = obj.get(rx_key) {
                regexes.push((format!("{ctx}.{rx_key}"), v.as_str(&ctx)?));
            }
        }
        if let Some(pats) = obj.get("patterns") {
            for (idx, sub) in pats.as_arr(&format!("{ctx}.patterns"))?.iter().enumerate() {
                work.push((format!("{ctx}.patterns[{idx}]"), sub));
            }
        }
        for cap_key in ["captures", "beginCaptures", "endCaptures"] {
            if let Some(caps) = obj.get(cap_key) {
                for (grp, sub) in caps.as_obj(&format!("{ctx}.{cap_key}"))? {
                    work.push((format!("{ctx}.{cap_key}.{grp}"), sub));
                }
            }
        }
    }
    Ok((visited, regexes))
}

fn extract_word_alternatives(pat: &str) -> Vec<String> {
    let bytes = pat.as_bytes();
    let mut words = Vec::new();
    let mut cur = String::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            if !cur.is_empty() {
                words.push(std::mem::take(&mut cur));
            }
            i += 2;
            continue;
        }
        if bytes[i].is_ascii_alphabetic() {
            cur.push(bytes[i] as char);
        } else if !cur.is_empty() {
            words.push(std::mem::take(&mut cur));
        }
        i += 1;
    }
    if !cur.is_empty() {
        words.push(cur);
    }
    words
}

fn walk_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("read_dir {}: {e}", dir.display()))?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("dir entry error: {e}"))?
        .into_iter()
        .map(|e| e.path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            walk_zed_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn verify_language_config(lang_cfg: &JsonVal) -> TestRes {
    let comments = lang_cfg.field("comments", "lang_cfg")?;
    assert_eq!(
        comments.field("lineComment", "comments")?.as_str("line")?,
        "//"
    );
    let blk = comments.field("blockComment", "comments")?.as_arr("blk")?;
    assert_eq!((blk[0].as_str("b0")?, blk[1].as_str("b1")?), ("/*", "*/"));
    assert_eq!(
        lang_cfg.field("brackets", "lang_cfg")?.as_arr("br")?.len(),
        3
    );
    assert!(
        !lang_cfg
            .field("autoClosingPairs", "lang_cfg")?
            .as_arr("ac")?
            .is_empty()
    );
    assert!(
        !lang_cfg
            .field("surroundingPairs", "lang_cfg")?
            .as_arr("sp")?
            .is_empty()
    );
    let wp = lang_cfg.field("wordPattern", "lang_cfg")?.as_str("wp")?;
    assert!(wp.contains('\'') && wp.contains('#'));
    Ok(())
}

#[test]
fn textmate_manifest_and_language_config_valid() -> TestRes {
    let root = repo_root()?;
    let tm_dir = root.join("editors/textmate");
    let grammar = load_json(&tm_dir.join("zed.tmLanguage.json"))?;
    let lang_cfg = load_json(&tm_dir.join("language-configuration.json"))?;
    let pkg = load_json(&tm_dir.join("package.json"))?;
    let readme =
        fs::read_to_string(tm_dir.join("README.md")).map_err(|e| format!("read README.md: {e}"))?;

    assert!(
        !grammar
            .field("$schema", "tm")?
            .as_str("$schema")?
            .is_empty()
    );
    assert_eq!(grammar.field("name", "tm")?.as_str("name")?, "Zed");
    assert_eq!(
        grammar.field("scopeName", "tm")?.as_str("scopeName")?,
        "source.zed"
    );
    let ftypes: Vec<&str> = grammar
        .field("fileTypes", "tm")?
        .as_arr("fileTypes")?
        .iter()
        .map(|v| v.as_str("fileTypes[]"))
        .collect::<Result<_, _>>()?;
    assert!(ftypes.contains(&"zed"));

    let contribs = pkg.field("contributes", "pkg")?;
    let langs = contribs
        .field("languages", "contributes")?
        .as_arr("langs")?;
    assert_eq!(langs.len(), 1);
    assert_eq!(langs[0].field("id", "lang")?.as_str("id")?, "zed");
    let cfg_rel = langs[0]
        .field("configuration", "lang")?
        .as_str("configuration")?;
    assert!(tm_dir.join(cfg_rel).is_file());

    let grams = contribs.field("grammars", "contributes")?.as_arr("grams")?;
    assert_eq!(grams.len(), 1);
    assert_eq!(
        grams[0].field("scopeName", "gram")?.as_str("scopeName")?,
        "source.zed"
    );
    let gram_rel = grams[0].field("path", "gram")?.as_str("path")?;
    assert!(tm_dir.join(gram_rel).is_file());

    verify_language_config(&lang_cfg)?;
    for needle in [
        "source.zed",
        "zed.tmLanguage.json",
        "language-configuration.json",
        "VS Code",
        "Shiki",
        "Linguist",
    ] {
        assert!(readme.contains(needle), "README.md missing `{needle}`");
    }
    Ok(())
}

#[test]
fn textmate_repository_graph_and_oniguruma_safety() -> TestRes {
    let root = repo_root()?;
    let grammar = load_json(&root.join("editors/textmate/zed.tmLanguage.json"))?;
    let patterns = grammar.field("patterns", "tm")?.as_arr("patterns")?;
    let repo = grammar.field("repository", "tm")?.as_obj("repository")?;
    assert!(!patterns.is_empty());
    assert!(!repo.is_empty());

    let (visited, regexes) = collect_rule_graph(patterns, repo)?;
    let all_keys: BTreeSet<String> = repo.keys().cloned().collect();
    let unused: Vec<&String> = all_keys.difference(&visited).collect();
    assert!(unused.is_empty(), "unused repository entries: {unused:?}");
    assert!(
        regexes.len() >= 35,
        "expected comprehensive rule regexes, got {}",
        regexes.len()
    );

    for (ctx, pat) in &regexes {
        validate_oniguruma_regex(pat, ctx)?;
    }

    // Negative controls proving each static validator catches real defects.
    assert!(JsonParser::parse_doc(r#"{"a": 1, "a": 2}"#).is_err());
    assert!(validate_oniguruma_regex("(?P<id>[a-z]+)", "neg-pcre").is_err());
    assert!(validate_oniguruma_regex("(?<=a+)b", "neg-var-lb").is_err());
    assert!(validate_oniguruma_regex("(a+)+$", "neg-redos").is_err());
    let bad_inc = JsonParser::parse_doc(r##"[{"include": "#missing"}]"##)?;
    assert!(collect_rule_graph(bad_inc.as_arr("bad")?, repo).is_err());
    Ok(())
}

fn verify_corpus_lex_and_node(root: &Path) -> TestRes {
    let mut corpus_files = Vec::new();
    walk_zed_files(&root.join("zed/corpus"), &mut corpus_files)?;
    assert!(corpus_files.len() >= 30);
    let mut interner = Interner::new();
    for (idx, file) in corpus_files.iter().enumerate() {
        let src = fs::read_to_string(file).map_err(|e| format!("read {}: {e}", file.display()))?;
        let fid = FileId(u32::try_from(idx).unwrap_or(u32::MAX));
        let toks = lex(fid, &src, &mut interner)
            .map_err(|e| format!("zed_syntax::lex failed on {}: {e:?}", file.display()))?;
        assert!(!toks.is_empty());
    }

    let script = root.join("editors/textmate/verify_grammar.mjs");
    let output = Command::new("node")
        .arg(&script)
        .output()
        .map_err(|e| format!("failed to run node {}: {e}", script.display()))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "verify_grammar.mjs failed ({}):\nstdout: {stdout}\nstderr: {stderr}",
        output.status
    );
    assert!(
        stdout.contains("TEXTMATE_NODE_VERIFY_OK"),
        "missing success marker from verify_grammar.mjs: {stdout}"
    );
    Ok(())
}

#[test]
fn textmate_keyword_and_corpus_parity_with_zed_syntax() -> TestRes {
    let root = repo_root()?;
    let grammar = load_json(&root.join("editors/textmate/zed.tmLanguage.json"))?;
    let repo = grammar.field("repository", "tm")?.as_obj("repository")?;

    let mut grammar_kws = BTreeSet::new();
    let kw_rules = repo
        .get("keywords")
        .ok_or_else(|| "missing repository.keywords".to_string())?
        .field("patterns", "keywords")?
        .as_arr("keywords.patterns")?;
    for rule in kw_rules {
        let pat = rule.field("match", "kw")?.as_str("kw.match")?;
        for w in extract_word_alternatives(pat) {
            assert!(
                Keyword::lookup(&w).is_some(),
                "non-reserved word `{w}` placed in reserved #keywords rule"
            );
            grammar_kws.insert(w);
        }
    }
    assert_eq!(
        grammar_kws.len(),
        36,
        "expected exact 36 reserved keywords in #keywords, got {}: {grammar_kws:?}",
        grammar_kws.len()
    );

    let mut pos_text = String::new();
    for key in ["position-sensitive-keywords", "grammar-body"] {
        let rules = repo
            .get(key)
            .ok_or_else(|| format!("missing repository.{key}"))?
            .field("patterns", key)?
            .as_arr(key)?;
        for r in rules {
            if let Some(m) = r.as_obj(key)?.get("match") {
                pos_text.push_str(m.as_str(key)?);
                pos_text.push(' ');
            }
        }
    }
    for word in [
        "then",
        "where",
        "carryForward",
        "tree",
        "compensated",
        "sep",
    ] {
        assert!(
            pos_text.contains(word),
            "position-sensitive word `{word}` missing from position-sensitive/grammar rules"
        );
    }

    let raw_tm = fs::read_to_string(root.join("editors/textmate/zed.tmLanguage.json"))
        .map_err(|e| format!("read editors/textmate/zed.tmLanguage.json: {e}"))?;
    assert!(
        !raw_tm.contains("positional"),
        "legacy `positional` reference must be retired from editors/textmate/zed.tmLanguage.json"
    );

    let vscode_path = root.join("zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json");
    let raw_vs = fs::read_to_string(&vscode_path)
        .map_err(|e| format!("read {}: {e}", vscode_path.display()))?;
    assert!(
        !raw_vs.contains("positional"),
        "legacy `positional` reference must be retired from vscode_ext grammar"
    );
    let vs_grammar = load_json(&vscode_path)?;
    assert_eq!(
        vs_grammar.field("scopeName", "vs")?.as_str("scopeName")?,
        "source.zed"
    );
    let tm_patterns = grammar.field("patterns", "tm")?.as_arr("tm.patterns")?;
    let vs_patterns = vs_grammar.field("patterns", "vs")?.as_arr("vs.patterns")?;
    assert_eq!(
        format!("{tm_patterns:?}"),
        format!("{vs_patterns:?}"),
        "vscode_ext patterns out of sync with editors/textmate/zed.tmLanguage.json"
    );
    let vs_repo = vs_grammar.field("repository", "vs")?.as_obj("vs.repo")?;
    assert_eq!(
        format!("{repo:?}"),
        format!("{vs_repo:?}"),
        "vscode_ext repository out of sync with editors/textmate/zed.tmLanguage.json"
    );

    verify_corpus_lex_and_node(&root)
}
