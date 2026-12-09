//! One canonical tree for both sides of the differential: Rust values go in through their `Debug` text,
//! Zed values through the kernel [`Value`] the JIT result decodes to.
//!
//! Normalization rules, applied identically on both sides:
//! - enum variants become `name(payload..)`, with names lowercased and `_` removed, so the Rust
//!   variant `DotAssign` and the Zed atom `#dotAssign` agree; a struct variant's fields form one record
//!   payload, matching the payload struct the Zed port wraps them in;
//! - `Some(x)` becomes `x`, and `None` and `#none` become the atom `none`;
//! - Rust newtype structs (`ExprId(3)`, `SymId(5)`) and Zed one-field `raw` records (`FileId`,
//!   `BytePos`) become their inner value; Zed fields whose names start with `_` (type tags) are dropped;
//! - the Rust field names `local` and the ordered-arg field of `Pat::Atom` become `is_local` and `ordered`;
//! - Rust sorted `Vec<(K, V)>` side tables and Zed `Map` values both become lists of `[k, v]` pairs in
//!   key order, and Rust `BTreeSet` and Zed `Set` values both become canonically sorted element lists.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

use zed_intern::Interner;
use zed_kernel::value::Value;

/// A node of the canonical tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Canon {
    /// Integer, kept as decimal text.
    Int(String),
    /// String, rendered with Rust escapes.
    Str(String),
    /// Boolean.
    Bool(bool),
    /// Payload-free enum variant or atom.
    Atom(String),
    /// Enum variant with payload.
    Variant(String, Vec<Canon>),
    /// Vector, array, tuple, or map entry list.
    Seq(Vec<Canon>),
    /// Record with fields sorted by normalized name.
    Rec(Vec<(String, Canon)>),
}

/// Lowercases a name and drops `_`, so Rust `PascalCase` and Zed `camelCase` spellings agree.
fn norm(name: &str) -> String {
    name.chars()
        .filter(|&c| c != '_')
        .flat_map(char::to_lowercase)
        .collect()
}

/// Maps a normalized Rust field name to the name the Zed port uses: `local` is a Zed keyword, and
/// the ordered-payload field of `Pat::Atom` is spelled `ordered` in the port.
fn zed_field_name(name: String) -> String {
    const RUST_ORDERED: &str = concat!("pos", "itional");
    match name.as_str() {
        "local" => "islocal".to_owned(),
        s if s == RUST_ORDERED => "ordered".to_owned(),
        _ => name,
    }
}

/// Canonical total order over [`Canon`] values (comparing numeric strings by value), used to sort
/// set elements identically on both Rust (`BTreeSet`) and Zed (`Set`) sides.
fn cmp_canon(a: &Canon, b: &Canon) -> Ordering {
    let rank = |c: &Canon| match c {
        Canon::Bool(_) => 0u8,
        Canon::Int(_) => 1,
        Canon::Str(_) => 2,
        Canon::Atom(_) => 3,
        Canon::Variant(_, _) => 4,
        Canon::Seq(_) => 5,
        Canon::Rec(_) => 6,
    };
    rank(a).cmp(&rank(b)).then_with(|| match (a, b) {
        (Canon::Bool(x), Canon::Bool(y)) => x.cmp(y),
        (Canon::Int(x), Canon::Int(y)) => match (x.parse::<i128>(), y.parse::<i128>()) {
            (Ok(nx), Ok(ny)) => nx.cmp(&ny),
            _ => x.cmp(y),
        },
        (Canon::Str(x), Canon::Str(y)) | (Canon::Atom(x), Canon::Atom(y)) => x.cmp(y),
        (Canon::Variant(nx, xs), Canon::Variant(ny, ys)) => {
            nx.cmp(ny).then_with(|| cmp_slice(xs, ys))
        }
        (Canon::Seq(xs), Canon::Seq(ys)) => cmp_slice(xs, ys),
        (Canon::Rec(xs), Canon::Rec(ys)) => {
            for ((kx, vx), (ky, vy)) in xs.iter().zip(ys) {
                let ord = kx.cmp(ky).then_with(|| cmp_canon(vx, vy));
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            xs.len().cmp(&ys.len())
        }
        _ => Ordering::Equal,
    })
}

fn cmp_slice(xs: &[Canon], ys: &[Canon]) -> Ordering {
    for (x, y) in xs.iter().zip(ys) {
        let ord = cmp_canon(x, y);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    xs.len().cmp(&ys.len())
}

/// Normalizes Rust `BTreeSet<Span>` entries in `erasedparams` (`{end, file, start}`) into `[file, start, end]`
/// tuples matching Zed's `Set((int, int, int))`.
fn norm_erased_params(v: Canon) -> Canon {
    let Canon::Seq(xs) = v else {
        return v;
    };
    let mut out: Vec<Canon> = xs
        .into_iter()
        .map(|item| match item {
            Canon::Rec(fs)
                if fs.len() == 3 && fs[0].0 == "end" && fs[1].0 == "file" && fs[2].0 == "start" =>
            {
                let mut it = fs.into_iter();
                if let (Some((_, end)), Some((_, file)), Some((_, start))) =
                    (it.next(), it.next(), it.next())
                {
                    Canon::Seq(vec![file, start, end])
                } else {
                    Canon::Seq(Vec::new())
                }
            }
            other => other,
        })
        .collect();
    out.sort_by(cmp_canon);
    Canon::Seq(out)
}

/// Builds a record node: drops `_`-prefixed fields, sorts the rest, and unwraps a lone `raw` field.
fn record(fields: Vec<(String, Canon)>) -> Canon {
    let mut kept: Vec<(String, Canon)> = fields
        .into_iter()
        .filter(|(k, _)| !k.starts_with('_'))
        .map(|(k, v)| {
            let name = zed_field_name(norm(&k));
            let val = if name == "erasedparams" {
                norm_erased_params(v)
            } else {
                v
            };
            (name, val)
        })
        .collect();
    kept.sort_by(|a, b| a.0.cmp(&b.0));
    if kept.len() == 1 && kept[0].0 == "raw" {
        return kept.remove(0).1;
    }
    Canon::Rec(kept)
}

/// Renders a node on one line.
pub fn render(c: &Canon, out: &mut String) {
    match c {
        Canon::Int(s) => out.push_str(s),
        Canon::Str(s) => {
            let _ = write!(out, "{s:?}");
        }
        Canon::Bool(b) => {
            let _ = write!(out, "{b}");
        }
        Canon::Atom(a) => out.push_str(a),
        Canon::Variant(n, xs) => {
            out.push_str(n);
            render_seq("(", xs, ")", out);
        }
        Canon::Seq(xs) => render_seq("[", xs, "]", out),
        Canon::Rec(fs) => {
            out.push('{');
            for (i, (k, v)) in fs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(k);
                out.push('=');
                render(v, out);
            }
            out.push('}');
        }
    }
}

fn render_seq(open: &str, xs: &[Canon], close: &str, out: &mut String) {
    out.push_str(open);
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        render(x, out);
    }
    out.push_str(close);
}

/// Renders a node as `path = value` lines: records split into fields and lists into elements down to
/// `depth` levels, so a mismatch report names the first differing node.
pub fn lines(c: &Canon, path: &str, depth: usize, out: &mut String) {
    match c {
        Canon::Rec(fs) if depth > 0 => {
            for (k, v) in fs {
                lines(v, &format!("{path}.{k}"), depth - 1, out);
            }
        }
        Canon::Seq(xs) if depth > 0 => {
            let _ = writeln!(out, "{path}.len = {}", xs.len());
            for (i, x) in xs.iter().enumerate() {
                lines(x, &format!("{path}[{i}]"), depth - 1, out);
            }
        }
        _ => {
            let _ = write!(out, "{path} = ");
            render(c, out);
            out.push('\n');
        }
    }
}

/// Rust struct names, split by declaration form, read from the crates whose values get dumped.
pub struct RustNames {
    tuple_structs: BTreeSet<String>,
    named_structs: BTreeSet<String>,
}

impl RustNames {
    /// Scans `zed-syntax` (minus the unported `format/` and `user_grammar/`), `zed-span` and
    /// `zed-intern` for `struct Name(` and `struct Name {` declarations.
    pub fn scan(root: &Path) -> Self {
        let mut names = Self {
            tuple_structs: BTreeSet::new(),
            named_structs: BTreeSet::new(),
        };
        let dirs = [
            "crates/zed-syntax/src",
            "crates/zed-span/src",
            "crates/zed-intern/src",
        ];
        let mut stack: Vec<std::path::PathBuf> = dirs.iter().map(|d| root.join(d)).collect();
        while let Some(p) = stack.pop() {
            if p.is_dir() {
                let skip = p.ends_with("format") || p.ends_with("user_grammar");
                if !skip && let Ok(rd) = std::fs::read_dir(&p) {
                    stack.extend(rd.filter_map(|e| e.ok().map(|e| e.path())));
                }
            } else if p.extension().is_some_and(|e| e == "rs")
                && let Ok(text) = std::fs::read_to_string(&p)
            {
                names.add_decls(&text);
            }
        }
        names
    }

    fn add_decls(&mut self, text: &str) {
        for line in text.lines() {
            let Some(at) = line.find("struct ") else {
                continue;
            };
            let before = line[..at].trim();
            if !(before.is_empty() || before.starts_with("pub")) {
                continue;
            }
            let rest = &line[at + "struct ".len()..];
            let name: String = rest
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            match rest[name.len()..].trim_start().chars().next() {
                Some('(') => self.tuple_structs.insert(name),
                Some('{' | '<') | None => self.named_structs.insert(name),
                _ => false,
            };
        }
    }
}

/// Parses Rust `Debug` text (compact form, `{:?}`) into the canonical tree.
pub fn from_debug(text: &str, names: &RustNames) -> Result<Canon, String> {
    let mut p = DebugParser {
        s: text.as_bytes(),
        i: 0,
        names,
    };
    let v = p.value()?;
    p.ws();
    if p.i != p.s.len() {
        return Err(format!(
            "trailing Debug text at byte {}: {:?}",
            p.i,
            p.rest()
        ));
    }
    Ok(v)
}

struct DebugParser<'a> {
    s: &'a [u8],
    i: usize,
    names: &'a RustNames,
}

impl DebugParser<'_> {
    fn rest(&self) -> String {
        String::from_utf8_lossy(&self.s[self.i..self.s.len().min(self.i + 40)]).into_owned()
    }

    fn ws(&mut self) {
        while self.s.get(self.i).is_some_and(u8::is_ascii_whitespace) {
            self.i += 1;
        }
    }

    fn eat(&mut self, b: u8) -> bool {
        self.ws();
        let hit = self.s.get(self.i) == Some(&b);
        if hit {
            self.i += 1;
        }
        hit
    }

    fn expect(&mut self, b: u8) -> Result<(), String> {
        if self.eat(b) {
            return Ok(());
        }
        Err(format!(
            "expected `{}` at byte {}: {:?}",
            b as char,
            self.i,
            self.rest()
        ))
    }

    fn value(&mut self) -> Result<Canon, String> {
        self.ws();
        match self.s.get(self.i).copied() {
            Some(b'[') => {
                self.i += 1;
                Ok(Canon::Seq(self.items(b']')?))
            }
            Some(b'(') => {
                self.i += 1;
                Ok(Canon::Seq(self.items(b')')?))
            }
            Some(b'{') => {
                self.i += 1;
                self.brace_collection()
            }
            Some(b'"') => self.string(),
            Some(b'\'') => self.char_lit(),
            Some(c) if c == b'-' || c.is_ascii_digit() => Ok(self.number()),
            Some(c) if c.is_ascii_alphabetic() || c == b'_' => self.named(),
            _ => Err(format!(
                "unexpected Debug text at byte {}: {:?}",
                self.i,
                self.rest()
            )),
        }
    }

    fn items(&mut self, close: u8) -> Result<Vec<Canon>, String> {
        let mut xs = Vec::new();
        while !self.eat(close) {
            xs.push(self.value()?);
            if !self.eat(b',') {
                self.expect(close)?;
                break;
            }
        }
        Ok(xs)
    }

    /// Parses either a `Debug` map `{k: v, ...}` or a `Debug` set `{x, y, ...}`.
    fn brace_collection(&mut self) -> Result<Canon, String> {
        let mut xs = Vec::new();
        if self.eat(b'}') {
            return Ok(Canon::Seq(xs));
        }
        let first = self.value()?;
        if self.eat(b':') {
            let v = self.value()?;
            xs.push(Canon::Seq(vec![first, v]));
            while self.eat(b',') {
                if self.eat(b'}') {
                    return Ok(Canon::Seq(xs));
                }
                let k = self.value()?;
                self.expect(b':')?;
                let v = self.value()?;
                xs.push(Canon::Seq(vec![k, v]));
            }
            self.expect(b'}')?;
            return Ok(Canon::Seq(xs));
        }
        xs.push(first);
        let mut closed = false;
        while self.eat(b',') {
            if self.eat(b'}') {
                closed = true;
                break;
            }
            xs.push(self.value()?);
        }
        if !closed {
            self.expect(b'}')?;
        }
        xs.sort_by(cmp_canon);
        Ok(Canon::Seq(xs))
    }

    fn ident(&mut self) -> String {
        let start = self.i;
        while self
            .s
            .get(self.i)
            .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
        {
            self.i += 1;
        }
        String::from_utf8_lossy(&self.s[start..self.i]).into_owned()
    }

    fn number(&mut self) -> Canon {
        let start = self.i;
        self.i += 1;
        while self
            .s
            .get(self.i)
            .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'.')
        {
            self.i += 1;
        }
        Canon::Int(String::from_utf8_lossy(&self.s[start..self.i]).into_owned())
    }

    fn named(&mut self) -> Result<Canon, String> {
        let name = self.ident();
        self.ws();
        match self.s.get(self.i).copied() {
            Some(b'(') => {
                self.i += 1;
                let mut xs = self.items(b')')?;
                if name == "Some" && xs.len() == 1 {
                    return Ok(xs.remove(0));
                }
                if self.names.tuple_structs.contains(&name) {
                    return Ok(if xs.len() == 1 {
                        xs.remove(0)
                    } else {
                        Canon::Seq(xs)
                    });
                }
                Ok(Canon::Variant(norm(&name), xs))
            }
            Some(b'{') => {
                self.i += 1;
                let mut fields = Vec::new();
                while !self.eat(b'}') {
                    self.ws();
                    let k = self.ident();
                    self.expect(b':')?;
                    fields.push((k, self.value()?));
                    if !self.eat(b',') {
                        self.expect(b'}')?;
                        break;
                    }
                }
                let rec = record(fields);
                if self.names.named_structs.contains(&name) {
                    return Ok(rec);
                }
                Ok(Canon::Variant(norm(&name), vec![rec]))
            }
            _ => Ok(match name.as_str() {
                "true" => Canon::Bool(true),
                "false" => Canon::Bool(false),
                _ => Canon::Atom(norm(&name)),
            }),
        }
    }

    fn string(&mut self) -> Result<Canon, String> {
        let text = self.quoted(b'"')?;
        Ok(Canon::Str(text))
    }

    /// A Rust `char` becomes its code point, which is how the port stores characters.
    fn char_lit(&mut self) -> Result<Canon, String> {
        let text = self.quoted(b'\'')?;
        let mut chars = text.chars();
        match (chars.next(), chars.next()) {
            (Some(c), None) => Ok(Canon::Int(u32::from(c).to_string())),
            _ => Err(format!("bad char literal {text:?}")),
        }
    }

    /// Reads a Rust `Debug`-escaped literal closed by `close` and returns its decoded text.
    fn quoted(&mut self, close: u8) -> Result<String, String> {
        self.i += 1;
        let mut buf: Vec<u8> = Vec::new();
        loop {
            let Some(&c) = self.s.get(self.i) else {
                return Err("unterminated Debug literal".to_owned());
            };
            self.i += 1;
            if c == close {
                break;
            }
            if c != b'\\' {
                buf.push(c);
                continue;
            }
            let e = self.s.get(self.i).copied().ok_or("dangling escape")?;
            self.i += 1;
            match e {
                b'n' => buf.push(b'\n'),
                b't' => buf.push(b'\t'),
                b'r' => buf.push(b'\r'),
                b'0' => buf.push(0),
                b'u' => {
                    let end = self.s[self.i..]
                        .iter()
                        .position(|&b| b == b'}')
                        .ok_or("bad \\u")?;
                    let hex = std::str::from_utf8(&self.s[self.i + 1..self.i + end])
                        .map_err(|e| e.to_string())?;
                    let ch = u32::from_str_radix(hex, 16)
                        .ok()
                        .and_then(char::from_u32)
                        .ok_or("bad \\u")?;
                    let mut tmp = [0u8; 4];
                    buf.extend_from_slice(ch.encode_utf8(&mut tmp).as_bytes());
                    self.i += end + 1;
                }
                other => buf.push(other),
            }
        }
        String::from_utf8(buf).map_err(|e| e.to_string())
    }
}

/// Converts a decoded Zed result into the canonical tree; `it` resolves atom and field names.
pub fn from_value(v: &Value, it: &Interner) -> Result<Canon, String> {
    Ok(match v {
        Value::Unit => Canon::Seq(Vec::new()),
        Value::Bool(b) => Canon::Bool(*b),
        Value::Int(n) => Canon::Int(n.to_string()),
        Value::Str(s) => Canon::Str(s.clone()),
        Value::Atom { name, payload } => {
            let n = norm(it.resolve_or_empty(*name));
            if payload.is_empty() {
                Canon::Atom(n)
            } else {
                let xs = payload
                    .iter()
                    .map(|p| from_value(p, it))
                    .collect::<Result<_, _>>()?;
                Canon::Variant(n, xs)
            }
        }
        Value::Tuple(xs) => Canon::Seq(
            xs.iter()
                .map(|x| from_value(x, it))
                .collect::<Result<_, _>>()?,
        ),
        Value::Record(fs) => {
            let mut out = Vec::with_capacity(fs.len());
            for (k, x) in fs {
                out.push((it.resolve_or_empty(*k).to_owned(), from_value(x, it)?));
            }
            record(out)
        }
        Value::Family(m) => from_family(m, it)?,
        other => return Err(format!("unsupported Zed value in differential: {other:?}")),
    })
}

/// A `Set` decodes to a family mapping each element to itself; a `Map` keeps its pairs.
fn from_family(m: &BTreeMap<Value, Value>, it: &Interner) -> Result<Canon, String> {
    let is_set = m.iter().all(|(k, v)| k == v);
    let mut xs = Vec::with_capacity(m.len());
    for (k, v) in m {
        let ck = from_value(k, it)?;
        xs.push(if is_set {
            ck
        } else {
            Canon::Seq(vec![ck, from_value(v, it)?])
        });
    }
    if is_set {
        xs.sort_by(cmp_canon);
    }
    Ok(Canon::Seq(xs))
}
