//! Shared helpers for `r9_full_parallel_bootstrap`: filesystem parity scanner,
//! ELF64 strict auditor, 4-way differential oracle wrapper, and RFC-8259 JSON parser.

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::{extract_elf_dt_needed, extract_elf_rpaths};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::oracle::{MAX_STANDALONE_AOT_BYTES, OracleConfig};
use zed_driver::{
    BuildConfig, CompileConfig, SyntaxMode, build_aot, compile_source_with_mode,
    format_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{BindTarget, Decl, Expr, ExprId, InitTarget, Stmt};
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, load_corpus};
use zed_syntax::parse_module_with_mode;

pub type TestRes = Result<(), Box<dyn Error>>;
static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(1);

const ALLOWED_DT_NEEDED: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libgcc_s.so.1",
    "ld-linux-x86-64.so.2",
    "libpthread.so.0",
    "libdl.so.2",
    "librt.so.1",
];

pub struct TempDirGuard(pub PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

pub fn libzed_root() -> PathBuf {
    std::env::var("ZED_LIBZED_DIR")
        .ok()
        .filter(|d| !d.is_empty())
        .map_or_else(|| repo_root().join("../libzed"), PathBuf::from)
}

pub fn temp_dir(label: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("zed_r9_fullfp_{label}_{}_{id}", std::process::id()));
    fs::create_dir_all(&dir)?;
    Ok(TempDirGuard(dir))
}

pub fn walk_ext(root: &Path, base: &Path, ext: &str, out: &mut Vec<String>) -> TestRes {
    let mut entries: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(root)? {
        entries.push(entry?.path());
    }
    entries.sort();
    for path in entries {
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            walk_ext(&path, base, ext, out)?;
        } else if meta.is_file() && path.extension().and_then(|e| e.to_str()) == Some(ext) {
            let rel = path
                .strip_prefix(base)?
                .to_string_lossy()
                .replace('\\', "/");
            out.push(rel);
        }
    }
    Ok(())
}

pub fn digest_bytes(domain: &str, data: &[u8]) -> Digest {
    let mut h = Hasher::with_domain(domain);
    h.write_bytes(data);
    h.finish()
}

pub fn zed_dig_expr(d: &Digest) -> String {
    let mut parts = Vec::with_capacity(4);
    for (i, ch) in d.0.as_chunks::<8>().0.iter().enumerate() {
        let v = i64::from_le_bytes(*ch);
        let lit = if v == i64::MIN {
            "(-9223372036854775807 - 1)".to_owned()
        } else {
            v.to_string()
        };
        parts.push(format!("d{i}: {lit}"));
    }
    format!("FpfDigest256({})", parts.join(", "))
}

pub fn zed_packed_bytes7_expr(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "Bytes()".to_owned();
    }
    let mut words = Vec::with_capacity(bytes.len().div_ceil(7));
    for chunk in bytes.chunks(7) {
        let mut w = 0u64;
        for (j, &b) in chunk.iter().enumerate() {
            w |= u64::from(b) << (8 * j);
        }
        words.push(w.to_string());
    }
    format!("s1_unpack_bytes7([{}, {}])", bytes.len(), words.join(", "))
}

pub fn audit_elf_strict(tag: &str, elf: &[u8]) -> TestRes {
    let a = check_standalone_elf(
        elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        a.total_bytes < MAX_STANDALONE_AOT_BYTES && a.debug_bytes == 0,
        "[{tag}] ELF size {} >= 1 MB or debug_bytes {}",
        a.total_bytes,
        a.debug_bytes
    );
    assert!(extract_elf_rpaths(elf)?.is_empty());
    let bad: Vec<String> = extract_elf_dt_needed(elf)?
        .into_iter()
        .filter(|lib| !ALLOWED_DT_NEEDED.contains(&lib.as_str()))
        .collect();
    assert!(bad.is_empty(), "[{tag}] unexpected DT_NEEDED: {bad:?}");
    let info = inspect_elf64(elf)?;
    for sym in info
        .defined
        .iter()
        .map(|e| e.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        assert!(
            !COMPILER_SYMBOL_DENYLIST
                .iter()
                .any(|b| low.contains(&b.to_ascii_lowercase())),
            "[{tag}] disallowed symbol `{sym}`"
        );
    }
    Ok(())
}

pub fn detect_mode(src: &str) -> SyntaxMode {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    if parsed.errors.is_empty() {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    }
}

pub fn check_config_for(mode: SyntaxMode) -> CheckConfig {
    match mode {
        SyntaxMode::DotAssign => CheckConfig::DOT_ASSIGN,
        SyntaxMode::Legacy => CheckConfig::UNIFORM_BLOCKS,
    }
}

/// Converts a staged copy of a still-Legacy `zed/bootstrap/` unit to `DotAssign`
/// when linking alongside migrated `zed/bootstrap_full/` modules; no-op once migrated.
pub fn stage_as_dot_assign(src: &str) -> String {
    if detect_mode(src) == SyntaxMode::DotAssign {
        return src.to_owned();
    }
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    let arena = &parsed.arena;
    let bytes = src.as_bytes();
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let push_dots = |start: usize, end: usize, edits: &mut Vec<(usize, usize, String)>| {
        let lim = end.min(bytes.len());
        let mut i = start;
        loop {
            while i < lim && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i >= lim || !(bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                break;
            }
            let id_s = i;
            while i < lim && is_id(bytes[i]) {
                i += 1;
            }
            if &src[id_s..i] != "_" && bytes.get(i) != Some(&b'\'') {
                edits.push((id_s, id_s, ".".to_owned()));
            }
            while i < lim && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i < lim && bytes[i] == b',' {
                i += 1;
            } else {
                break;
            }
        }
    };
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let Some(Expr::Block { stmts, tail }) = arena.expr(ExprId(raw)) else {
            continue;
        };
        for &stmt in stmts {
            match arena.stmt(stmt) {
                Some(Stmt::Bind { local: true, .. }) => {
                    if let Some(sp) = arena.stmt_span(stmt) {
                        let s = sp.start.as_usize();
                        if src.get(s..s + 5) == Some("local")
                            && bytes.get(s + 5).is_some_and(u8::is_ascii_whitespace)
                        {
                            let mut e = s + 5;
                            while bytes.get(e).is_some_and(u8::is_ascii_whitespace) {
                                e += 1;
                            }
                            edits.push((s, e, String::new()));
                        }
                    }
                }
                Some(Stmt::Bind {
                    local: false,
                    targets,
                    ..
                }) if tail.is_none() && !matches!(targets.as_slice(), [BindTarget::Wild]) => {
                    if let Some(sp) = arena.stmt_span(stmt) {
                        push_dots(sp.start.as_usize(), sp.end.as_usize(), &mut edits);
                    }
                }
                Some(Stmt::Initial {
                    target: InitTarget::Typed { .. } | InitTarget::Names(_),
                    ..
                }) => {
                    if let Some(sp) = arena.stmt_span(stmt) {
                        let s = sp.start.as_usize();
                        if src.get(s..s + 7) == Some("initial") {
                            push_dots(s + 7, sp.end.as_usize(), &mut edits);
                        }
                    }
                }
                Some(&Stmt::Decl(mut did)) => {
                    while let Some(Decl::Annotated { decl, .. }) = arena.decl(did) {
                        did = *decl;
                    }
                    let is_loc = matches!(
                        arena.decl(did),
                        Some(
                            Decl::Bind { local: true, .. }
                                | Decl::Function { local: true, .. }
                                | Decl::Method { local: true, .. }
                                | Decl::TypeAlias { local: true, .. }
                                | Decl::Struct { local: true, .. }
                        )
                    );
                    if is_loc
                        && let Some(sp) = arena.stmt_span(stmt).or_else(|| arena.decl_span(did))
                    {
                        let s = sp.start.as_usize();
                        if src.get(s..s + 5) == Some("local")
                            && bytes.get(s + 5).is_some_and(u8::is_ascii_whitespace)
                        {
                            let mut e = s + 5;
                            while bytes.get(e).is_some_and(u8::is_ascii_whitespace) {
                                e += 1;
                            }
                            edits.push((s, e, String::new()));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    edits.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
    let mut out = String::with_capacity(src.len() + 64);
    let mut cur = 0;
    for (s, e, rep) in edits {
        if s < cur {
            continue;
        }
        out.push_str(&src[cur..s]);
        out.push_str(&rep);
        cur = e;
    }
    out.push_str(&src[cur..]);
    out
}

pub fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want, "[{tag}] unexpected result");
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    let dir = temp_dir(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(dir.0.join("aot_bin")))?;
    audit_elf_strict(tag, &fs::read(&built.binary.path)?)
}

// --- Pure-Rust Strict RFC-8259 JSON Parser ---

#[derive(Debug, PartialEq)]
pub enum JsonVal {
    Bool(bool),
    Int(i64),
    Str(String),
    Obj(Vec<(String, JsonVal)>),
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn ws(&mut self) {
        while self.pos < self.src.len()
            && matches!(self.src[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }

    fn str(&mut self) -> Result<String, Box<dyn Error>> {
        if self.src.get(self.pos) != Some(&b'"') {
            return Err("expected '\"'".into());
        }
        self.pos += 1;
        let mut out = String::new();
        while let Some(&b) = self.src.get(self.pos) {
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                let esc = *self.src.get(self.pos).ok_or("eof esc")?;
                self.pos += 1;
                let ch = match esc {
                    b'"' | b'\\' | b'/' => char::from(esc),
                    b'b' => '\u{0008}',
                    b'f' => '\u{000C}',
                    b'n' => '\n',
                    b'r' => '\r',
                    b't' => '\t',
                    b'u' => {
                        let hx = std::str::from_utf8(
                            self.src.get(self.pos..self.pos + 4).ok_or("short \\u")?,
                        )?;
                        self.pos += 4;
                        char::from_u32(u32::from_str_radix(hx, 16)?).ok_or("bad \\u")?
                    }
                    _ => return Err("illegal JSON escape".into()),
                };
                out.push(ch);
            } else if b < 0x20 {
                return Err("unescaped ctrl".into());
            } else {
                out.push(char::from(b));
            }
        }
        Err("unterminated string".into())
    }

    fn obj(&mut self) -> Result<JsonVal, Box<dyn Error>> {
        self.pos += 1;
        let mut obj = Vec::new();
        loop {
            self.ws();
            if self.src.get(self.pos) == Some(&b'}') && obj.is_empty() {
                self.pos += 1;
                break;
            }
            let k = self.str()?;
            self.ws();
            if self.src.get(self.pos) != Some(&b':') {
                return Err("expected ':'".into());
            }
            self.pos += 1;
            obj.push((k, self.val()?));
            self.ws();
            match self.src.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err("bad JSON object".into()),
            }
        }
        Ok(JsonVal::Obj(obj))
    }

    fn val(&mut self) -> Result<JsonVal, Box<dyn Error>> {
        self.ws();
        match self.src.get(self.pos) {
            Some(&b'"') => Ok(JsonVal::Str(self.str()?)),
            Some(&b'{') => self.obj(),
            Some(&b't') if self.src[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(JsonVal::Bool(true))
            }
            Some(&b'f') if self.src[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(JsonVal::Bool(false))
            }
            Some(b) if *b == b'-' || b.is_ascii_digit() => {
                let s = self.pos;
                self.pos += usize::from(self.src[self.pos] == b'-');
                while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                Ok(JsonVal::Int(
                    std::str::from_utf8(&self.src[s..self.pos])?.parse()?,
                ))
            }
            _ => Err("bad JSON token".into()),
        }
    }
}

pub fn parse_json(text: &str) -> Result<JsonVal, Box<dyn Error>> {
    let mut p = JsonParser {
        src: text.as_bytes(),
        pos: 0,
    };
    let v = p.val()?;
    p.ws();
    if p.pos != p.src.len() {
        return Err("trailing JSON".into());
    }
    Ok(v)
}

pub fn parse_canon_str_json(canon: &str) -> Result<JsonVal, Box<dyn Error>> {
    let JsonVal::Str(body) = parse_json(canon.strip_prefix("str:").ok_or("missing str:")?)? else {
        return Err("expected string literal".into());
    };
    parse_json(&body)
}

pub fn jfield<'a>(obj: &'a JsonVal, key: &str) -> Result<&'a JsonVal, Box<dyn Error>> {
    let JsonVal::Obj(fs) = obj else {
        return Err(format!("not JSON object for `{key}`").into());
    };
    fs.iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v)
        .ok_or_else(|| format!("missing JSON field `{key}`").into())
}

// --- Live Parallel Tree & Parity Ledger Scanner ---

pub struct FullTreeSnapshot {
    pub crate_count: usize,
    pub rust_files: usize,
    pub zed_files: usize,
    pub libzed_files: usize,
    pub corpus_count: usize,
    pub rust_digest: Digest,
    pub zed_digest: Digest,
}

pub fn scan_full_parallel_tree() -> Result<FullTreeSnapshot, Box<dyn Error>> {
    let root = repo_root();
    let lz = libzed_root();
    let mut crates = Vec::new();
    for e in fs::read_dir(root.join("crates"))? {
        let p = e?.path();
        if p.is_dir()
            && p.join("src").is_dir()
            && let Some(nm) = p.file_name().and_then(|s| s.to_str())
        {
            crates.push(nm.to_owned());
        }
    }
    crates.sort();
    assert_eq!(crates.len(), 22, "expected 22 workspace crates");
    let mut rust_paths = Vec::new();
    for c in &crates {
        walk_ext(
            &root.join("crates").join(c).join("src"),
            &root,
            "rs",
            &mut rust_paths,
        )?;
    }
    let mut hr = Hasher::new(Domain::Module);
    for rel in &rust_paths {
        hr.write_str(rel);
        hr.write_bytes(&fs::read(root.join(rel))?);
    }
    let mut zed_paths = Vec::new();
    walk_ext(&root.join("zed"), &root, "zed", &mut zed_paths)?;
    let mut lz_paths = Vec::new();
    walk_ext(&lz.join("src"), &lz, "zed", &mut lz_paths)?;
    let mut hz = Hasher::new(Domain::Module);
    for rel in &zed_paths {
        hz.write_str(rel);
        hz.write_bytes(&fs::read(root.join(rel))?);
    }
    for rel in &lz_paths {
        hz.write_str(rel);
        hz.write_bytes(&fs::read(lz.join(rel))?);
    }
    let corpus = load_corpus(&root.join("zed/corpus"))?;
    assert_eq!(corpus.entries.len(), EXPECTED_CORPUS_COUNT);
    Ok(FullTreeSnapshot {
        crate_count: crates.len(),
        rust_files: rust_paths.len(),
        zed_files: zed_paths.len(),
        libzed_files: lz_paths.len(),
        corpus_count: corpus.entries.len(),
        rust_digest: hr.finish(),
        zed_digest: hz.finish(),
    })
}

pub fn verify_ledger_zero_gap_manifest() -> Result<usize, Box<dyn Error>> {
    let root = repo_root();
    let lz = libzed_root();
    let md = fs::read_to_string(root.join("docs/post_bootstrap_parity_ledger.md"))?;
    let mut in_sec5 = false;
    let mut manifest_paths = BTreeSet::new();
    let mut target_files = BTreeSet::new();
    for line in md.lines() {
        let t = line.trim();
        if t.starts_with("## 5. Exhaustive Mechanical") {
            in_sec5 = true;
            continue;
        }
        if in_sec5 && t.starts_with("## ") {
            break;
        }
        if !in_sec5 || !t.starts_with("| `") {
            continue;
        }
        let cols: Vec<&str> = t.trim_matches('|').split('|').map(str::trim).collect();
        if cols.len() < 6 {
            continue;
        }
        let p = cols[1].trim_matches('`').to_owned();
        assert!(manifest_paths.insert(p), "duplicate Section 5 path");
        for tok in cols[4]
            .split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '/' | '_' | '-' | '.')))
        {
            if tok.ends_with(".zed") && (tok.starts_with("zed/") || tok.starts_with("libzed/")) {
                let _ = target_files.insert(tok.to_owned());
            }
        }
    }
    let mut disk_rs = BTreeSet::new();
    for e in fs::read_dir(root.join("crates"))? {
        let p = e?.path();
        if p.is_dir() && p.join("src").is_dir() {
            let mut found = Vec::new();
            walk_ext(&p.join("src"), &root, "rs", &mut found)?;
            disk_rs.extend(found);
        }
    }
    let unaccounted: Vec<&String> = disk_rs.difference(&manifest_paths).collect();
    let phantom: Vec<&String> = manifest_paths.difference(&disk_rs).collect();
    assert!(
        unaccounted.is_empty(),
        "unaccounted Rust files: {unaccounted:?}"
    );
    assert!(phantom.is_empty(), "phantom ledger files: {phantom:?}");
    for zp in &target_files {
        let full = match zp.strip_prefix("libzed/") {
            Some(rest) => lz.join(rest),
            None => root.join(zp),
        };
        assert!(full.is_file(), "ledger target missing on disk: {zp}");
    }
    Ok(manifest_paths.len())
}

pub fn verify_one_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let src = read_rel(rel)?;
    assert!(src.lines().count() <= 500, "{rel} exceeds 500 LOC");
    let f1 = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
    let f2 = format_source_with_mode(rel, &f1.formatted, SyntaxMode::DotAssign)?;
    assert_eq!(f1.formatted, f2.formatted, "non-idempotent format: {rel}");
    let (mut i1, mut i2) = (Interner::new(), Interner::new());
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, SyntaxMode::DotAssign);
    let p2 = parse_module_with_mode(FileId(1), &f1.formatted, &mut i2, SyntaxMode::DotAssign);
    assert!(p1.errors.is_empty() && p2.errors.is_empty());
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &i1,
        &p1.top_decls,
        &p2.arena,
        &i2,
        &p2.top_decls,
        SyntaxMode::DotAssign,
    )?;
    let mut ci = Interner::new();
    let (pc, rc, tc) =
        check_module_source_with_config(FileId(0), &src, &mut ci, CheckConfig::DOT_ASSIGN);
    assert!(
        pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty(),
        "check failed on {rel}: {:?} {:?} {:?}",
        pc.errors,
        rc.errors,
        tc.diags
    );
    Ok(src)
}
