//! Shared helpers, strict RFC-8259 JSON parser, 256-bit digest codec,
//! standalone `< 1 MB` stripped-ELF auditor, live filesystem layout snapshotter,
//! and 8-domain `libzed` workspace generator for `r9_post_extract_reverify`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_hash::Hasher;
use zed_resolve::parse_manifest;
use zed_span::FileId;

pub type Res<T> = Result<T, Box<dyn Error>>;
pub type TestRes = Res<()>;

pub const BASELINE_17_LOC: usize = 10_301;
pub const MIN_REDUCTION_PCT: f64 = 45.0;
pub const LIBZED_8_DOMAINS: [&str; 8] = [
    "core", "math", "algo", "text", "sys", "proto", "codec", "vfs",
];

pub const BASELINE_17_FILES: &str = "zed/compiler/span.zed zed/compiler/ds.zed zed/compiler/num.zed zed/compiler/diag.zed zed/compiler/intern.zed zed/compiler/hash.zed zed/compiler/syntax.zed zed/compiler/kernel.zed zed/compiler/domains.zed zed/compiler/zir.zed zed/compiler/types.zed zed/compiler/resolve.zed zed/compiler/check.zed zed/compiler/stage.zed zed/compiler/opt.zed zed/compiler/verify.zed zed/compiler/clif_shim.zed";

pub const ALL_24_COMPILER_FILES: &str = "zed/compiler/span.zed zed/compiler/ds.zed zed/compiler/num.zed zed/compiler/diag.zed zed/compiler/intern.zed zed/compiler/hash.zed zed/compiler/syntax.zed zed/compiler/kernel.zed zed/compiler/domains.zed zed/compiler/zir.zed zed/compiler/types.zed zed/compiler/resolve.zed zed/compiler/check.zed zed/compiler/stage.zed zed/compiler/opt.zed zed/compiler/verify.zed zed/compiler/clif_shim.zed zed/compiler/driver.zed zed/compiler/driver/pins.zed zed/compiler/driver/cost.zed zed/compiler/driver/graph.zed zed/compiler/driver/dag.zed zed/compiler/zedc.zed zed/compiler/zedc/args.zed";

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(label: &str) -> Res<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r9_pev_{label}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn read_rel(rel: &str) -> Res<String> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

/// Discovers the external `libzed` package root (`ZED_LIBZED_DIR` or ancestor sibling `libzed/`).
pub fn libzed_root() -> Res<PathBuf> {
    if let Some(raw) = std::env::var_os("ZED_LIBZED_DIR")
        && !raw.is_empty()
    {
        let cand = PathBuf::from(raw);
        if cand.join("zed.manifest").is_file() {
            return Ok(fs::canonicalize(&cand).unwrap_or(cand));
        }
    }
    let mut cur = fs::canonicalize(repo_root()).unwrap_or_else(|_| repo_root());
    loop {
        let sib = cur.join("libzed");
        if sib.join("zed.manifest").is_file() {
            return Ok(fs::canonicalize(&sib).unwrap_or(sib));
        }
        if !cur.pop() {
            return Err(
                "external libzed root not found beside workspace or via ZED_LIBZED_DIR".into(),
            );
        }
    }
}

pub fn blake3_domain_hex(domain: &str, data: &[u8]) -> String {
    let mut h = Hasher::with_domain(domain);
    h.write_bytes(data);
    h.finish().to_hex()
}

pub fn hex_to_4xi64(hex64: &str) -> Res<[i64; 4]> {
    if hex64.len() != 64 {
        return Err(format!("expected 64-char hex, got {}", hex64.len()).into());
    }
    let mut raw = [0u8; 32];
    for (i, slot) in raw.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex64[i * 2..i * 2 + 2], 16)?;
    }
    let limb = |o: usize| {
        i64::from_le_bytes([
            raw[o],
            raw[o + 1],
            raw[o + 2],
            raw[o + 3],
            raw[o + 4],
            raw[o + 5],
            raw[o + 6],
            raw[o + 7],
        ])
    };
    Ok([limb(0), limb(8), limb(16), limb(24)])
}

pub fn zed_i64(v: i64) -> String {
    if v == i64::MIN {
        "(-9223372036854775807 - 1)".to_owned()
    } else {
        v.to_string()
    }
}

pub fn zed_dig_lit(hex64: &str) -> Res<String> {
    let d = hex_to_4xi64(hex64)?;
    Ok(format!(
        "PevDigest256(d0: {}, d1: {}, d2: {}, d3: {})",
        zed_i64(d[0]),
        zed_i64(d[1]),
        zed_i64(d[2]),
        zed_i64(d[3]),
    ))
}

pub fn audit_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} >= 1 MB",
        audit.total_bytes
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] non-zero debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] host rpath found"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|e| e.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(&bad.to_ascii_lowercase()),
                "[{tag}] disallowed symbol `{sym}` matched `{bad}`"
            );
        }
    }
    let tmp_prefix = b"zed_r9_pev_";
    assert!(
        !elf_bytes.windows(tmp_prefix.len()).any(|w| w == tmp_prefix),
        "[{tag}] build tempdir prefix leaked into standalone ELF"
    );
    if let Ok(lz) = libzed_root() {
        let lz_path = lz.to_string_lossy().into_owned();
        if !lz_path.is_empty() {
            assert!(
                !elf_bytes
                    .windows(lz_path.len())
                    .any(|w| w == lz_path.as_bytes()),
                "[{tag}] external libzed host path leaked into standalone ELF"
            );
        }
    }
    Ok(())
}

pub fn dot_assign_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

pub fn assert_4way_with_mode(tag: &str, src: &str, want: &str, mode: SyntaxMode) -> Res<usize> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want, "[{tag}] unexpected result");
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    let dir = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(dir.path().join("aot_bin")))?;
    let elf = fs::read(&built.binary.path)?;
    audit_elf_strict(tag, &elf)?;
    Ok(elf.len())
}

// --- Pure-Rust Strict RFC-8259 JSON Parser ---

#[derive(Debug, PartialEq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.src.len()
            && matches!(self.src[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }

    fn parse_str(&mut self) -> Res<String> {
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
                let esc = *self.src.get(self.pos).ok_or("truncated escape")?;
                self.pos += 1;
                match esc {
                    b'"' | b'\\' | b'/' => out.push(esc as char),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    _ => return Err(format!("unexpected escape \\{}", esc as char).into()),
                }
            } else {
                out.push(b as char);
            }
        }
        Err("unterminated string".into())
    }

    fn parse_int(&mut self) -> Res<i64> {
        let start = self.pos;
        if self.src.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        Ok(std::str::from_utf8(&self.src[start..self.pos])?.parse::<i64>()?)
    }

    fn parse_val(&mut self) -> Res<JsonVal> {
        self.skip_ws();
        match *self.src.get(self.pos).ok_or("unexpected EOF")? {
            b'"' => Ok(JsonVal::Str(self.parse_str()?)),
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b't' if self.src[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(JsonVal::Bool(true))
            }
            b'f' if self.src[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(JsonVal::Bool(false))
            }
            b'n' if self.src[self.pos..].starts_with(b"null") => {
                self.pos += 4;
                Ok(JsonVal::Null)
            }
            b'-' | b'0'..=b'9' => Ok(JsonVal::Int(self.parse_int()?)),
            b => Err(format!("unexpected byte {b}").into()),
        }
    }

    fn parse_arr(&mut self) -> Res<JsonVal> {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.src.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.src.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err("expected ',' or ']'".into()),
            }
        }
    }

    fn parse_obj(&mut self) -> Res<JsonVal> {
        self.pos += 1;
        let mut entries = Vec::new();
        self.skip_ws();
        if self.src.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            if self.src.get(self.pos) != Some(&b':') {
                return Err("expected ':'".into());
            }
            self.pos += 1;
            let val = self.parse_val()?;
            entries.push((key, val));
            self.skip_ws();
            match self.src.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                _ => return Err("expected ',' or '}'".into()),
            }
        }
    }
}

pub fn parse_strict_json(text: &str) -> Res<JsonVal> {
    let mut p = JsonParser {
        src: text.as_bytes(),
        pos: 0,
    };
    let val = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.src.len() {
        return Err("trailing JSON tokens".into());
    }
    Ok(val)
}

pub fn parse_canon_stdout_json(stdout_trimmed: &str) -> Res<JsonVal> {
    let raw = stdout_trimmed
        .strip_prefix("str:")
        .ok_or("expected canonical `str:` prefix")?;
    let JsonVal::Str(inner) = parse_strict_json(raw)? else {
        return Err("expected outer JSON string".into());
    };
    parse_strict_json(&inner)
}

pub fn jfield<'a>(obj: &'a JsonVal, key: &str) -> Res<&'a JsonVal> {
    let JsonVal::Obj(entries) = obj else {
        return Err("expected JSON object".into());
    };
    entries
        .iter()
        .find_map(|(k, v)| (k == key).then_some(v))
        .ok_or_else(|| format!("missing field `{key}`").into())
}

// --- Live Disk Layout Snapshot ---

pub struct LayoutSnapshot {
    pub rebound_17_loc: usize,
    pub flat_libzed_files: usize,
    pub domain_counts: [usize; 8],
    pub libzed_total_files: usize,
    pub compiler_tree_hex: String,
    pub libzed_tree_hex: String,
}

pub fn scan_layout_snapshot() -> Res<LayoutSnapshot> {
    let root = repo_root();
    let mut rebound_17_loc = 0usize;
    for rel in BASELINE_17_FILES.split_whitespace() {
        rebound_17_loc += fs::read_to_string(root.join(rel))?.lines().count();
    }
    let mut ch = Hasher::with_domain("pev_comp_tree");
    for rel in ALL_24_COMPILER_FILES.split_whitespace() {
        let src = fs::read_to_string(root.join(rel))?;
        assert!(src.lines().count() <= 500, "{rel} exceeds 500 LOC");
        ch.write_bytes(rel.as_bytes());
        ch.write_bytes(src.as_bytes());
    }
    let parsed_man = parse_manifest(FileId(0), &read_rel("zed/compiler/zed.manifest")?)
        .map_err(|errs| format!("manifest parse failed: {errs:?}"))?;
    assert!(
        parsed_man.grants.is_empty(),
        "zed/compiler/zed.manifest must retain PortCaps = []"
    );

    let lz_src = libzed_root()?.join("src");
    let mut flat_libzed_files = 0usize;
    for entry in fs::read_dir(&lz_src)? {
        let p = entry?.path();
        if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("zed") {
            flat_libzed_files += 1;
        }
    }
    let mut domain_counts = [0usize; 8];
    let mut lh = Hasher::with_domain("pev_libzed_tree");
    for (i, dom) in LIBZED_8_DOMAINS.iter().enumerate() {
        let ddir = lz_src.join(dom);
        assert!(ddir.is_dir(), "missing libzed domain `{dom}`");
        let mut files: Vec<PathBuf> = fs::read_dir(&ddir)?
            .filter_map(|e| e.ok().map(|x| x.path()))
            .filter(|p| p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("zed"))
            .collect();
        files.sort();
        assert!(!files.is_empty(), "empty libzed domain `{dom}`");
        domain_counts[i] = files.len();
        for f in files {
            let nm = f.file_name().and_then(|s| s.to_str()).unwrap_or("");
            lh.write_bytes(format!("{dom}/{nm}").as_bytes());
            lh.write_bytes(&fs::read(&f)?);
        }
    }
    let libzed_total_files = domain_counts.iter().sum();
    Ok(LayoutSnapshot {
        rebound_17_loc,
        flat_libzed_files,
        domain_counts,
        libzed_total_files,
        compiler_tree_hex: ch.finish().to_hex(),
        libzed_tree_hex: lh.finish().to_hex(),
    })
}

/// Stages an external 8-domain `libzed` package (`core`, `math`, `algo`, `text`, `sys`, `proto`,
/// `codec`, `vfs`) plus a sibling `app/subpkg/` consumer compiled live by `stage2` under
/// `env_clear() + PATH=/nonexistent`. Returns `(entry_path, combined_host_oracle_src, expected)`.
pub fn stage_8domain_libzed_workspace(root: &Path) -> Res<(PathBuf, String, i64)> {
    let manifest = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n";
    let lz = root.join("libzed");
    let app = root.join("app");
    let sub = app.join("subpkg");
    fs::create_dir_all(&lz)?;
    fs::create_dir_all(&sub)?;
    fs::write(lz.join("zed.manifest"), manifest)?;
    fs::write(app.join("zed.manifest"), manifest)?;

    let mods: [(&str, &str, &str); 8] = [
        ("core", "id", "core_tag(x: int) -> int = x * 2 + 1;\n"),
        (
            "math",
            "ops",
            "import src.core.id.{core_tag};\nmath_mix(a: int, b: int) -> int = core_tag(a) + b * 3;\n",
        ),
        (
            "algo",
            "rank",
            "algo_step(n: int) -> int = (n * (n + 1)) div 2;\n",
        ),
        (
            "text",
            "scan",
            "text_ascii(c: int) -> int = if c is int[65..=90] then c + 32 else c;\n",
        ),
        ("sys", "flag", "sys_mask(v: int) -> int = bitAnd(v, 255);\n"),
        (
            "proto",
            "wire",
            "proto_hdr(kind: int, len: int) -> int = shl(kind, 8) + len;\n",
        ),
        (
            "codec",
            "b64",
            "codec_pad(n: int) -> int = ((n + 2) div 3) * 4;\n",
        ),
        (
            "vfs",
            "node",
            "vfs_ino(a: int, b: int) -> int = a * 17 + b;\n",
        ),
    ];
    for (dom, nm, src) in mods {
        let ddir = lz.join("src").join(dom);
        fs::create_dir_all(&ddir)?;
        fs::write(ddir.join(format!("{nm}.zed")), src)?;
    }
    fs::write(
        sub.join("calc.zed"),
        "import libzed.math.ops.{math_mix};\n\
         import libzed.algo.rank.{algo_step};\n\
         sub_score(x: int) -> int = math_mix(x, 4) + algo_step(x);\n",
    )?;
    let entry = app.join("main.zed");
    fs::write(
        &entry,
        "import libzed.core.id.{core_tag};\n\
         import libzed.math.ops.{math_mix};\n\
         import libzed.algo.rank.{algo_step};\n\
         import libzed.text.scan.{text_ascii};\n\
         import libzed.sys.flag.{sys_mask};\n\
         import libzed.proto.wire.{proto_hdr};\n\
         import libzed.codec.b64.{codec_pad};\n\
         import libzed.vfs.node.{vfs_ino};\n\
         import subpkg.calc.{sub_score};\n\
         main() -> int = core_tag(5) + math_mix(3, 2) + algo_step(6) + text_ascii(65) + sys_mask(300) + proto_hdr(2, 11) + codec_pad(10) + vfs_ino(4, 9) + sub_score(7);\n",
    )?;
    let host_combined = "core_tag(x: int) -> int = x * 2 + 1;\n\
        math_mix(a: int, b: int) -> int = core_tag(a) + b * 3;\n\
        algo_step(n: int) -> int = (n * (n + 1)) div 2;\n\
        text_ascii(c: int) -> int = if c is int[65..=90] then c + 32 else c;\n\
        sys_mask(v: int) -> int = bitAnd(v, 255);\n\
        proto_hdr(kind: int, len: int) -> int = shl(kind, 8) + len;\n\
        codec_pad(n: int) -> int = ((n + 2) div 3) * 4;\n\
        vfs_ino(a: int, b: int) -> int = a * 17 + b;\n\
        sub_score(x: int) -> int = math_mix(x, 4) + algo_step(x);\n\
        main() -> int = core_tag(5) + math_mix(3, 2) + algo_step(6) + text_ascii(65) + sys_mask(300) + proto_hdr(2, 11) + codec_pad(10) + vfs_ino(4, 9) + sub_score(7);\n"
        .to_owned();
    // 11 + 13 + 21 + 97 + 44 + 523 + 16 + 77 + 55 = 857
    Ok((entry, host_combined, 857))
}

/// Builds 64 distinct multi-function real DotAssign Zed programs compiled by BOTH Rust `zedc`
/// and native self-compiled `stage2` for `1c -> 16c` parallel scaling benchmarks.
pub fn build_64_scaling_progs() -> Vec<(String, String, bool)> {
    (0..64i64)
        .map(|i| {
            let k = i / 8;
            let (src, needs_rt) = match i % 8 {
                0 => (
                    format!(
                        "fact_{i}(n: int) -> int = if n <= 1 then 1 else n * fact_{i}(n - 1);\n\
                         main() -> int = fact_{i}({});\n",
                        4 + (k % 6)
                    ),
                    false,
                ),
                1 => (
                    format!(
                        "fib_{i}(n: int) -> int = if n <= 1 then n else fib_{i}(n - 1) + fib_{i}(n - 2);\n\
                         main() -> int = fib_{i}({});\n",
                        6 + (k % 5)
                    ),
                    false,
                ),
                2 => (
                    format!(
                        "gcd_{i}(a: int, b: int) -> int = if b <= 0 then a else gcd_{i}(b, a mod b);\n\
                         main() -> int = gcd_{i}({}, {});\n",
                        42 + i * 7,
                        18 + k * 5
                    ),
                    false,
                ),
                3 => (
                    format!(
                        "tri_{i}(n: int, acc: int) -> int = if n <= 0 then acc else tri_{i}(n - 1, acc + n * n);\n\
                         main() -> int = tri_{i}({}, 0);\n",
                        6 + k
                    ),
                    false,
                ),
                4 => (
                    format!(
                        "struct Box_{i} {{ a: int, b: int }}\n\
                         step_{i}(x: Box_{i}) -> Box_{i} = x with {{ a = x.a + {}, b = x.b * 2 }};\n\
                         main() -> int {{ p = step_{i}(Box_{i}(a: 3, b: 5)); p.a + p.b }}\n",
                        i + 1
                    ),
                    false,
                ),
                5 => (
                    format!(
                        "sum_a_{i}(xs: [int]) -> int = loop j {{ initial .acc = 0; while j < xs.len; acc' = acc + (xs[j] else #outOfBounds -> 0); }}.acc;\n\
                         main() -> int {{ xs = for x in 1..={} {{ x * 2 + {} }}; sum_a_{i}(xs) }}\n",
                        6 + (k % 5),
                        k + 1
                    ),
                    true,
                ),
                6 => (
                    format!(
                        "eval_f_{i}(x: f64) -> f64 = (x * 2.5 + 1.5) / 0.5;\n\
                         main() -> int {{ int(eval_f_{i}(f64({}))) else #notFinite -> -1 }}\n",
                        2 + (k % 7)
                    ),
                    false,
                ),
                _ => (
                    format!(
                        "rng_{i}(x: int) -> int = if x is int[0..=5, 10..=15] then x * 7 + {} else x + 1;\n\
                         main() -> int = rng_{i}({}) + rng_{i}(12);\n",
                        k + 2,
                        k % 8
                    ),
                    false,
                ),
            };
            (format!("pev_u{i:02}.zed"), src, needs_rt)
        })
        .collect()
}
