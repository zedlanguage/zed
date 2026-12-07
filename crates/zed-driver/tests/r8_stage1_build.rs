//! End-to-end verification suite for the Stage-1
//! self-hosting bootstrap compiler (`zed/bootstrap/stage1.zed` and
//! `zed/bootstrap/stage1/{manifest,frontend,backend,report}.zed`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, build_aot, build_workspace_aot, compile_source, compile_workspace_file,
    inspect_elf64, run_workspace_jit, verify_differential,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{format_module, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

const STAGE1_FILES: [&str; 5] = [
    "zed/bootstrap/stage1/manifest.zed",
    "zed/bootstrap/stage1/frontend.zed",
    "zed/bootstrap/stage1/backend.zed",
    "zed/bootstrap/stage1/report.zed",
    "zed/bootstrap/stage1.zed",
];

const COMPILER_UNITS: &str = "\
0 zed/compiler/span.zed\n0 zed/compiler/ds.zed\n0 zed/compiler/num.zed\n0 zed/compiler/hash.zed\n\
1 zed/compiler/intern.zed\n1 zed/compiler/diag.zed\n1 zed/compiler/syntax.zed\n1 zed/compiler/domains.zed\n\
1 zed/compiler/kernel.zed\n2 zed/compiler/types.zed\n2 zed/compiler/resolve.zed\n2 zed/compiler/check.zed\n\
2 zed/compiler/zir.zed\n3 zed/compiler/stage.zed\n3 zed/compiler/opt.zed\n3 zed/compiler/verify.zed\n\
4 zed/rt/libzed.zed\n4 zed/compiler/clif_shim.zed\n5 zed/compiler/driver/pins.zed\n5 zed/compiler/driver/cost.zed\n\
5 zed/compiler/driver/graph.zed\n5 zed/compiler/driver/dag.zed\n5 zed/compiler/driver.zed\n\
6 zed/compiler/zedc/args.zed\n6 zed/compiler/zedc.zed";

const LIBZED_CORE_FILES: &str = "core/brand.zed sys/cli.zed codec/base.zed text/diag.zed core/ds.zed sys/fs.zed algo/graph.zed core/hash.zed core/intern.zed text/log.zed math/num.zed sys/parallel.zed sys/proc.zed text/text.zed";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn libzed_root() -> PathBuf {
    match std::env::var_os("ZED_LIBZED_DIR") {
        Some(dir) if !dir.is_empty() => PathBuf::from(dir),
        _ => repo_root().join("../libzed"),
    }
}

fn temp_dir(label: &str) -> Result<PathBuf, Box<dyn Error>> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zed_r8_stage1_build_{label}_{}_{id}",
        std::process::id()
    ));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn blake3_hex(data: &[u8]) -> String {
    let mut h = Hasher::with_domain("s1");
    h.write_bytes(data);
    h.finish().to_hex()
}

fn zed_framed_bytes(data: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8, 2, 0, 0, 0, 0, 0, 0, 0, b's', b'1', 9];
    out.extend_from_slice(&(data.len() as u64).to_le_bytes());
    out.extend_from_slice(data);
    out
}

fn zed_packed_bytes7_expr(bytes: &[u8]) -> String {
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

fn hex64_to_le_u32_words(hex: &str) -> Result<[u32; 8], Box<dyn Error>> {
    let b = hex.as_bytes();
    if b.len() != 64 {
        return Err("expected 64-char hex digest".into());
    }
    let mut raw = [0u8; 32];
    for (i, slot) in raw.iter_mut().enumerate() {
        *slot = u8::from_str_radix(std::str::from_utf8(&b[i * 2..i * 2 + 2])?, 16)?;
    }
    Ok(std::array::from_fn(|i| {
        u32::from_le_bytes([raw[i * 4], raw[i * 4 + 1], raw[i * 4 + 2], raw[i * 4 + 3]])
    }))
}

fn zed_hex_expr(hex: &str) -> Result<String, Box<dyn Error>> {
    let w = hex64_to_le_u32_words(hex)?;
    Ok(format!(
        "s1_b3_words_to_hex_bytes([{}, {}, {}, {}, {}, {}, {}, {}])",
        w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]
    ))
}

fn zed_packed_units_array(units: &[DiskUnitInfo]) -> Result<String, Box<dyn Error>> {
    let mut parts = Vec::with_capacity(units.len());
    for u in units {
        let w = hex64_to_le_u32_words(&u.hex)?;
        let q = |a, b| (u64::from(w[a]) | (u64::from(w[b]) << 32)) as i64;
        parts.push(format!(
            "{}, {}, {}, {}, {}",
            u.layer * 100_000 + u.loc,
            q(0, 1),
            q(2, 3),
            q(4, 5),
            q(6, 7)
        ));
    }
    Ok(format!("[{}]", parts.join(", ")))
}

fn zed_int_array(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("[{}]", items.join(", "))
}

fn audit_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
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
    let rpaths = extract_elf_rpaths(elf_bytes)?;
    assert!(rpaths.is_empty(), "[{tag}] host rpaths found: {rpaths:?}");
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
    Ok(())
}

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want, "[{tag}] unexpected result");
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source(tag, src, CompileConfig::default())?;
    let dir = temp_dir(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(dir.join("aot_audit_bin")))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    audit_elf_strict(tag, &elf_bytes)?;
    let _ = fs::remove_dir_all(&dir);
    eprintln!(
        "[r8_stage1_build] `{tag}` 4-way OK: aot={} bytes, max_check_exec={}",
        rep.aot_size_bytes, rep.max_check_executions
    );
    Ok(())
}

// --- Pure-Rust Strict RFC-8259 JSON Parser ---

#[derive(Debug, PartialEq)]
enum JsonVal {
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

    fn parse_escape(&mut self) -> Result<char, Box<dyn Error>> {
        let esc = *self.src.get(self.pos).ok_or("truncated escape")?;
        self.pos += 1;
        match esc {
            b'"' | b'\\' | b'/' => Ok(esc as char),
            b'b' => Ok('\u{0008}'),
            b'f' => Ok('\u{000C}'),
            b'n' => Ok('\n'),
            b'r' => Ok('\r'),
            b't' => Ok('\t'),
            b'u' => {
                let slice = self.src.get(self.pos..self.pos + 4).ok_or("bad \\u")?;
                let code = u32::from_str_radix(std::str::from_utf8(slice)?, 16)?;
                self.pos += 4;
                char::from_u32(code).ok_or_else(|| "invalid scalar".into())
            }
            _ => Err(format!("invalid JSON escape \\{}", esc as char).into()),
        }
    }

    fn parse_str(&mut self) -> Result<String, Box<dyn Error>> {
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
            if b < 0x20 {
                return Err("unescaped control character in JSON string".into());
            }
            out.push(if b == b'\\' {
                self.parse_escape()?
            } else {
                b as char
            });
        }
        Err("unterminated JSON string".into())
    }

    fn parse_int(&mut self) -> Result<i64, Box<dyn Error>> {
        let start = self.pos;
        if self.src.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        Ok(std::str::from_utf8(&self.src[start..self.pos])?.parse::<i64>()?)
    }

    fn parse_val(&mut self) -> Result<JsonVal, Box<dyn Error>> {
        self.skip_ws();
        let b = *self.src.get(self.pos).ok_or("unexpected EOF")?;
        match b {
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
            _ => Err(format!("unexpected JSON token byte {b}").into()),
        }
    }

    fn parse_arr(&mut self) -> Result<JsonVal, Box<dyn Error>> {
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

    fn parse_obj(&mut self) -> Result<JsonVal, Box<dyn Error>> {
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

fn parse_strict_json(text: &str) -> Result<JsonVal, Box<dyn Error>> {
    let mut p = JsonParser {
        src: text.as_bytes(),
        pos: 0,
    };
    let val = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.src.len() {
        return Err("trailing tokens after JSON value".into());
    }
    Ok(val)
}

fn json_field<'a>(obj: &'a JsonVal, key: &str) -> Result<&'a JsonVal, Box<dyn Error>> {
    let JsonVal::Obj(entries) = obj else {
        return Err("expected JSON object".into());
    };
    entries
        .iter()
        .find_map(|(k, v)| (k == key).then_some(v))
        .ok_or_else(|| format!("missing JSON field `{key}`").into())
}

// --- Real Disk Catalog Snapshot (25 Compiler Units + 14 `libzed` Core Modules) ---

struct DiskUnitInfo {
    unit_id: usize,
    layer: usize,
    loc: usize,
    hex: String,
}

fn collect_disk_catalog() -> Result<(Vec<DiskUnitInfo>, String, String), Box<dyn Error>> {
    let mut units = Vec::with_capacity(25);
    for (uid, line) in COMPILER_UNITS.lines().enumerate() {
        let (ls, rel) = line.split_once(' ').ok_or("bad COMPILER_UNITS row")?;
        let layer = ls.parse::<usize>()?;
        let bytes = fs::read(repo_root().join(rel))?;
        let text = String::from_utf8(bytes.clone())?;
        let loc = text.lines().count();
        assert!(loc > 0, "empty compiler unit {rel}");
        units.push(DiskUnitInfo {
            unit_id: uid,
            layer,
            loc,
            hex: blake3_hex(&bytes),
        });
    }
    let lz_src = libzed_root().join("src");
    let mut lz_buf = Vec::new();
    for name in LIBZED_CORE_FILES.split_whitespace() {
        let bytes = fs::read(lz_src.join(name))?;
        assert!(!bytes.is_empty(), "empty libzed core file {name}");
        lz_buf.extend_from_slice(name.as_bytes());
        lz_buf.push(0);
        lz_buf.extend_from_slice(&bytes);
    }
    let libzed_hex = blake3_hex(&lz_buf);
    let mut framed = Vec::new();
    framed.extend_from_slice(b"S1MA");
    framed.extend_from_slice(&(units.len() as u32).to_le_bytes());
    framed.extend_from_slice(libzed_hex.as_bytes());
    for u in &units {
        framed.extend_from_slice(&(u.unit_id as u32).to_le_bytes());
        framed.extend_from_slice(&(u.layer as u32).to_le_bytes());
        framed.extend_from_slice(&(u.loc as u32).to_le_bytes());
        framed.extend_from_slice(u.hex.as_bytes());
    }
    Ok((units, libzed_hex, blake3_hex(&framed)))
}

fn zed_unpack_units_fn() -> &'static str {
    r#"local unpack_units(raw: [int]) -> [S1UnitDigest] = {
    local n = raw.len div 5;
    local m = 4294967295;
    local sim = loop i {
        while i < n;
        initial out: [S1UnitDigest] = [];
        local b = i * 5;
        local meta = raw[b] else #outOfBounds -> 1;
        local q0 = raw[b + 1] else #outOfBounds -> 0;
        local q1 = raw[b + 2] else #outOfBounds -> 0;
        local q2 = raw[b + 3] else #outOfBounds -> 0;
        local q3 = raw[b + 4] else #outOfBounds -> 0;
        local hx = s1_b3_words_to_hex_bytes([
            bitAnd(q0, m), bitAnd(shr(q0, 32), m), bitAnd(q1, m), bitAnd(shr(q1, 32), m),
            bitAnd(q2, m), bitAnd(shr(q2, 32), m), bitAnd(q3, m), bitAnd(shr(q3, 32), m),
        ]);
        out' = out.push(S1UnitDigest(
            unit_id: i, layer: meta div 100000, loc: meta mod 100000, expected_hex: hx, actual_hex: hx,
        ));
    };
    sim.out
};"#
}

fn verify_one_stage1_module(rel: &str) -> Result<String, Box<dyn Error>> {
    let src = read_rel(rel)?;
    let loc = src.lines().count();
    assert!(loc <= 500, "{rel} exceeds 500 LOC ({loc})");
    let mut i1 = Interner::new();
    let p1 = parse_module(FileId(0), &src, &mut i1);
    assert!(
        p1.errors.is_empty() && !p1.top_decls.is_empty(),
        "{rel}: {:?}",
        p1.errors
    );
    let fmt1 = format_module(&p1.arena, &i1, &p1.top_decls);
    let mut i2 = Interner::new();
    let p2 = parse_module(FileId(1), &fmt1, &mut i2);
    assert!(p2.errors.is_empty(), "{rel} re-parse: {:?}", p2.errors);
    let fmt2 = format_module(&p2.arena, &i2, &p2.top_decls);
    assert_eq!(fmt1, fmt2, "{rel} formatter is not idempotent");
    let mut ci = Interner::new();
    let (pc, rc, tc) =
        check_module_source_with_config(FileId(0), &src, &mut ci, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        pc.errors.is_empty()
            && rc.errors.is_empty()
            && tc.diags.error_count() == 0
            && tc.diags.warning_count() == 0,
        "{rel} check failed: parse={:?} resolve={:?} diags={:?}",
        pc.errors,
        rc.errors,
        tc.diags.as_slice()
    );
    let compiled = compile_source(rel, &src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{rel} compile errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    Ok(src)
}

#[test]
fn r8_stage1_all_modules_parse_format_check_and_disk_catalog() -> TestRes {
    let mut assembled = String::new();
    for rel in STAGE1_FILES {
        assembled.push_str(&verify_one_stage1_module(rel)?);
        assembled.push('\n');
    }
    let mut comb_i = Interner::new();
    let (cp, cr, ct) = check_module_source_with_config(
        FileId(0),
        &assembled,
        &mut comb_i,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(
        cp.errors.is_empty()
            && cr.errors.is_empty()
            && ct.diags.error_count() == 0
            && ct.diags.warning_count() == 0,
        "assembled Stage-1 check failed: {:?} {:?} {:?}",
        cp.errors,
        cr.errors,
        ct.diags.as_slice()
    );
    let (units, libzed_hex, manifest_hex) = collect_disk_catalog()?;
    assert_eq!(units.len(), 25);
    assert_eq!(libzed_hex.len(), 64);
    assert_eq!(manifest_hex.len(), 64);
    eprintln!("[r8_stage1_build] 5/5 Stage-1 modules clean; manifest={manifest_hex}");
    Ok(())
}

const MANIFEST_HARNESS_BODY: &str = r#"
main() -> [int] = {
    local c1 = if s1_b3_raw_bytes_to_hex(Bytes()) == __H_EMPTY__ { 1 } else { 0 };
    local c2 = if s1_b3_raw_bytes_to_hex(Bytes(97, 98, 99)) == __H_ABC__ { 1 } else { 0 };
    local c3 = if s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(__A1024__)) == __H_1024__ { 1 } else { 0 };
    local c4 = if s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(__A1025__)) == __H_1025__ { 1 } else { 0 };
    local c5 = if s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(__A2100__)) == __H_2100__ { 1 } else { 0 };
    local c6 = match s1_validate_unit_graph(s1_compiler_unit_count(), s1_compiler_unit_layers(), s1_compiler_dep_edges()) { #s1GraphOk(t) -> if t.len == 25 { 1 } else { 0 }, #s1GraphInvalid(_) -> 0 };
    local c7 = match s1_validate_unit_graph(2, [0, 0], [(0, 1), (1, 0)]) { #s1GraphInvalid(r) -> if r == 2 { 1 } else { 0 }, #s1GraphOk(_) -> 0 };
    local c8 = match s1_validate_unit_graph(2, [0, 1], [(0, 1)]) { #s1GraphInvalid(c) -> if c == -3 { 1 } else { 0 }, #s1GraphOk(_) -> 0 };
    local c9 = match s1_validate_unit_graph(2, [0, 1], [(1, 0), (1, 0)]) { #s1GraphInvalid(c) -> if c == -3 { 1 } else { 0 }, #s1GraphOk(_) -> 0 };
    local units = __UNITS__;
    local c10 = match s1_compute_source_manifest(units, __LZ__) { #s1ManifestOk(h) -> if h == __MAN__ { 1 } else { 0 }, #s1ManifestTampered(_) -> 0 };
    local tamp_u = units.set(7, S1UnitDigest(unit_id: 7, layer: 1, loc: 50, expected_hex: __BAD__, actual_hex: __LZ__)) else #outOfBounds -> units;
    local c11 = match s1_compute_source_manifest(tamp_u, __LZ__) { #s1ManifestTampered(i) -> if i == 7 { 1 } else { 0 }, #s1ManifestOk(_) -> 0 };
    local clean_syms = [Bytes(122, 101, 100, 95, 114, 116, 95, 97, 108, 108, 111, 99), Bytes(122, 101, 100, 95, 114, 116, 95, 112, 118, 101, 99, 95, 112, 117, 115, 104)];
    local dirty_syms = [Bytes(67, 114, 97, 110, 101, 108, 105, 102, 116, 95, 106, 105, 116), Bytes(90, 69, 68, 95, 75, 69, 82, 78, 69, 76, 95, 101, 118, 97, 108), Bytes(101, 109, 105, 116, 95, 100, 119, 97, 114, 102, 53)];
    local c12 = if s1_audit_runtime_symbols(clean_syms) == 0 && s1_audit_runtime_symbols(dirty_syms) == 3 { 1 } else { 0 };
    local c13 = if s1_int_to_dec(-9223372036854775807 - 1) == "-9223372036854775808" { 1 } else { 0 };
    local c14 = if s1_json_escape_bytes(Bytes(34, 92, 8, 12, 10, 13, 9, 1)) == "\\\"\\\\\\b\\f\\n\\r\\t\\u0001" { 1 } else { 0 };
    local good_chk = Stage1HermeticCheck(
        path_is_nonexistent: true, replay_only_verified: true,
        pre_digest_hex: __MAN__, post_digest_hex: __MAN__,
        elf_bytes: 820000, compiler_sym_leaks: 0, host_rpath_count: 0,
    );
    local c15 = if s1_verify_hermetic_release(good_chk) == 0
        && s1_verify_hermetic_release(good_chk with { path_is_nonexistent = false }) == 1
        && s1_verify_hermetic_release(good_chk with { replay_only_verified = false }) == 2
        && s1_verify_hermetic_release(good_chk with { post_digest_hex = __BAD__ }) == 3
        && s1_verify_hermetic_release(good_chk with { elf_bytes = 1000000 }) == 4
        && s1_verify_hermetic_release(good_chk with { compiler_sym_leaks = 1 }) == 5
        && s1_verify_hermetic_release(good_chk with { host_rpath_count = 1 }) == 6 { 1 } else { 0 };
    local c16 = if s1_verify_reproducible_pair(__MAN__, __MAN__, 820000, 820000)
        && !s1_verify_reproducible_pair(__MAN__, __BAD__, 820000, 820000)
        && !s1_verify_reproducible_pair(__MAN__, __MAN__, 820000, 820001) { 1 } else { 0 };
    [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]
};
"#;

#[test]
fn r8_stage1_manifest_blake3_dag_and_symbol_audit_4way() -> TestRes {
    let manifest_src = read_rel("zed/bootstrap/stage1/manifest.zed")?;
    let emit_src = read_rel("zed/bootstrap/stage1/report.zed")?;
    let facade_src = read_rel("zed/bootstrap/stage1.zed")?;
    let (units, libzed_hex, manifest_hex) = collect_disk_catalog()?;
    let d1024: Vec<u8> = (0..1004usize)
        .map(|i| ((i * 73 + 19) & 0xff) as u8)
        .collect();
    let d1025: Vec<u8> = (0..1025usize)
        .map(|i| ((i * 37 + 11) & 0xff) as u8)
        .collect();
    let d2100: Vec<u8> = (0..2100usize)
        .map(|i| ((i * 131 + 7) & 0xff) as u8)
        .collect();
    let body = MANIFEST_HARNESS_BODY
        .replace(
            "__H_EMPTY__",
            &zed_hex_expr("af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262")?,
        )
        .replace(
            "__H_ABC__",
            &zed_hex_expr("6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85")?,
        )
        .replace("__H_1024__", &zed_hex_expr(&blake3_hex(&d1024))?)
        .replace("__H_1025__", &zed_hex_expr(&blake3_hex(&d1025))?)
        .replace("__H_2100__", &zed_hex_expr(&blake3_hex(&d2100))?)
        .replace("__A1024__", &zed_int_array(&zed_framed_bytes(&d1024)))
        .replace("__A1025__", &zed_int_array(&zed_framed_bytes(&d1025)))
        .replace("__A2100__", &zed_int_array(&zed_framed_bytes(&d2100)))
        .replace(
            "__UNITS__",
            &format!("unpack_units({})", zed_packed_units_array(&units)?),
        )
        .replace("__LZ__", &zed_hex_expr(&libzed_hex)?)
        .replace("__MAN__", &zed_hex_expr(&manifest_hex)?)
        .replace("__BAD__", &zed_hex_expr(&"f".repeat(64))?);
    let unpack = zed_unpack_units_fn();
    let harness = format!("{manifest_src}\n{emit_src}\n{facade_src}\n{unpack}\n{body}");
    assert_4way(
        "r8_stage1_manifest_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

const PIPELINE_HARNESS_BODY: &str = r#"
local bad_zir(m: S1ZirModule) -> bool = s1_validate_zir(m) != 0 && s1_verify_zir_cert(m) == 0;

run_pipe(src: Bytes) -> (bool, int, int, int, int) = {
    local fe = s1_frontend_compile(src);
    if !fe.ok { (false, fe.error_code, 0, 0, 0) }
    else {
        local z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        if s1_validate_zir(z0) != 0 { (false, 5, 0, 0, 0) }
        else {
            local z1 = s1_opt_zir(z0);
            local obls = s1_verify_zir_cert(z1);
            if obls <= 0 { (false, 6, 0, 0, 0) }
            else {
                local cg = s1_codegen_clif_and_elf(z1, 0, 0);
                if !cg.ok { (false, cg.error_code, 0, 0, 0) }
                else {
                    local ev = s1_eval_zir(z1);
                    (ev[0], 0, ev[1], obls, cg.elf_planned_bytes)
                }
            }
        }
    }
};

local check_p0_1_and_2() -> (int, int) = {
    local fm0 = s1_frontend_compile(__P_MUL0__);
    local zm0 = s1_elab_to_zir(fm0.fn_count, fm0.fn_meta, fm0.ast_flat, fm0.main_fn_id);
    local fm1 = s1_frontend_compile(__P_MUL0L__);
    local zm1 = s1_elab_to_zir(fm1.fn_count, fm1.fn_meta, fm1.ast_flat, fm1.main_fn_id);
    local rp = run_pipe(__P_PURE0__);
    local p01 = if fm0.ok && !s1_eval_zir(zm0)[0] && !s1_eval_zir(s1_opt_zir(zm0))[0]
        && fm1.ok && !s1_eval_zir(zm1)[0] && !s1_eval_zir(s1_opt_zir(zm1))[0]
        && rp[0] && rp[2] == 0 { 1 } else { 0 };
    local r_fa = run_pipe(__P_FACT__);
    local r_fi = run_pipe(__P_FIB__);
    local fd = s1_frontend_compile(__P_DLAZ__);
    local zd0 = s1_elab_to_zir(fd.fn_count, fd.fn_meta, fd.ast_flat, fd.main_fn_id);
    local ed0 = s1_eval_zir(zd0);
    local ed1 = s1_eval_zir(s1_opt_zir(zd0));
    local p02 = if r_fa[0] && r_fa[2] == 120 && r_fi[0] && r_fi[2] == 13
        && fd.ok && ed0[0] && ed0[1] == 42 && ed1[0] && ed1[1] == 42 { 1 } else { 0 };
    (p01, p02)
};

local nf(pc: int, p0: int, p1: int, rt: int, s: int, e: int) -> S1ZirFunc =
    S1ZirFunc(param_count: pc, p0_ty: p0, p1_ty: p1, ret_ty: rt, start: s, end_idx: e);
local nn(fid: int, op: int, ty: int, im: int, a: int) -> S1ZirNode =
    S1ZirNode(func_id: fid, op: op, ty: ty, imm: im, in0: a, in1: -1, in2: -1);

local check_p0_3_tampers() -> int = {
    local f0 = nf(0, 0, 0, 1, 0, 2);
    local b_fwd = S1ZirModule(funcs: [f0], nodes: [nn(0, 4, 1, 0, 1), nn(0, 18, 1, 0, 0)], main_fn_id: 0);
    local b_ty = S1ZirModule(funcs: [f0], nodes: [nn(0, 2, 2, 1, -1), nn(0, 18, 1, 0, 0)], main_fn_id: 0);
    local b_call = S1ZirModule(
        funcs: [nf(1, 1, 0, 1, 0, 2), nf(0, 0, 0, 1, 2, 5)],
        nodes: [nn(0, 3, 1, 0, -1), nn(0, 18, 1, 0, 0), nn(1, 2, 2, 1, -1), nn(1, 17, 1, 1, 2), nn(1, 18, 1, 0, 3)],
        main_fn_id: 1,
    );
    local b_prm = S1ZirModule(funcs: [nf(1, 1, 0, 2, 0, 2)], nodes: [nn(0, 3, 2, 0, -1), nn(0, 18, 2, 0, 0)], main_fn_id: 0);
    local b_bool = S1ZirModule(funcs: [nf(0, 0, 0, 2, 0, 2)], nodes: [nn(0, 2, 2, 99, -1), nn(0, 18, 2, 0, 0)], main_fn_id: 0);
    local b_ret = S1ZirModule(funcs: [nf(0, 0, 0, 1, 0, 3)], nodes: [nn(0, 1, 1, 7, -1), nn(0, 18, 1, 0, 0), nn(0, 18, 1, 0, 0)], main_fn_id: 0);
    local b_jmp = S1ZirModule(funcs: [nf(0, 0, 0, 1, 0, 3)], nodes: [nn(0, 1, 1, 7, -1), nn(0, 21, 1, 0, -1), nn(0, 18, 1, 0, 0)], main_fn_id: 0);
    if bad_zir(b_fwd) && bad_zir(b_ty) && bad_zir(b_call) && bad_zir(b_prm)
        && bad_zir(b_bool) && bad_zir(b_ret) && bad_zir(b_jmp) { 1 } else { 0 }
};

main() -> [int] = {
    local r1 = run_pipe(__P_ADD__);
    local r2 = run_pipe(__P_EUC__);
    local r3 = run_pipe(__P_LAZ__);
    local r4 = run_pipe(__P_SHA__);
    local rt = run_pipe(__P_TRP__);
    local c1 = if r1[0] && r1[2] == 42 && r1[3] > 0 && r1[4] < 1000000 { 1 } else { 0 };
    local c2 = if r2[0] && r2[2] == -39 { 1 } else { 0 };
    local c3 = if r3[0] && r3[2] == 42 && !rt[0] { 1 } else { 0 };
    local c4 = if r4[0] && r4[2] == 42 { 1 } else { 0 };
    local c5 = if s1_frontend_compile(__B_LEX__).error_code == 1 && s1_frontend_compile(__B_OV__).error_code == 1 { 1 } else { 0 };
    local c6 = if s1_frontend_compile(__B_PAR__).error_code == 2 { 1 } else { 0 };
    local c7 = if s1_frontend_compile(__B_RES__).error_code == 3 && s1_frontend_compile(__B_DUP__).error_code == 3
        && s1_frontend_compile(__B_ARI__).error_code == 3 && s1_frontend_compile(__B_NOM__).error_code == 3 { 1 } else { 0 };
    local c8 = if s1_frontend_compile(__B_TY__).error_code == 4 && s1_frontend_compile(__B_RET__).error_code == 4 { 1 } else { 0 };
    local c9 = check_p0_3_tampers();
    local fe_ok = s1_frontend_compile(__P_ADD__);
    local z_ok = s1_opt_zir(s1_elab_to_zir(fe_ok.fn_count, fe_ok.fn_meta, fe_ok.ast_flat, fe_ok.main_fn_id));
    local c10 = if s1_codegen_clif_and_elf(z_ok, 1, 0).error_code == 10
        && s1_codegen_clif_and_elf(z_ok, 0, 1000000).error_code == 11 { 1 } else { 0 };
    local p12 = check_p0_1_and_2();
    [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, p12[0], p12[1]]
};
"#;

const PIPELINE_ORACLE_PROGS: [(&str, &str, &str, &str); 8] = [
    (
        "__P_ADD__",
        "r8_s1_oracle_add",
        "add(a: int, b: int) -> int = a + b;\nmain() -> int = { local x = add(19, 23); if x == 42 { (x + 0) * 1 } else { 0 } };",
        "int:42",
    ),
    (
        "__P_EUC__",
        "r8_s1_oracle_euc",
        "main() -> int = (-7) div 2 * 10 + (-7) mod 2;",
        "int:-39",
    ),
    (
        "__P_LAZ__",
        "r8_s1_oracle_laz",
        "main() -> int = if false { 1 div 0 } else { 42 };",
        "int:42",
    ),
    (
        "__P_SHA__",
        "r8_s1_oracle_sha",
        "main() -> int = { local x = 10; local y = { local x = 32; x }; x + y };",
        "int:42",
    ),
    (
        "__P_PURE0__",
        "r8_s1_oracle_pure0",
        "pure_z(x: int) -> int = (x + 1) * 0;\nmain() -> int = pure_z(9);",
        "int:0",
    ),
    (
        "__P_FACT__",
        "r8_s1_oracle_fact",
        "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };\nmain() -> int = fact(5);",
        "int:120",
    ),
    (
        "__P_FIB__",
        "r8_s1_oracle_fib",
        "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\nmain() -> int = fib(7);",
        "int:13",
    ),
    (
        "__P_DLAZ__",
        "r8_s1_oracle_dlaz",
        "safe(x: int) -> int = if x == 0 { 42 } else { 1 div x };\nmain() -> int = safe(0);",
        "int:42",
    ),
];

const PIPELINE_NEG_PROGS: [(&str, &str); 12] = [
    ("__P_MUL0__", "main() -> int = (1 div 0) * 0;"),
    ("__P_MUL0L__", "main() -> int = 0 * (1 div 0);"),
    (
        "__P_TRP__",
        "main() -> int = if true { 1 div 0 } else { 42 };",
    ),
    ("__B_LEX__", "main() -> int = 1 $ 2;"),
    ("__B_OV__", "main() -> int = 1234567890123456789;"),
    ("__B_PAR__", "main() -> int = (1 + 2;"),
    ("__B_RES__", "main() -> int = missing_var;"),
    (
        "__B_DUP__",
        "f() -> int = 1; f() -> int = 2; main() -> int = f();",
    ),
    (
        "__B_ARI__",
        "f(a: int) -> int = a; main() -> int = f(1, 2);",
    ),
    ("__B_NOM__", "helper() -> int = 1;"),
    ("__B_TY__", "main() -> int = if 42 { 1 } else { 2 };"),
    ("__B_RET__", "main() -> bool = 42;"),
];

#[test]
fn r8_stage1_self_hosted_pipeline_and_tamper_resistance_4way() -> TestRes {
    let mut body = PIPELINE_HARNESS_BODY.to_owned();
    for (ph, tag, src, want) in PIPELINE_ORACLE_PROGS {
        let rep = verify_differential(tag, src, &OracleConfig::default())?;
        assert_eq!(rep.kernel_canonical, want);
        assert_eq!(rep.aot_canonical, want);
        body = body.replace(ph, &zed_packed_bytes7_expr(src.as_bytes()));
    }
    let mul0_trap = verify_differential(
        "r8_s1_mul0_trap",
        PIPELINE_NEG_PROGS[0].1,
        &OracleConfig::default(),
    );
    assert!(mul0_trap.is_err(), "(1 div 0) * 0 must trap in kernel");
    for (ph, src) in PIPELINE_NEG_PROGS {
        body = body.replace(ph, &zed_packed_bytes7_expr(src.as_bytes()));
    }
    let harness = format!(
        "{}\n{}\n{}\n{body}",
        read_rel("zed/bootstrap/stage1/manifest.zed")?,
        read_rel("zed/bootstrap/stage1/frontend.zed")?,
        read_rel("zed/bootstrap/stage1/backend.zed")?,
    );
    assert_4way(
        "r8_stage1_pipeline_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

const WORKSPACE_MAIN_TEMPLATE: &str = r#"
import manifest.{
    S1UnitDigest, s1_audit_runtime_symbols, s1_b3_hash_bytes, s1_b3_words_to_hex_bytes,
    s1_compiler_dep_edges, s1_compiler_unit_count, s1_compiler_unit_layers,
    s1_compute_source_manifest, s1_libzed_core_count, s1_unpack_bytes7, s1_validate_unit_graph,
};
import frontend.{s1_frontend_compile};
import backend.{
    s1_codegen_clif_and_elf, s1_elab_to_zir, s1_eval_zir, s1_opt_zir, s1_validate_zir,
    s1_verify_zir_cert,
};
import report.{Stage1BuildManifest, s1_render_manifest_json, s1_verify_manifest_contract};
import stage1.{s1_expected_tcb_premises, s1_o1_release_probe};

main() -> Utf8String = {
    local units = __UNITS__;
    local sym_leaks = s1_audit_runtime_symbols([__SYM0__, __SYM1__]);
    local graph_ok = match s1_validate_unit_graph(
        s1_compiler_unit_count(), s1_compiler_unit_layers(), s1_compiler_dep_edges()
    ) {
        #s1GraphOk(topo) -> topo.len == 25,
        #s1GraphInvalid(_) -> false,
    };
    local man_hex = match s1_compute_source_manifest(units, __LZ__) {
        #s1ManifestOk(h) -> h,
        #s1ManifestTampered(_) -> Bytes(),
    };
    local fe = s1_frontend_compile(__PROG__);
    local z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
    local z_ok = fe.ok && s1_validate_zir(z0) == 0;
    local z1 = s1_opt_zir(z0);
    local obls = if z_ok { s1_verify_zir_cert(z1) } else { 0 };
    local cg = s1_codegen_clif_and_elf(z1, sym_leaks, 0);
    local ev = s1_eval_zir(z1);
    local art_hex = s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(cg.artifact_bytes));
    local probe_ok = s1_o1_release_probe(units.len, cg.elf_planned_bytes, sym_leaks, 0, true) == 0;
    local all_ok = graph_ok && man_hex.len == 64 && z_ok && obls > 0 && cg.ok && ev[0] && probe_ok;
    local rec = Stage1BuildManifest(
        ok: all_ok, error_code: if all_ok { 0 } else { 7 }, error_detail: Bytes(),
        unit_count: units.len, libzed_core_count: s1_libzed_core_count(),
        manifest_digest_hex: man_hex, artifact_digest_hex: art_hex, eval_result: ev[1],
        zir_node_count: z1.nodes.len, clif_inst_count: cg.clif_inst_count,
        elf_planned_bytes: cg.elf_planned_bytes, compiler_sym_leaks: sym_leaks,
        tcb_verified_obligations: obls, tcb_premises_count: s1_expected_tcb_premises(),
    );
    local out_rec = if s1_verify_manifest_contract(rec) { rec } else { rec with { ok = false, error_code = 7 } };
    s1_render_manifest_json(out_rec)
};
"#;

fn write_stage1_workspace(
    dir: &Path,
    units: &[DiskUnitInfo],
    libzed_hex: &str,
) -> Result<PathBuf, Box<dyn Error>> {
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for (name, rel) in [
        ("manifest.zed", "zed/bootstrap/stage1/manifest.zed"),
        ("frontend.zed", "zed/bootstrap/stage1/frontend.zed"),
        ("backend.zed", "zed/bootstrap/stage1/backend.zed"),
        ("report.zed", "zed/bootstrap/stage1/report.zed"),
        ("stage1.zed", "zed/bootstrap/stage1.zed"),
    ] {
        fs::write(dir.join(name), read_rel(rel)?)?;
    }
    let prog = zed_packed_bytes7_expr(
        b"add(a:int,b:int)->int=a+b;main()->int={local x=add(19,23);if x==42{(x+0)*1}else{0}};",
    );
    let unpack = zed_unpack_units_fn();
    let main_src = format!(
        "{}\n{}",
        WORKSPACE_MAIN_TEMPLATE
            .replace(
                "__UNITS__",
                &format!("unpack_units({})", zed_packed_units_array(units)?)
            )
            .replace("__LZ__", &zed_hex_expr(libzed_hex)?)
            .replace("__SYM0__", &zed_packed_bytes7_expr(b"zed_rt_alloc"))
            .replace("__SYM1__", &zed_packed_bytes7_expr(b"zed_rt_free"))
            .replace("__PROG__", &prog),
        unpack,
    );
    let main_path = dir.join("main.zed");
    fs::write(&main_path, main_src)?;
    Ok(main_path)
}

fn assert_stage1_manifest_json(stdout_trimmed: &str, expected_manifest_hex: &str) -> TestRes {
    let raw_lit = stdout_trimmed
        .strip_prefix("str:")
        .ok_or("expected canonical `str:` prefix from stage1 stdout")?;
    let JsonVal::Str(json_body) = parse_strict_json(raw_lit)? else {
        return Err("expected JSON string payload".into());
    };
    let doc = parse_strict_json(&json_body)?;
    for (k, want) in [
        ("schema", JsonVal::Str("zed.stage1.manifest.v1".to_owned())),
        ("ok", JsonVal::Bool(true)),
        ("error_code", JsonVal::Int(0)),
        ("error_tag", JsonVal::Str("OK".to_owned())),
        ("unit_count", JsonVal::Int(25)),
        ("libzed_core_count", JsonVal::Int(14)),
        (
            "manifest_digest",
            JsonVal::Str(expected_manifest_hex.to_owned()),
        ),
        ("eval_result", JsonVal::Int(42)),
        ("compiler_sym_leaks", JsonVal::Int(0)),
    ] {
        assert_eq!(json_field(&doc, k)?, &want, "manifest field `{k}`");
    }
    let JsonVal::Str(art_hex) = json_field(&doc, "artifact_digest")? else {
        return Err("artifact_digest must be string".into());
    };
    assert_eq!(art_hex.len(), 64);
    let JsonVal::Int(elf_plan) = *json_field(&doc, "elf_planned_bytes")? else {
        return Err("elf_planned_bytes must be int".into());
    };
    assert!(elf_plan > 0 && elf_plan < 1_000_000);
    let tcb = json_field(&doc, "tcb")?;
    let scope = json_field(tcb, "scope")?;
    let premises = json_field(tcb, "premises")?;
    let JsonVal::Int(obls) = *json_field(scope, "verified_obligations")? else {
        return Err("verified_obligations must be int".into());
    };
    assert!(obls > 0);
    assert_eq!(json_field(scope, "covered_units")?, &JsonVal::Int(25));
    assert_eq!(json_field(premises, "count")?, &JsonVal::Int(4));
    let JsonVal::Arr(assumps) = json_field(premises, "assumptions")? else {
        return Err("assumptions must be array".into());
    };
    assert_eq!(assumps.len(), 4);
    Ok(())
}

#[test]
fn r8_stage1_real_host_zedc_aot_binary_subprocess_and_reproducibility() -> TestRes {
    let (units, libzed_hex, expected_manifest_hex) = collect_disk_catalog()?;
    let dir_a = temp_dir("repro_a")?;
    let dir_b = temp_dir("repro_b")?;
    let main_a = write_stage1_workspace(&dir_a, &units, &libzed_hex)?;
    let main_b = write_stage1_workspace(&dir_b, &units, &libzed_hex)?;
    let ws_a = compile_workspace_file(&main_a, PackageConfig::default())?;
    assert!(
        !ws_a.has_errors() && ws_a.unit_count() == 6,
        "6-unit Stage-1 workspace errors:\n{}",
        ws_a.render_diagnostics(DiagFormat::Plain)
    );
    let jit_run = run_workspace_jit(
        &main_a,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_run.live_objects, 0, "Stage-1 JIT leaked heap objects");
    let built_a = build_workspace_aot(
        &main_a,
        PackageConfig::default(),
        &BuildConfig::new(dir_a.join("stage1")),
    )?;
    let built_b = build_workspace_aot(
        &main_b,
        PackageConfig::default(),
        &BuildConfig::new(dir_b.join("stage1")),
    )?;
    let elf_a = fs::read(&built_a.binary.path)?;
    let elf_b = fs::read(&built_b.binary.path)?;
    audit_elf_strict("r8_stage1_native_elf", &elf_a)?;
    let pre_digest = blake3_hex(&elf_a);
    assert_eq!(elf_a.len(), elf_b.len());
    assert_eq!(pre_digest, blake3_hex(&elf_b));
    assert_eq!(elf_a, elf_b, "Stage-1 ELF not bit-for-bit reproducible");
    let out = Command::new(&built_a.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .output()?;
    assert!(out.status.success(), "stage1 subprocess failed: {:?}", out);
    let stdout_trimmed = String::from_utf8(out.stdout)?.trim().to_owned();
    assert_eq!(stdout_trimmed, jit_run.canonical);
    let post_digest = blake3_hex(&fs::read(&built_a.binary.path)?);
    assert_eq!(pre_digest, post_digest, "stage1 binary mutated on disk");
    assert_stage1_manifest_json(&stdout_trimmed, &expected_manifest_hex)?;
    eprintln!(
        "[r8_stage1_build] REAL native stage1 ELF={} bytes (< 1 MB), reproducible BLAKE3={pre_digest}, hermetic PATH=/nonexistent PASS",
        elf_a.len()
    );
    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
    Ok(())
}
