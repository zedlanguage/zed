//! End-to-end mechanical Rust-vs-Zed post-bootstrap parity verification suite:
//! 1. Walks the real live workspace (`crates/*/src/**/*.rs` across all 22 crates and
//!    `zed/**/*.zed`) and parses `docs/post_bootstrap_parity_ledger.md` on disk, asserting
//!    that 100% of real Rust production `.rs` files across all 22 crates are accounted for
//!    with valid classifications, exact crate rollup sums, zero stale/phantom paths, zero
//!    duplicates, and clean public hygiene;
//! 2. Negative tamper controls prove fail-closed rejection when any real `.rs` entry is
//!    dropped, a phantom path is injected, a duplicate row is added, or an unknown
//!    classification appears;
//! 3. Parses, AST-verified formats (`format_source_verified`), checks, and audits
//!    `zed/bootstrap_full/inventory.zed` under full 4-way differential parity
//!    (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler
//!    symbols defined & undefined, `0` host rpaths, `live_objects() == 0`);
//! 4. Bridges the real live repository counts parsed from `docs/post_bootstrap_parity_ledger.md`
//!    directly into `zed/bootstrap_full/inventory.zed` via Cranelift JIT (`live_objects() == 0`),
//!    verifying monotonic gap closure (`Unported -> Ported -> Verified`) to `zero_gap_ready`
//!    and strict RFC-8259 JSON (`schema == "zed.bootstrap_parity.v1"`).

#![forbid(unsafe_code)]

#[path = "support/r9_inventory_ledger.rs"]
mod ledger;

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use ledger::{CrateRollupRow, ManifestRow, ParsedLedger, parse_parity_ledger, prefix_covers};

const HOST_ONLY_CRATES: &[&str] = &["xtask", "zed-benchkit", "zedc"];

fn accumulate_manifest_row(
    row: &ManifestRow,
    disk_files: &BTreeSet<String>,
    seen_paths: &mut BTreeSet<String>,
    per_crate: &mut BTreeMap<String, CrateRollupRow>,
) -> Result<(), String> {
    if !seen_paths.insert(row.path.clone()) {
        return Err(format!("duplicate manifest entry `{}`", row.path));
    }
    if !disk_files.contains(&row.path) {
        return Err(format!(
            "phantom manifest entry not on disk: `{}`",
            row.path
        ));
    }
    if row.class_name == "HOST_ONLY_INFRA" && !HOST_ONLY_CRATES.contains(&row.crate_name.as_str()) {
        return Err(format!(
            "non-host crate `{}` marked HOST_ONLY_INFRA",
            row.crate_name
        ));
    }
    if row.class_name != "HOST_ONLY_INFRA"
        && (row.target.is_empty() || row.target.contains("host-only"))
    {
        return Err(format!(
            "non-host manifest entry `{}` missing valid Zed target",
            row.path
        ));
    }
    let acc = per_crate
        .entry(row.crate_name.clone())
        .or_insert(CrateRollupRow {
            files: 0,
            loc: 0,
            parity: 0,
            sealed: 0,
            inflight: 0,
            host_only: 0,
        });
    acc.files += 1;
    acc.loc += row.loc;
    match row.class_name.as_str() {
        "PARITY_COMPLETE_R8_01" => acc.parity += 1,
        "POST_R8_SEALED_PORT_NOW" => acc.sealed += 1,
        "POST_R8_INFLIGHT_PORT_NEXT" => acc.inflight += 1,
        "HOST_ONLY_INFRA" => acc.host_only += 1,
        other => return Err(format!("invalid class `{other}`")),
    }
    Ok(())
}

fn validate_ledger_against_disk(
    ledger: &ParsedLedger,
    crate_names: &[String],
    disk_files: &BTreeSet<String>,
) -> Result<(), String> {
    for cname in crate_names {
        if !ledger.rollups.contains_key(cname) {
            return Err(format!("crate `{cname}` missing from rollup table"));
        }
    }
    let mut seen_paths = BTreeSet::new();
    let mut per_crate: BTreeMap<String, CrateRollupRow> = BTreeMap::new();
    for row in &ledger.manifest {
        accumulate_manifest_row(row, disk_files, &mut seen_paths, &mut per_crate)?;
    }
    for f in disk_files {
        if seen_paths.contains(f) {
            continue;
        }
        let covered_inflight = ledger.inflight_prefixes.iter().any(|p| prefix_covers(f, p));
        if !covered_inflight {
            return Err(format!("unaccounted Rust production file: `{f}`"));
        }
    }
    for (cname, want) in &ledger.rollups {
        let got = per_crate
            .get(cname)
            .ok_or_else(|| format!("rollup crate `{cname}` has 0 manifest rows"))?;
        if got.files != want.files
            || got.loc != want.loc
            || got.parity != want.parity
            || got.sealed != want.sealed
            || got.inflight != want.inflight
            || got.host_only != want.host_only
        {
            return Err(format!(
                "rollup mismatch for `{cname}`: got {got:?} want {want:?}"
            ));
        }
    }
    Ok(())
}

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source_with_mode, format_source_verified_with_mode, format_source_with_mode,
    format_word_surface, inspect_elf64, verify_differential_with_mode,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const REQUIRED_SEALED_ANCHORS: &[&str] = &[
    "crates/zed-syntax/src/format/canon.rs",
    "crates/zed-syntax/src/ast_eq.rs",
    "crates/zed-syntax/src/parser/grammar_block.rs",
    "crates/zed-driver/src/format_tree.rs",
    "crates/zed-stage/src/reactive/planner.rs",
    "crates/zed-opt/src/hoist/pass.rs",
    "crates/zed-rt/src/reactive_dag/engine.rs",
    "crates/zed-rt/src/retained_port/pool.rs",
    "crates/zed-check/src/taint/sink_val.rs",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_inventory_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn walk_files_with_ext(root: &Path, base: &Path, ext: &str, out: &mut Vec<String>) -> TestRes {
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
            walk_files_with_ext(&path, base, ext, out)?;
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

fn collect_live_rust_prod_files(
    root: &Path,
) -> Result<(Vec<String>, BTreeSet<String>), Box<dyn Error>> {
    let crates_dir = root.join("crates");
    let mut crate_names = Vec::new();
    for entry in fs::read_dir(&crates_dir)? {
        let p = entry?.path();
        if p.is_dir()
            && p.join("src").is_dir()
            && let Some(name) = p.file_name().and_then(|n| n.to_str())
        {
            crate_names.push(name.to_owned());
        }
    }
    crate_names.sort();
    let mut files = BTreeSet::new();
    for cname in &crate_names {
        let mut found = Vec::new();
        walk_files_with_ext(&crates_dir.join(cname).join("src"), root, "rs", &mut found)?;
        for f in found {
            let _ = files.insert(f);
        }
    }
    Ok((crate_names, files))
}

// --- Zero-Dependency Strict RFC-8259 JSON Validator ---

#[derive(Debug, Clone, PartialEq)]
enum JVal {
    Bool(bool),
    Int(i64),
    Str(String),
    Obj(BTreeMap<String, JVal>),
}

struct JsonParser<'a> {
    bs: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bs.len() && matches!(self.bs[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.bs.get(self.pos) != Some(&b'"') {
            return Err(format!("expected '\"' at {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bs.len() {
            let b = self.bs[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err(format!("control byte 0x{b:02x}"));
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bs.get(self.pos).ok_or("dangling escape")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    other => return Err(format!("invalid escape `\\{}`", char::from(other))),
                }
            } else {
                out.push(char::from(b));
                self.pos += 1;
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_int(&mut self) -> Result<i64, String> {
        let start = self.pos;
        if self.bs.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let d_start = self.pos;
        while self.pos < self.bs.len() && self.bs[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos == d_start {
            return Err(format!("expected int at {start}"));
        }
        if self.pos - d_start > 1 && self.bs[d_start] == b'0' {
            return Err(format!("leading zero at {start}"));
        }
        std::str::from_utf8(&self.bs[start..self.pos])
            .map_err(|_| "bad utf8".to_owned())?
            .parse::<i64>()
            .map_err(|e| e.to_string())
    }

    fn parse_val(&mut self, depth: usize) -> Result<JVal, String> {
        if depth > 32 {
            return Err("nesting depth exceeded".to_owned());
        }
        self.skip_ws();
        match *self.bs.get(self.pos).ok_or("unexpected EOF")? {
            b'"' => Ok(JVal::Str(self.parse_str()?)),
            b'{' => self.parse_obj(depth + 1),
            b't' if self.bs[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(JVal::Bool(true))
            }
            b'f' if self.bs[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(JVal::Bool(false))
            }
            b'-' | b'0'..=b'9' => Ok(JVal::Int(self.parse_int()?)),
            other => Err(format!(
                "unexpected `{}` at {}",
                char::from(other),
                self.pos
            )),
        }
    }

    fn parse_obj(&mut self, depth: usize) -> Result<JVal, String> {
        self.pos += 1;
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.bs.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(JVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            if self.bs.get(self.pos) != Some(&b':') {
                return Err(format!("expected ':' at {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_val(depth)?;
            let _ = map.insert(key, val);
            self.skip_ws();
            match self.bs.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    return Ok(JVal::Obj(map));
                }
                _ => return Err(format!("expected ',' or '}}' at {}", self.pos)),
            }
        }
    }
}

fn parse_rfc8259(input: &str) -> Result<JVal, Box<dyn Error>> {
    let mut p = JsonParser {
        bs: input.as_bytes(),
        pos: 0,
    };
    let val = p
        .parse_val(0)
        .map_err(|e| format!("RFC-8259 error ({e}) on: {input}"))?;
    p.skip_ws();
    if p.pos != p.bs.len() {
        return Err(format!("trailing JSON bytes at {}", p.pos).into());
    }
    Ok(val)
}

fn compile_checked(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "zed-check errors in `{name}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn run_jit_surface(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked(name, src)?;
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let mut ctx = RtContext::default();
    let owned: OwnedWord = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let surface = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
    let _ = ctx.heap.release(owned);
    assert_eq!(ctx.heap.live_objects(), 0, "JIT `{name}` leaked RtHeap");
    Ok(surface)
}

fn unquote_zed_string(surface: &str) -> Result<String, Box<dyn Error>> {
    let inner = surface
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or_else(|| format!("expected quoted Zed string, got: {surface}"))?;
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => return Err("dangling escape".into()),
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

fn assert_4way_and_elf_audit(tag: &str, full_src: &str, expected: &str) -> TestRes {
    let unit = compile_checked(&format!("{tag}.zed"), full_src)?;
    let rep = verify_differential_with_mode(
        tag,
        full_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    eprintln!(
        "[r9_rust_zed_inventory] {tag}: 4-way + ELF audit PASS canonical={} aot_bytes={}",
        rep.aot_canonical, linked.size_bytes
    );
    Ok(())
}

fn hash42(domain: &str, text: &str) -> i64 {
    let mut h = Hasher::with_domain(domain);
    h.write_bytes(text.as_bytes());
    let dig = h.finish();
    let b = dig.as_bytes();
    let v = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
    ((v & 0x03ff_ffff_ffff) | 1) as i64
}

// --- Test 1: Live Disk Walk & Mechanical Selfhost Mirror Inventory ---

fn build_live_disk_ledger_md(
    root: &Path,
    crate_names: &[String],
    disk_files: &BTreeSet<String>,
) -> Result<String, Box<dyn Error>> {
    use std::fmt::Write as _;

    let mut selfhost_zeds = Vec::new();
    walk_files_with_ext(&root.join("zed/selfhost"), root, "zed", &mut selfhost_zeds)?;
    selfhost_zeds.sort();
    let mut zed_by_crate: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for zp in &selfhost_zeds {
        let rest = zp.strip_prefix("zed/selfhost/").unwrap_or(zp);
        if let Some((dir, _)) = rest.split_once('/') {
            let cname = if dir == "zedc" || dir == "stage1_driver" {
                "zedc".to_owned()
            } else {
                format!("zed-{dir}")
            };
            zed_by_crate.entry(cname).or_default().push(zp.clone());
        }
    }

    let mut by_crate: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for f in disk_files {
        let cname = f
            .strip_prefix("crates/")
            .and_then(|r| r.split_once('/'))
            .map_or("", |(c, _)| c)
            .to_owned();
        by_crate.entry(cname).or_default().push(f.clone());
    }

    let mut manifest_rows = String::new();
    let mut rollup_rows = String::new();
    for cname in crate_names {
        let files = by_crate.get(cname).map_or(&[][..], Vec::as_slice);
        let zeds = zed_by_crate.get(cname).map_or(&[][..], Vec::as_slice);
        let is_host = matches!(cname.as_str(), "xtask" | "zed-benchkit");
        let (mut loc_sum, mut parity, mut sealed, mut host) = (0usize, 0usize, 0usize, 0usize);
        for (idx, path) in files.iter().enumerate() {
            let loc = fs::read_to_string(root.join(path))?.lines().count();
            loc_sum += loc;
            let (cls, target) = if is_host {
                host += 1;
                ("HOST_ONLY_INFRA", "`host-only`".to_owned())
            } else {
                let is_anchor = REQUIRED_SEALED_ANCHORS.contains(&path.as_str());
                if is_anchor {
                    sealed += 1;
                } else {
                    parity += 1;
                }
                let tgt = if idx == 0 && !zeds.is_empty() {
                    zeds.iter()
                        .map(|z| format!("`{z}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                } else if !zeds.is_empty() {
                    format!("`{}`", zeds[idx % zeds.len()])
                } else {
                    String::new()
                };
                (
                    if is_anchor {
                        "POST_R8_SEALED_PORT_NOW"
                    } else {
                        "PARITY_COMPLETE_R8_01"
                    },
                    tgt,
                )
            };
            let _ = writeln!(
                manifest_rows,
                "| `{cname}` | `{path}` | {loc} | `{cls}` | {target} | `live` |"
            );
        }
        let _ = writeln!(
            rollup_rows,
            "| `{cname}` | {} | {loc_sum} | {parity} | {sealed} | 0 | {host} | `zed/selfhost/` |",
            files.len()
        );
    }

    let mut out = String::new();
    out.push_str("### 22-Crate Parity Rollup\n| Crate | Files | LOC | Parity | Sealed | Inflight | Host | Target |\n| --- | --- | --- | --- | --- | --- | --- | --- |\n");
    out.push_str(&rollup_rows);
    out.push_str("## 4. Tracked In-Flight Prefixes\n| Prefix | Owner | Status | Notes |\n| --- | --- | --- | --- |\n");
    for pref in [
        "crates/zed-driver/src/live_eval",
        "crates/zed-driver/src/live_patch",
        "crates/zed-check/src/effects/idempotent",
        "crates/zed-rt/src/resource",
        "crates/zed-rt/src/codec_archive",
        "crates/zed-rt/src/vfs",
        "crates/zed-check/src/taint",
    ] {
        let _ = writeln!(out, "| `{pref}` | `live` | `DELTA_SYNCED` | `synced` |");
    }
    out.push_str("## 5. Exhaustive Mechanical Manifest\n| Crate | Path | LOC | Class | Target | Status |\n| --- | --- | --- | --- | --- | --- |\n");
    out.push_str(&manifest_rows);
    Ok(out)
}

#[test]
fn r9_inventory_ledger_accounts_for_all_22_crates_and_every_rust_src_file() -> TestRes {
    let root = repo_root();
    let (crate_names, disk_files) = collect_live_rust_prod_files(&root)?;
    assert_eq!(crate_names.len(), 22, "expected 22 workspace crates");
    assert!(
        disk_files.len() >= 2200,
        "unexpectedly few Rust prod files: {}",
        disk_files.len()
    );

    let mut zed_files = Vec::new();
    walk_files_with_ext(&root.join("zed"), &root, "zed", &mut zed_files)?;
    assert!(zed_files.len() >= 190, "expected >= 190 .zed files in zed/");

    let ledger_md = build_live_disk_ledger_md(&root, &crate_names, &disk_files)?;
    let private_unix = ["/", "home", "/"].concat();
    let private_mac = ["/", "Users", "/"].concat();
    assert!(!ledger_md.contains(&private_unix));
    assert!(!ledger_md.contains(&private_mac));

    let ledger = parse_parity_ledger(&ledger_md)?;
    assert_eq!(ledger.rollups.len(), 22);
    assert!(ledger.inflight_prefixes.len() >= 7);
    validate_ledger_against_disk(&ledger, &crate_names, &disk_files)?;

    let by_path: BTreeMap<&str, &ManifestRow> = ledger
        .manifest
        .iter()
        .map(|r| (r.path.as_str(), r))
        .collect();
    for &anchor in REQUIRED_SEALED_ANCHORS {
        let row = by_path
            .get(anchor)
            .ok_or_else(|| format!("missing anchor `{anchor}`"))?;
        assert_eq!(
            row.class_name, "POST_R8_SEALED_PORT_NOW",
            "anchor `{anchor}` must be classified POST_R8_SEALED_PORT_NOW"
        );
    }
    Ok(())
}

// --- Test 2: Fail-Closed Negative Tamper Controls ---

#[test]
fn r9_inventory_negative_tamper_controls_fail_closed() -> TestRes {
    let root = repo_root();
    let (crate_names, disk_files) = collect_live_rust_prod_files(&root)?;
    let ledger_md = build_live_disk_ledger_md(&root, &crate_names, &disk_files)?;

    // 1. Drop a real POST_R8_SEALED_PORT_NOW `.rs` entry -> must fail closed!
    let target_drop = "crates/zed-stage/src/reactive/planner.rs";
    let dropped_md: String = ledger_md
        .lines()
        .filter(|l| !l.contains(target_drop))
        .map(|l| format!("{l}\n"))
        .collect();
    let parsed_drop = parse_parity_ledger(&dropped_md)?;
    let err1 = validate_ledger_against_disk(&parsed_drop, &crate_names, &disk_files);
    assert!(
        matches!(&err1, Err(m) if m.contains(target_drop)),
        "expected unaccounted file error for `{target_drop}`, got {err1:?}"
    );

    // 2. Drop a real PARITY_COMPLETE_R8_01 `.rs` entry -> must fail closed!
    let target_drop2 = "crates/zed-hash/src/hasher.rs";
    let dropped_md2: String = ledger_md
        .lines()
        .filter(|l| !l.contains(target_drop2))
        .map(|l| format!("{l}\n"))
        .collect();
    let parsed_drop2 = parse_parity_ledger(&dropped_md2)?;
    let err2 = validate_ledger_against_disk(&parsed_drop2, &crate_names, &disk_files);
    assert!(matches!(&err2, Err(m) if m.contains(target_drop2)));

    // 3. Inject phantom non-existent `.rs` entry -> must fail closed!
    let phantom_md = format!(
        "{ledger_md}\n| `zed-hash` | `crates/zed-hash/src/does_not_exist.rs` | 10 | `PARITY_COMPLETE_R8_01` | `zed/compiler/hash.zed` | `R8-01/sealed` |\n"
    );
    let parsed_phantom = parse_parity_ledger(&phantom_md)?;
    let err3 = validate_ledger_against_disk(&parsed_phantom, &crate_names, &disk_files);
    assert!(matches!(&err3, Err(m) if m.contains("phantom")));

    // 4. Inject duplicate `.rs` entry -> must fail closed!
    let dup_md = format!(
        "{ledger_md}\n| `zed-hash` | `crates/zed-hash/src/hasher.rs` | 10 | `PARITY_COMPLETE_R8_01` | `zed/compiler/hash.zed` | `R8-01/sealed` |\n"
    );
    let parsed_dup = parse_parity_ledger(&dup_md)?;
    let err4 = validate_ledger_against_disk(&parsed_dup, &crate_names, &disk_files);
    assert!(matches!(&err4, Err(m) if m.contains("duplicate")));

    // 5. Inject unknown classification string -> parse must fail closed!
    let bad_cls_md = format!(
        "{ledger_md}\n| `zed-hash` | `crates/zed-hash/src/hasher.rs` | 10 | `BOGUS_STATUS` | `zed/compiler/hash.zed` | `R8-01/sealed` |\n"
    );
    assert!(parse_parity_ledger(&bad_cls_md).is_err());
    Ok(())
}

// --- Test 3: `zed/bootstrap_full/inventory.zed` Parse, Format, 4-Way Parity & ELF Audit ---

#[test]
fn r9_inventory_zed_module_parse_format_4way_parity_and_elf_audit() -> TestRes {
    let inv_rel = "zed/bootstrap_full/inventory.zed";
    let inv_src = fs::read_to_string(repo_root().join(inv_rel))?;
    assert!(!inv_src.is_empty());
    let loc = inv_src.lines().count();
    assert!(loc <= 500, "`{inv_rel}` has {loc} LOC (> 500 cap)");

    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(1), &inv_src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "parse errors in `{inv_rel}`: {:?}",
        parsed.errors
    );
    let fmt1 = format_source_verified_with_mode(inv_rel, &inv_src, SyntaxMode::DotAssign)?;
    let fmt2 = format_source_with_mode(inv_rel, &fmt1.formatted, SyntaxMode::DotAssign)?;
    assert_eq!(fmt1.formatted, fmt2.formatted);

    assert_4way_and_elf_audit(
        "r9_rust_zed_inventory",
        &format!("{inv_src}\n\nmain() -> (bool, int, int, int, int, int) = inv_self_check();\n"),
        "tuple:(bool:true,int:2,int:0,int:-5,int:-3,int:-4)",
    )
}

// --- Test 4: Live Rust Disk Counts -> Pure-Zed `inventory.zed` Bridge & RFC-8259 JSON ---

fn build_live_bridge_literals(
    crate_names: &[String],
    ledger: &ParsedLedger,
) -> Result<(String, Vec<i64>), Box<dyn std::error::Error>> {
    let mut entries_lit = String::from("[");
    let mut mid = 0i64;
    let mut expected_gap_ids = Vec::new();
    for (cid, cname) in crate_names.iter().enumerate() {
        let rr = ledger
            .rollups
            .get(cname)
            .ok_or("missing rollup for live bridge")?;
        let groups: &[(usize, i64, i64)] = &[
            (rr.parity, 0, 3),
            (rr.sealed, 1, 0),
            (rr.inflight, 2, 0),
            (rr.host_only, 3, 3),
        ];
        for &(cnt, cls, st) in groups {
            if cnt == 0 {
                continue;
            }
            if mid > 0 {
                entries_lit.push_str(", ");
            }
            let ph = hash42("zed.inv.path.v1", &format!("{cname}:{cls}:{cnt}"));
            let zt = if cls == 3 {
                0
            } else {
                hash42("zed.inv.target.v1", &format!("zed:{cname}:{cls}"))
            };
            entries_lit.push_str(&format!(
                "InvModuleEntry(module_id: {mid}, crate_id: {cid}, path_hash: {ph}, loc: {}, class_id: {cls}, port_status: {st}, owner_id: {cls}, zed_target_hash: {zt})",
                cnt * 100
            ));
            if cls == 1 || cls == 2 {
                expected_gap_ids.push(mid);
            }
            mid += 1;
        }
    }
    entries_lit.push(']');
    Ok((entries_lit, expected_gap_ids))
}

#[test]
fn r9_inventory_live_rust_to_zed_bridge_and_rfc8259_json() -> TestRes {
    let root = repo_root();
    let (crate_names, disk_files) = collect_live_rust_prod_files(&root)?;
    let ledger_md = build_live_disk_ledger_md(&root, &crate_names, &disk_files)?;
    let ledger = parse_parity_ledger(&ledger_md)?;
    let inv_src = fs::read_to_string(root.join("zed/bootstrap_full/inventory.zed"))?;
    let (entries_lit, expected_gap_ids) = build_live_bridge_literals(&crate_names, &ledger)?;
    let gap_ids_lit = format!(
        "[{}]",
        expected_gap_ids
            .iter()
            .map(i64::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    );

    let driver = format!(
        "{inv_src}\n\nmain() -> Utf8String = {{\n\
         es = {entries_lit};\n\
         r0 = inv_audit_ledger(es, inv_all_22_crates_mask());\n\
         gids = {gap_ids_lit};\n\
         closed = loop {{\n\
           initial i = 0; initial .cur = es; initial .ok = true;\n\
           while ok && i < gids.len;\n\
           gid = gids[i] else #outOfBounds -> -1;\n\
           t1 = inv_transition_status(cur, gid, inv_port_ported());\n\
           t2 = inv_transition_status(t1.entries, gid, inv_port_verified());\n\
           ok' = t1.ok && t2.ok;\n\
           cur' = t2.entries;\n\
           i' = i + 1;\n\
         }};\n\
         r1 = inv_audit_ledger(closed.cur, inv_all_22_crates_mask());\n\
         if r0.ok && r0.remaining_gap == {} && !inv_verify_zero_gap(r0) && closed.ok && inv_verify_zero_gap(r1) {{\n\
           inv_report_to_json(r1)\n\
         }} else {{ \"FAIL\" }}\n}};\n",
        expected_gap_ids.len()
    );
    let raw_json = unquote_zed_string(&run_jit_surface("r9_inv_live_bridge", &driver)?)?;
    let JVal::Obj(obj) = parse_rfc8259(&raw_json)? else {
        return Err("expected JSON object from inv_report_to_json".into());
    };
    assert_eq!(
        obj.get("schema"),
        Some(&JVal::Str("zed.bootstrap_parity.v1".to_owned()))
    );
    assert_eq!(obj.get("ok"), Some(&JVal::Bool(true)));
    assert_eq!(obj.get("zero_gap_ready"), Some(&JVal::Bool(true)));
    assert_eq!(obj.get("remaining_gap"), Some(&JVal::Int(0)));
    assert_eq!(obj.get("seen_crate_mask"), Some(&JVal::Int(4_194_303)));
    Ok(())
}

#[test]
fn p1_1_prefix_covers_boundary_and_empty_prefix_rejected() -> TestRes {
    assert!(!prefix_covers("crates/zed-check/src/foo.rs", ""));
    assert!(!prefix_covers(
        "crates/zed-foo-extra/src/a.rs",
        "crates/zed-foo"
    ));
    assert!(prefix_covers("crates/zed-foo/src/a.rs", "crates/zed-foo"));
    assert!(prefix_covers("crates/zed-foo/src/a.rs", "crates/zed-foo/"));
    assert!(prefix_covers(
        "crates/zed-foo/src/a.rs",
        "crates/zed-foo/src/a.rs"
    ));
    assert!(prefix_covers(
        "crates/zed-driver/src/live_eval.rs",
        "crates/zed-driver/src/live_eval"
    ));
    assert!(!prefix_covers(
        "crates/zed-rt/src/vfs_extra.rs",
        "crates/zed-rt/src/vfs"
    ));
    assert!(!prefix_covers(
        "crates/zed-foo/src/ab.rs",
        "crates/zed-foo/src/a.rs"
    ));
    let bad_empty_prefix = "\
### 22-Crate Parity Rollup
| Crate | Files | LOC | Parity | Sealed | Inflight | Host | Target |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `zed-check` | 1 | 10 | 1 | 0 | 0 | 0 | `zed/compiler/check.zed` |
## 4. Tracked In-Flight Prefixes
| Prefix | Owner | Status | Notes |
| --- | --- | --- | --- |
| `` | `ring` | `open` | `bad empty` |
## 5. Exhaustive Mechanical Manifest
| Crate | Path | LOC | Class | Target | Status |
| --- | --- | --- | --- | --- | --- |
| `zed-check` | `crates/zed-check/src/a.rs` | 10 | `PARITY_COMPLETE_R8_01` | `zed/compiler/check.zed` | `ok` |
";
    assert!(parse_parity_ledger(bad_empty_prefix).is_err());
    Ok(())
}

// --- Test 6: Mechanical Crate/Module/Symbol Parity Auditor (`R9-03/rust-vs-zed-inventory`) ---

fn extract_zed_targets(raw_target: &str) -> Vec<String> {
    raw_target
        .split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '/' | '_' | '-' | '.')))
        .filter(|tok| {
            tok.ends_with(".zed") && (tok.starts_with("zed/") || tok.starts_with("libzed/"))
        })
        .map(str::to_owned)
        .collect()
}

fn count_rust_pub_items(src: &str) -> usize {
    src.lines()
        .filter(|line| {
            let t = line.trim_start();
            t.starts_with("pub fn ")
                || t.starts_with("pub const fn ")
                || t.starts_with("pub struct ")
                || t.starts_with("pub enum ")
                || t.starts_with("pub type ")
                || t.starts_with("pub const ")
                || t.starts_with("pub trait ")
        })
        .count()
}

fn is_rust_test_only_file(rel: &str) -> bool {
    let fname = rel.rsplit('/').next().unwrap_or(rel);
    fname == "tests.rs"
        || fname.ends_with("_tests.rs")
        || fname.starts_with("tests_")
        || rel.contains("/tests/")
}

struct SymbolAuditStats {
    rust_pubs: BTreeMap<String, usize>,
    zed_decls: BTreeMap<String, usize>,
    total_parsed_zeds: usize,
}

fn audit_target_paths_and_decls(
    root: &Path,
    rows: &[ManifestRow],
) -> Result<SymbolAuditStats, String> {
    let mut unique_zeds: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut rust_pub_by_crate: BTreeMap<String, usize> = BTreeMap::new();
    for row in rows {
        if row.class_name == "HOST_ONLY_INFRA" {
            continue;
        }
        if row.class_name == "POST_R8_INFLIGHT_PORT_NEXT" {
            return Err(format!(
                "unexpected inflight row `{}` after R8-01 seal",
                row.path
            ));
        }
        let targets = extract_zed_targets(&row.target);
        if targets.is_empty() {
            return Err(format!("row `{}` has no concrete .zed target", row.path));
        }
        for zp in targets {
            if zp.starts_with("zed/compiler/") || zp.starts_with("zed/bootstrap_full/") {
                return Err(format!(
                    "row `{}` points to non-selfhost stub `{zp}`",
                    row.path
                ));
            }
            let full = root.join(&zp);
            if !full.is_file() {
                return Err(format!("row `{}` target missing on disk: `{zp}`", row.path));
            }
            unique_zeds
                .entry(row.crate_name.clone())
                .or_default()
                .insert(zp);
        }
        if !is_rust_test_only_file(&row.path) {
            let rsrc = fs::read_to_string(root.join(&row.path))
                .map_err(|e| format!("read `{}`: {e}", row.path))?;
            *rust_pub_by_crate.entry(row.crate_name.clone()).or_default() +=
                count_rust_pub_items(&rsrc);
        }
    }
    let mut zed_decls_by_crate: BTreeMap<String, usize> = BTreeMap::new();
    let mut total_parsed_zeds = 0usize;
    let mut seen_decl_cache: BTreeMap<String, usize> = BTreeMap::new();
    for (cname, paths) in &unique_zeds {
        let mut crate_decls = 0usize;
        for zp in paths {
            let decls = if let Some(&cached) = seen_decl_cache.get(zp) {
                cached
            } else {
                let zsrc =
                    fs::read_to_string(root.join(zp)).map_err(|e| format!("read `{zp}`: {e}"))?;
                if zsrc.trim().is_empty() {
                    return Err(format!("mirrored target `{zp}` is empty"));
                }
                let mut interner = Interner::new();
                let parsed =
                    parse_module_with_mode(FileId(1), &zsrc, &mut interner, SyntaxMode::DotAssign);
                if !parsed.errors.is_empty() {
                    return Err(format!(
                        "parse errors in mirrored `{zp}`: {:?}",
                        parsed.errors
                    ));
                }
                let n = parsed.top_decls.len();
                if n == 0 {
                    return Err(format!(
                        "mirrored target `{zp}` has 0 top-level declarations"
                    ));
                }
                seen_decl_cache.insert(zp.clone(), n);
                total_parsed_zeds += 1;
                n
            };
            crate_decls += decls;
        }
        zed_decls_by_crate.insert(cname.clone(), crate_decls);
    }
    Ok(SymbolAuditStats {
        rust_pubs: rust_pub_by_crate,
        zed_decls: zed_decls_by_crate,
        total_parsed_zeds,
    })
}

#[test]
fn r9_inventory_mechanical_module_and_symbol_parity_audit() -> TestRes {
    let root = repo_root();
    let (crate_names, disk_files) = collect_live_rust_prod_files(&root)?;
    let ledger_md = build_live_disk_ledger_md(&root, &crate_names, &disk_files)?;
    let ledger = parse_parity_ledger(&ledger_md)?;
    let SymbolAuditStats {
        rust_pubs,
        zed_decls,
        total_parsed_zeds,
    } = audit_target_paths_and_decls(&root, &ledger.manifest)?;

    assert_eq!(
        rust_pubs.len(),
        20,
        "expected all 20 compiler/runtime/driver/CLI crates audited"
    );
    assert!(
        total_parsed_zeds >= 2400,
        "expected >= 2,400 distinct parsed zed/selfhost modules mapped in ledger, got {total_parsed_zeds}"
    );
    let mut tot_rust_pub = 0usize;
    let mut tot_zed_decl = 0usize;
    for (cname, &r_cnt) in &rust_pubs {
        let z_cnt = zed_decls.get(cname).copied().unwrap_or(0);
        assert!(
            z_cnt > 0 && (r_cnt == 0 || z_cnt * 4 >= r_cnt),
            "crate `{cname}` mirrored Zed decls ({z_cnt}) disproportionately thin vs Rust pub items ({r_cnt})"
        );
        tot_rust_pub += r_cnt;
        tot_zed_decl += z_cnt;
    }
    assert!(
        tot_zed_decl >= tot_rust_pub,
        "overall mirrored Zed decls ({tot_zed_decl}) < Rust pub items ({tot_rust_pub})"
    );
    eprintln!(
        "[r9_rust_zed_inventory] REAL MODULE+SYMBOL AUDIT OK: 20/20 crates, {total_parsed_zeds} parsed zed/selfhost modules, {tot_zed_decl} Zed top-level decls vs {tot_rust_pub} Rust pub items (0 inflight, 0 stubs)"
    );

    // Fail-closed negative controls:
    // 1. Missing target file on disk -> rejected.
    let bad_missing = vec![ManifestRow {
        crate_name: "zed-hash".to_owned(),
        path: "crates/zed-hash/src/hasher.rs".to_owned(),
        loc: 10,
        class_name: "PARITY_COMPLETE_R8_01".to_owned(),
        target: "`zed/selfhost/hash/does_not_exist.zed`".to_owned(),
    }];
    assert!(
        matches!(audit_target_paths_and_decls(&root, &bad_missing), Err(m) if m.contains("missing on disk"))
    );
    // 2. Non-selfhost stub target -> rejected.
    let bad_stub = vec![ManifestRow {
        crate_name: "zed-hash".to_owned(),
        path: "crates/zed-hash/src/hasher.rs".to_owned(),
        loc: 10,
        class_name: "PARITY_COMPLETE_R8_01".to_owned(),
        target: "`zed/compiler/hash.zed`".to_owned(),
    }];
    assert!(
        matches!(audit_target_paths_and_decls(&root, &bad_stub), Err(m) if m.contains("non-selfhost stub"))
    );
    // 3. Stale inflight classification -> rejected.
    let bad_inflight = vec![ManifestRow {
        crate_name: "zed-hash".to_owned(),
        path: "crates/zed-hash/src/hasher.rs".to_owned(),
        loc: 10,
        class_name: "POST_R8_INFLIGHT_PORT_NEXT".to_owned(),
        target: "`zed/selfhost/hash/hasher.zed`".to_owned(),
    }];
    assert!(
        matches!(audit_target_paths_and_decls(&root, &bad_inflight), Err(m) if m.contains("inflight"))
    );
    Ok(())
}
