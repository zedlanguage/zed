//! Shared helpers, strict RFC-8259 JSON parser, 256-bit digest codec,
//! standalone stripped-ELF auditor, and live filesystem layout snapshotter
//! for `r9_post_extract_reverify`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    verify_differential_with_mode,
};
use zed_hash::Hasher;
use zed_resolve::parse_manifest;
use zed_rt::RtContext;
use zed_span::FileId;
use zed_zir::FuncId;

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

pub fn libzed_root() -> PathBuf {
    std::env::var_os("ZED_LIBZED_DIR")
        .filter(|d| !d.is_empty())
        .map_or_else(|| repo_root().join("../libzed"), PathBuf::from)
}

pub fn blake3_domain_hex(domain: &str, data: &[u8]) -> String {
    let mut h = Hasher::with_domain(domain);
    h.write_bytes(data);
    h.finish().to_hex()
}

pub fn rust_prog_result_hex(src: &[u8], exit_val: i64) -> String {
    let mut payload = Vec::with_capacity(src.len() + 9);
    payload.extend_from_slice(src);
    payload.push(b':');
    payload.extend_from_slice(&exit_val.to_le_bytes());
    blake3_domain_hex("esb1", &payload)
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

pub fn zed_packed_bytes7_expr(bytes: &[u8]) -> String {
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
    let lz_path = libzed_root().to_string_lossy().into_owned();
    if !lz_path.is_empty() {
        assert!(
            !elf_bytes
                .windows(lz_path.len())
                .any(|w| w == lz_path.as_bytes()),
            "[{tag}] external libzed host path leaked into standalone ELF"
        );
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

pub fn compile_unit_fids(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Res<(CompiledUnit, AtomTable, Vec<FuncId>)> {
    compile_unit_fids_with_mode(tag, src, names, SyntaxMode::Legacy)
}

pub fn compile_unit_fids_with_mode(
    tag: &str,
    src: &str,
    names: &[&str],
    mode: SyntaxMode,
) -> Res<(CompiledUnit, AtomTable, Vec<FuncId>)> {
    let mut unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "compile `{tag}` failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rmod = &unit.residual().ok_or("missing residual")?.residual_module;
    let mut fids = Vec::with_capacity(names.len());
    for &nm in names {
        let sym = unit
            .interner
            .get(nm)
            .ok_or_else(|| format!("missing `{nm}`"))?;
        let fid = rmod
            .funcs
            .iter_enumerated()
            .find_map(|(id, f)| (f.name == sym).then_some(id))
            .ok_or_else(|| format!("missing func `{nm}`"))?;
        fids.push(fid);
    }
    let atoms = AtomTable::from_interner(&mut unit.interner);
    Ok((unit, atoms, fids))
}

pub fn jit_from_unit(unit: &CompiledUnit, atoms: AtomTable) -> Res<JitModule> {
    let res = unit.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?)
}

pub fn self_esb1_hex(
    jit: &JitModule,
    f_hash: FuncId,
    ctx: &mut RtContext,
    data: &[u8],
) -> Res<String> {
    let before = ctx.heap.live_objects();
    let arg = ctx.heap.alloc_bytes_owned(data)?;
    let out = jit.call_func_owned(f_hash, ctx, &[&arg])?;
    let hex = std::str::from_utf8(ctx.heap.inspect_bytes(out.as_ref(&ctx.heap)?)?)?.to_owned();
    ctx.heap
        .release(out)
        .map_err(|e| format!("release out: {e}"))?;
    ctx.heap
        .release(arg)
        .map_err(|e| format!("release arg: {e}"))?;
    assert_eq!(ctx.heap.live_objects(), before);
    Ok(hex)
}

pub fn self_run_prog(
    jit: &JitModule,
    f_run: FuncId,
    ctx: &mut RtContext,
    src: &[u8],
) -> Res<(bool, i64, String)> {
    let before = ctx.heap.live_objects();
    let arg = ctx.heap.alloc_bytes_owned(src)?;
    let out = jit.call_func_owned(f_run, ctx, &[&arg])?;
    let parsed = {
        let items = ctx.heap.inspect_tuple_items(out.as_ref(&ctx.heap)?)?;
        let ok = items[0].as_int() == Some(1);
        let val = items[1].as_int().ok_or("expected int")?;
        let hex = std::str::from_utf8(ctx.heap.inspect_bytes(items[2])?)?.to_owned();
        (ok, val, hex)
    };
    ctx.heap
        .release(out)
        .map_err(|e| format!("release tuple: {e}"))?;
    ctx.heap
        .release(arg)
        .map_err(|e| format!("release src: {e}"))?;
    assert_eq!(ctx.heap.live_objects(), before);
    Ok(parsed)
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

    let lz_src = libzed_root().join("src");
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

pub const PEV_STAGE_MAIN_TEMPLATE: &str = r#"
import manifest.{s1_b3_words_to_hex_bytes, s1_unpack_bytes7};
import frontend.{s1_frontend_compile};
import backend.{
    s1_codegen_clif_and_elf, s1_elab_to_zir, s1_eval_zir, s1_opt_zir, s1_validate_zir,
    s1_verify_zir_cert,
};
import fixpoint.{
    FixpointHermeticEnv, FixpointStageArtifact, fp_frame_stage_bundle, fp_render_fixpoint_json,
    fp_verify_fixpoint,
};
import hash.{blake3_u8};

local compile_one(src: Bytes) -> (bool, int, int, int, [int], int) = {
    fe = s1_frontend_compile(src);
    if !fe.ok { (false, 0, 0, 0, [], 0) }
    else {
        z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        if s1_validate_zir(z0) != 0 { (false, 0, 0, 0, [], 0) }
        else {
            z1 = s1_opt_zir(z0);
            obls = s1_verify_zir_cert(z1);
            cg = s1_codegen_clif_and_elf(z1, 0, 0);
            ev = s1_eval_zir(z1);
            if obls > 0 && cg.ok && ev[0] {
                (true, ev[1], z1.nodes.len, obls, cg.artifact_bytes, cg.elf_planned_bytes)
            } else {
                (false, 0, z1.nodes.len, obls, cg.artifact_bytes, cg.elf_planned_bytes)
            }
        }
    }
};

local check_trap(src: Bytes) -> bool = {
    fe = s1_frontend_compile(src);
    if !fe.ok { false }
    else {
        z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        s1_validate_zir(z0) == 0 && !s1_eval_zir(z0)[0] && !s1_eval_zir(s1_opt_zir(z0))[0]
    }
};

main() -> Utf8String = {
    r_fa = compile_one(__P_FACT__);
    r_fi = compile_one(__P_FIB__);
    r_la = compile_one(__P_LAZY__);
    r_eu = compile_one(__P_EUC__);
    r_pu = compile_one(__P_PURE0__);
    trapped = check_trap(__P_MUL0__);
    ok_all = r_fa[0] && r_fi[0] && r_la[0] && r_eu[0] && r_pu[0] && trapped;
    tot_nodes = r_fa[2] + r_fi[2] + r_la[2] + r_eu[2] + r_pu[2];
    tot_obls = r_fa[3] + r_fi[3] + r_la[3] + r_eu[3] + r_pu[3];
    art = r_fa[4] ++ r_fi[4] ++ r_la[4] ++ r_eu[4] ++ r_pu[4];
    evs = [r_fa[1], r_fi[1], r_la[1], r_eu[1], r_pu[1], if trapped { 1 } else { 0 }];
    framed = fp_frame_stage_bundle(ok_all, art, evs, tot_nodes, tot_obls);
    dig = s1_b3_words_to_hex_bytes(blake3_u8(framed).words);
    cur = FixpointStageArtifact(
        stage_id: 3, ok: ok_all, zir_nodes: tot_nodes, verified_obls: tot_obls,
        elf_planned_bytes: r_fa[5] + r_fi[5], artifact_len: framed.len, artifact_digest_hex: dig,
        eval_fact: r_fa[1], eval_fib: r_fi[1], eval_lazy: r_la[1], eval_euc: r_eu[1],
        eval_pure0: r_pu[1], mul0_trapped: trapped,
    );
    prev_dig = __PREV_DIG__;
    s2 = cur with {
        stage_id = 2,
        artifact_digest_hex = if prev_dig.len == 0 { cur.artifact_digest_hex } else { prev_dig },
    };
    env = FixpointHermeticEnv(
        path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0,
        elf_bytes: cur.elf_planned_bytes, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0,
    );
    fp_render_fixpoint_json(fp_verify_fixpoint(s2, cur, env, true))
};
"#;

pub const SELF_WORKER_MAIN: &str = r#"
import manifest.{s1_b3_words_to_hex_bytes};
import frontend.{s1_frontend_compile};
import backend.{s1_codegen_clif_and_elf, s1_elab_to_zir, s1_eval_zir, s1_opt_zir, s1_verify_zir_cert};
import hash.{blake3_u8};

self_esb1_framed_hex(bs: Bytes) -> Bytes = {
    h = [
        0, 4, 0, 0, 0, 0, 0, 0, 0, 101, 115, 98, 49, 9,
        bitAnd(bs.len, 255), bitAnd(shr(bs.len, 8), 255),
        bitAnd(shr(bs.len, 16), 255), bitAnd(shr(bs.len, 24), 255), 0, 0, 0, 0,
    ];
    s = loop i {
        while i < bs.len;
        initial .a = h;
        a' = a.push(bs[i] else #outOfBounds -> 0);
    };
    s1_b3_words_to_hex_bytes(blake3_u8(s.a).words)
};

self_compile_and_hash_prog(src: Bytes) -> (int, int, Bytes) = {
    fe = s1_frontend_compile(src);
    if !fe.ok { (0, -1, Bytes()) }
    else {
        z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        z1 = s1_opt_zir(z0);
        obls = s1_verify_zir_cert(z1);
        cg = s1_codegen_clif_and_elf(z1, 0, 0);
        ev = s1_eval_zir(z1);
        if obls <= 0 || !cg.ok || !ev[0] { (0, -2, Bytes()) }
        else {
            v = ev[1];
            tail = Bytes(
                58,
                v mod 256, shr(v, 8) mod 256, shr(v, 16) mod 256,
                shr(v, 24) mod 256, shr(v, 32) mod 256, shr(v, 40) mod 256,
                shr(v, 48) mod 256, shr(v, 56) mod 256,
            );
            (1, v, self_esb1_framed_hex(src ++ tail))
        }
    }
};

main() -> int = 0;
"#;

pub fn build_64_scaling_progs() -> Vec<(String, String)> {
    (0..64i64)
        .map(|i| {
            let k = i / 8;
            let src = match i % 8 {
                0 => format!("fact_{i}(n: int) -> int = if n <= 1 {{ 1 }} else {{ n * fact_{i}(n - 1) }}; main() -> int = fact_{i}({});", 4 + (k % 6)),
                1 => format!("fib_{i}(n: int) -> int = if n <= 1 {{ n }} else {{ fib_{i}(n - 1) + fib_{i}(n - 2) }}; main() -> int = fib_{i}({});", 4 + (k % 5)),
                2 => format!("gcd_{i}(a: int, b: int) -> int = if b <= 0 {{ a }} else {{ gcd_{i}(b, a mod b) }}; main() -> int = gcd_{i}({}, {});", 42 + i * 7, 18 + k * 5),
                3 => format!("tri_{i}(n: int, acc: int) -> int = if n <= 0 {{ acc }} else {{ tri_{i}(n - 1, acc + n * n) }}; main() -> int = tri_{i}({}, 0);", 3 + k),
                4 => format!("safe_{i}(x: int, y: int) -> int = if x == 0 {{ y + {} }} else {{ (y * 2) div x }}; main() -> int = safe_{i}(0, 31) + safe_{i}(3, 21);", 10 + i),
                5 => format!("eucl_{i}(a: int, b: int) -> int = if b == 0 {{ 0 }} else {{ local q = a div b; local r = a mod {}; q * 10 + r }}; main() -> int = eucl_{i}({}, {});", 3 + k, -(7 + i * 3), -(2 + k)),
                6 => format!("collatz_{i}(n: int, st: int) -> int = if n <= 1 {{ st }} else {{ if (n mod 2) == 0 {{ collatz_{i}(n div 2, st + 1) }} else {{ collatz_{i}(3 * n + 1, st + 1) }} }}; main() -> int = collatz_{i}({}, 0);", 5 + (k * 2)),
                _ => format!("binom_{i}(n: int, k: int) -> int = if k == 0 {{ 1 }} else {{ if k == n {{ 1 }} else {{ binom_{i}(n - 1, k - 1) + binom_{i}(n - 1, k) }} }}; main() -> int = binom_{i}({}, {});", 4 + (k % 4), 2),
            };
            (format!("prog_{i:02}.zed"), src)
        })
        .collect()
}
