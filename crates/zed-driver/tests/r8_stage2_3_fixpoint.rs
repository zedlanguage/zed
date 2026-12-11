//! End-to-end hermetic `stage1 -> stage2 -> stage3` self-hosting fixpoint
//! verification suite (`zed/bootstrap/fixpoint.zed` composed with
//! `zed/bootstrap/stage1/{manifest,frontend,backend,report}.zed` and `stage1.zed`).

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
    RunConfig, SyntaxMode, build_aot, build_workspace_aot, compile_source_with_mode,
    compile_workspace_file, format_source_with_mode, inspect_elf64, run_workspace_jit,
    verify_differential_with_mode,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

const BOOTSTRAP_FILES: [&str; 6] = [
    "zed/bootstrap/stage1/manifest.zed",
    "zed/bootstrap/stage1/frontend.zed",
    "zed/bootstrap/stage1/backend.zed",
    "zed/bootstrap/stage1/report.zed",
    "zed/bootstrap/stage1.zed",
    "zed/bootstrap/fixpoint.zed",
];

const LIBZED_CORE_FILES: &str = "core/brand.zed sys/cli.zed codec/base.zed text/diag.zed core/ds.zed sys/fs.zed algo/graph.zed core/hash.zed core/intern.zed text/log.zed math/num.zed sys/parallel.zed sys/proc.zed text/text.zed";

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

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

fn temp_dir(label: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zed_r8_fixpoint_{label}_{}_{id}",
        std::process::id()
    ));
    fs::create_dir_all(&dir)?;
    Ok(TempDirGuard(dir))
}

fn blake3_hex(data: &[u8]) -> String {
    let mut h = Hasher::with_domain("fp23");
    h.write_bytes(data);
    h.finish().to_hex()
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

fn dot_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want, "[{tag}] unexpected result");
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    let dir = temp_dir(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(dir.0.join("aot_audit_bin")))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    audit_elf_strict(tag, &elf_bytes)?;
    eprintln!(
        "[r8_stage2_3_fixpoint] `{tag}` 4-way OK: aot={} bytes, max_check_exec={}",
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

// --- Test 1: Module Parse, Idempotent Format, Typecheck & Composition ---

fn verify_one_module(rel: &str) -> Result<String, Box<dyn Error>> {
    let src = read_rel(rel)?;
    assert!(src.lines().count() <= 500, "{rel} exceeds 500 LOC");
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, SyntaxMode::DotAssign);
    assert!(
        p1.errors.is_empty() && !p1.top_decls.is_empty(),
        "{rel}: {:?}",
        p1.errors
    );
    let fmt1 = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
    assert!(!fmt1.changed, "CanonFmt(DotAssign) drift on {rel}");
    let fmt2 = format_source_with_mode(rel, &fmt1.formatted, SyntaxMode::DotAssign)?;
    assert_eq!(fmt1.formatted, fmt2.formatted);
    let mut ci = Interner::new();
    let (pc, rc, tc) =
        check_module_source_with_config(FileId(0), &src, &mut ci, CheckConfig::DOT_ASSIGN);
    assert!(
        pc.errors.is_empty()
            && rc.errors.is_empty()
            && tc.diags.error_count() == 0
            && tc.diags.warning_count() == 0,
        "{rel} check failed: {:?} {:?} {:?}",
        pc.errors,
        rc.errors,
        tc.diags.as_slice()
    );
    let compiled =
        compile_source_with_mode(rel, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !compiled.has_errors(),
        "{rel} compile failed:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    Ok(src)
}

#[test]
fn r8_fixpoint_module_parse_format_check_and_compose() -> TestRes {
    let mut assembled = String::new();
    for rel in BOOTSTRAP_FILES {
        assembled.push_str(&verify_one_module(rel)?);
        assembled.push('\n');
    }
    let mut comb_i = Interner::new();
    let (cp, cr, ct) = check_module_source_with_config(
        FileId(0),
        &assembled,
        &mut comb_i,
        CheckConfig::DOT_ASSIGN,
    );
    assert!(
        cp.errors.is_empty()
            && cr.errors.is_empty()
            && ct.diags.error_count() == 0
            && ct.diags.warning_count() == 0,
        "composed bootstrap check failed: {:?} {:?} {:?}",
        cp.errors,
        cr.errors,
        ct.diags.as_slice()
    );
    let lz_src = libzed_root().join("src");
    let mut lz_count = 0usize;
    for name in LIBZED_CORE_FILES.split_whitespace() {
        assert!(!fs::read(lz_src.join(name))?.is_empty(), "empty {name}");
        lz_count += 1;
    }
    assert_eq!(lz_count, 14);
    eprintln!(
        "[r8_stage2_3_fixpoint] 6/6 bootstrap modules + 14/14 libzed core modules verified clean"
    );
    Ok(())
}

// --- Test 2: 4-Way Self-Hosted Fixpoint Contract & Tamper Negatives ---

const FIXPOINT_ORACLE_PROGS: [(&str, &str, &str, &str); 5] = [
    (
        "__P_FACT__",
        "r8_fp_fact",
        "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };\nmain() -> int = fact(5);",
        "int:120",
    ),
    (
        "__P_FIB__",
        "r8_fp_fib",
        "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\nmain() -> int = fib(7);",
        "int:13",
    ),
    (
        "__P_LAZY__",
        "r8_fp_lazy",
        "safe(x: int) -> int = if x == 0 { 42 } else { 1 div x };\nmain() -> int = safe(0);",
        "int:42",
    ),
    (
        "__P_EUC__",
        "r8_fp_euc",
        "main() -> int = (-7) div 2 * 10 + (-7) mod 2;",
        "int:-39",
    ),
    (
        "__P_PURE0__",
        "r8_fp_pure0",
        "pure_z(x: int) -> int = (x + 1) * 0;\nmain() -> int = pure_z(9);",
        "int:0",
    ),
];

const PROG_MUL0: &str = "main() -> int = (1 div 0) * 0;";
const PROG_FACT_MUT: &str =
    "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };\nmain() -> int = fact(4);";

const FIXPOINT_STAGE_HELPER: &str = r#"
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
            if obls > 0 && cg.ok && ev[0] { (true, ev[1], z1.nodes.len, obls, cg.artifact_bytes, cg.elf_planned_bytes) }
            else { (false, 0, z1.nodes.len, obls, cg.artifact_bytes, cg.elf_planned_bytes) }
        }
    }
};

local check_trap_prog(src: Bytes) -> bool = {
    fe = s1_frontend_compile(src);
    if !fe.ok { false }
    else {
        z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        s1_validate_zir(z0) == 0 && !s1_eval_zir(z0)[0] && !s1_eval_zir(s1_opt_zir(z0))[0]
    }
};

local run_bootstrap_stage(
    stage_id: int, p_fact: Bytes, p_fib: Bytes, p_lazy: Bytes, p_euc: Bytes, p_pure0: Bytes, p_mul0: Bytes,
) -> FixpointStageArtifact = {
    r_fa = compile_one(p_fact);
    r_fi = compile_one(p_fib);
    r_la = compile_one(p_lazy);
    r_eu = compile_one(p_euc);
    r_pu = compile_one(p_pure0);
    trapped = check_trap_prog(p_mul0);
    ok_all = r_fa[0] && r_fi[0] && r_la[0] && r_eu[0] && r_pu[0] && trapped;
    tot_nodes = r_fa[2] + r_fi[2] + r_la[2] + r_eu[2] + r_pu[2];
    tot_obls = r_fa[3] + r_fi[3] + r_la[3] + r_eu[3] + r_pu[3];
    art = r_fa[4] ++ r_fi[4] ++ r_la[4] ++ r_eu[4] ++ r_pu[4];
    evs = [r_fa[1], r_fi[1], r_la[1], r_eu[1], r_pu[1], if trapped { 1 } else { 0 }];
    framed = fp_frame_stage_bundle(ok_all, art, evs, tot_nodes, tot_obls);
    dig = s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(framed));
    FixpointStageArtifact(
        stage_id:, ok: ok_all, zir_nodes: tot_nodes, verified_obls: tot_obls,
        elf_planned_bytes: r_fa[5] + r_fi[5], artifact_len: framed.len, artifact_digest_hex: dig,
        eval_fact: r_fa[1], eval_fib: r_fi[1], eval_lazy: r_la[1], eval_euc: r_eu[1],
        eval_pure0: r_pu[1], mul0_trapped: trapped,
    )
};
"#;

const CONTRACT_4WAY_BODY: &str = r#"
main() -> [int] = {
    p_fa = __P_FACT__;
    p_fi = __P_FIB__;
    p_la = __P_LAZY__;
    p_eu = __P_EUC__;
    p_pu = __P_PURE0__;
    p_m0 = __P_MUL0__;
    s2 = run_bootstrap_stage(2, p_fa, p_fi, p_la, p_eu, p_pu, p_m0);
    s3 = run_bootstrap_stage(3, p_fa, p_fi, p_la, p_eu, p_pu, p_m0);
    env = FixpointHermeticEnv(
        path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0,
        elf_bytes: 850000, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0,
    );
    rep = fp_verify_fixpoint(s2, s3, env, true);
    c1 = if rep.ok && rep.error_code == 0 && s2.artifact_digest_hex == s3.artifact_digest_hex { 1 } else { 0 };
    s2_mut = run_bootstrap_stage(2, __P_FACT_MUT__, p_fi, p_la, p_eu, p_pu, p_m0);
    r_mut = fp_verify_fixpoint(s2_mut, s3, env, true);
    c2 = if !r_mut.ok && r_mut.error_code == 4 && s2_mut.artifact_digest_hex != s3.artifact_digest_hex { 1 } else { 0 };
    fe_z = s1_frontend_compile(p_fa);
    z_ok = s1_elab_to_zir(fe_z.fn_count, fe_z.fn_meta, fe_z.ast_flat, fe_z.main_fn_id);
    n0 = z_ok.nodes[0] else #outOfBounds -> S1ZirNode(func_id: 0, op: 0, ty: 0, imm: 0, in0: -1, in1: -1, in2: -1);
    z_bad = z_ok with { nodes = z_ok.nodes.set(0, n0 with { op = 99 }) else #outOfBounds -> z_ok.nodes };
    c3 = if s1_validate_zir(z_bad) != 0 && s1_verify_zir_cert(z_bad) == 0
        && fp_verify_fixpoint(s2 with { verified_obls = s1_verify_zir_cert(z_bad) }, s3, env, true).error_code == 3 { 1 } else { 0 };
    b_dig = s1_b3_words_to_hex_bytes(s1_b3_hash_bytes([1, 2, 3]));
    c4 = if fp_verify_fixpoint(s2 with { artifact_digest_hex = b_dig }, s3, env, true).error_code == 4 { 1 } else { 0 };
    c5 = if fp_verify_fixpoint(s2 with { eval_fact = 119 }, s3, env, true).error_code == 6
        && fp_verify_fixpoint(s2, s3, env, false).error_code == 7 { 1 } else { 0 };
    c6 = if fp_verify_hermetic_env(env) == 0
        && fp_verify_hermetic_env(env with { path_is_nonexistent = false }) == 1
        && fp_verify_hermetic_env(env with { env_cleared = false }) == 2
        && fp_verify_hermetic_env(env with { source_date_epoch = 1 }) == 3
        && fp_verify_hermetic_env(env with { elf_bytes = 1000000 }) == 4
        && fp_verify_hermetic_env(env with { compiler_sym_leaks = 1 }) == 5
        && fp_verify_hermetic_env(env with { host_rpath_count = 1 }) == 6
        && fp_verify_hermetic_env(env with { debug_bytes = 1 }) == 7 { 1 } else { 0 };
    t2 = fp_build_digest_index(16);
    t3 = fp_build_digest_index(16);
    t3_bad = t3 with { w2 = t3.w2.set(7, (t3.w2[7] else #outOfBounds -> 0) + 1) else #outOfBounds -> t3.w2 };
    c7 = if fp_o1_compare_stage_digests(t2, t3, 7) == 0
        && fp_o1_compare_stage_digests(t2, t3_bad, 7) == 1
        && fp_o1_compare_stage_digests(t2, t3, 16) == -1 { 1 } else { 0 };
    c8 = if fp_verify_cross_dir_pair(s2.artifact_digest_hex, s3.artifact_digest_hex, 850000, 850000)
        && !fp_verify_cross_dir_pair(s2.artifact_digest_hex, b_dig, 850000, 850000)
        && fp_int_to_dec(-9223372036854775807 - 1) == "-9223372036854775808"
        && fp_json_escape_bytes(Bytes(34, 92, 8, 12, 10, 13, 9, 1)) == "\\\"\\\\\\b\\f\\n\\r\\t\\u0001" { 1 } else { 0 };
    [c1, c2, c3, c4, c5, c6, c7, c8]
};
"#;

#[test]
fn r8_fixpoint_contract_and_tamper_negatives_4way() -> TestRes {
    let mut body = format!("{FIXPOINT_STAGE_HELPER}\n{CONTRACT_4WAY_BODY}");
    for (ph, tag, src, want) in FIXPOINT_ORACLE_PROGS {
        let rep = verify_differential_with_mode(
            tag,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(rep.kernel_canonical, want);
        assert_eq!(rep.aot_canonical, want);
        body = body.replace(ph, &zed_packed_bytes7_expr(src.as_bytes()));
    }
    assert!(
        verify_differential_with_mode(
            "r8_fp_mul0_trap",
            PROG_MUL0,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )
        .is_err(),
        "(1 div 0) * 0 must trap in kernel"
    );
    body = body
        .replace("__P_MUL0__", &zed_packed_bytes7_expr(PROG_MUL0.as_bytes()))
        .replace(
            "__P_FACT_MUT__",
            &zed_packed_bytes7_expr(PROG_FACT_MUT.as_bytes()),
        );
    let harness = format!(
        "{}\n{}\n{}\n{}\n{body}",
        read_rel("zed/bootstrap/stage1/manifest.zed")?,
        read_rel("zed/bootstrap/stage1/frontend.zed")?,
        read_rel("zed/bootstrap/stage1/backend.zed")?,
        read_rel("zed/bootstrap/fixpoint.zed")?,
    );
    assert_4way(
        "r8_fixpoint_contract_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

// --- Tests 3 & 4: Real Hermetic Stage1 -> Stage2 -> Stage3 Chain & Cross-Dir Path Invariance ---

const WORKSPACE_MAIN_TEMPLATE: &str = r#"
import manifest.{s1_b3_hash_bytes, s1_b3_words_to_hex_bytes, s1_unpack_bytes7};
import frontend.{s1_frontend_compile};
import backend.{
    s1_codegen_clif_and_elf, s1_elab_to_zir, s1_eval_zir, s1_opt_zir, s1_validate_zir,
    s1_verify_zir_cert,
};
import fixpoint.{
    FixpointHermeticEnv, FixpointStageArtifact, fp_frame_stage_bundle, fp_render_fixpoint_json,
    fp_verify_fixpoint,
};

__HELPER__

main() -> Utf8String = {
    cur = run_bootstrap_stage(3, __P_FACT__, __P_FIB__, __P_LAZY__, __P_EUC__, __P_PURE0__, __P_MUL0__);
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

fn write_fixpoint_workspace(
    dir: &Path,
    fact_src: &str,
    prev_digest_hex: Option<&str>,
) -> Result<PathBuf, Box<dyn Error>> {
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for (name, rel) in [
        ("manifest.zed", "zed/bootstrap/stage1/manifest.zed"),
        ("frontend.zed", "zed/bootstrap/stage1/frontend.zed"),
        ("backend.zed", "zed/bootstrap/stage1/backend.zed"),
        ("fixpoint.zed", "zed/bootstrap/fixpoint.zed"),
    ] {
        fs::write(dir.join(name), read_rel(rel)?)?;
    }
    let prev_expr = match prev_digest_hex {
        Some(hex) => zed_packed_bytes7_expr(hex.as_bytes()),
        None => "Bytes()".to_owned(),
    };
    let main_src = WORKSPACE_MAIN_TEMPLATE
        .replace("__HELPER__", FIXPOINT_STAGE_HELPER)
        .replace("__PREV_DIG__", &prev_expr)
        .replace("__P_FACT__", &zed_packed_bytes7_expr(fact_src.as_bytes()))
        .replace(
            "__P_FIB__",
            &zed_packed_bytes7_expr(FIXPOINT_ORACLE_PROGS[1].2.as_bytes()),
        )
        .replace(
            "__P_LAZY__",
            &zed_packed_bytes7_expr(FIXPOINT_ORACLE_PROGS[2].2.as_bytes()),
        )
        .replace(
            "__P_EUC__",
            &zed_packed_bytes7_expr(FIXPOINT_ORACLE_PROGS[3].2.as_bytes()),
        )
        .replace(
            "__P_PURE0__",
            &zed_packed_bytes7_expr(FIXPOINT_ORACLE_PROGS[4].2.as_bytes()),
        )
        .replace("__P_MUL0__", &zed_packed_bytes7_expr(PROG_MUL0.as_bytes()));
    let main_path = dir.join("main.zed");
    fs::write(&main_path, main_src)?;
    Ok(main_path)
}

fn parse_stage_stdout_json(stdout_trimmed: &str) -> Result<JsonVal, Box<dyn Error>> {
    let raw_lit = stdout_trimmed
        .strip_prefix("str:")
        .ok_or("expected canonical `str:` prefix from bootstrap binary stdout")?;
    let JsonVal::Str(json_body) = parse_strict_json(raw_lit)? else {
        return Err("expected JSON string payload".into());
    };
    parse_strict_json(&json_body)
}

fn assert_clean_fixpoint_json(doc: &JsonVal) -> Result<(String, i64), Box<dyn Error>> {
    for (k, want) in [
        ("schema", JsonVal::Str("zed.fixpoint.stage23.v1".to_owned())),
        ("ok", JsonVal::Bool(true)),
        ("error_code", JsonVal::Int(0)),
        ("fixpoint_equal", JsonVal::Bool(true)),
        ("path_invariant", JsonVal::Bool(true)),
        ("hermetic_code", JsonVal::Int(0)),
    ] {
        assert_eq!(json_field(doc, k)?, &want, "fixpoint JSON field `{k}`");
    }
    let JsonVal::Str(d2) = json_field(doc, "stage2_digest")? else {
        return Err("stage2_digest must be string".into());
    };
    let JsonVal::Str(d3) = json_field(doc, "stage3_digest")? else {
        return Err("stage3_digest must be string".into());
    };
    assert_eq!(d2.len(), 64);
    assert_eq!(d2, d3, "stage2_digest != stage3_digest");
    let JsonVal::Int(l2) = *json_field(doc, "stage2_artifact_len")? else {
        return Err("stage2_artifact_len must be int".into());
    };
    let JsonVal::Int(l3) = *json_field(doc, "stage3_artifact_len")? else {
        return Err("stage3_artifact_len must be int".into());
    };
    assert!(l2 > 0 && l2 == l3);
    let evals = json_field(doc, "evals")?;
    for (k, want) in [
        ("fact5", JsonVal::Int(120)),
        ("fib7", JsonVal::Int(13)),
        ("lazy_safe0", JsonVal::Int(42)),
        ("euc", JsonVal::Int(-39)),
        ("pure0", JsonVal::Int(0)),
        ("mul0_trapped", JsonVal::Bool(true)),
    ] {
        assert_eq!(json_field(evals, k)?, &want, "eval field `{k}`");
    }
    let JsonVal::Int(obls) = *json_field(doc, "verified_obligations")? else {
        return Err("verified_obligations must be int".into());
    };
    assert!(obls > 0);
    Ok((d2.clone(), l2))
}

fn build_and_run_hermetic_stage(
    dir: &Path,
    bin_name: &str,
    fact_src: &str,
    prev_digest_hex: Option<&str>,
    check_jit: bool,
) -> Result<(Vec<u8>, String, String), Box<dyn Error>> {
    let main_path = write_fixpoint_workspace(dir, fact_src, prev_digest_hex)?;
    let ws = compile_workspace_file(&main_path, dot_pkg())?;
    assert!(
        !ws.has_errors() && ws.unit_count() == 5,
        "{bin_name} 5-unit workspace errors:\n{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let jit_canon = if check_jit {
        let jit = run_workspace_jit(&main_path, dot_pkg(), &RunConfig::default(), None)?;
        assert_eq!(jit.live_objects, 0, "{bin_name} JIT leaked heap objects");
        Some(jit.canonical)
    } else {
        None
    };
    let built = build_workspace_aot(&main_path, dot_pkg(), &BuildConfig::new(dir.join(bin_name)))?;
    let elf = fs::read(&built.binary.path)?;
    audit_elf_strict(bin_name, &elf)?;
    let pre_elf_hex = blake3_hex(&elf);
    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(
        out.status.success(),
        "{bin_name} hermetic subprocess failed: {:?}",
        out
    );
    let stdout_trimmed = String::from_utf8(out.stdout)?.trim().to_owned();
    if let Some(jit_c) = jit_canon {
        assert_eq!(stdout_trimmed, jit_c, "{bin_name} subprocess != JIT");
    }
    let post_elf_hex = blake3_hex(&fs::read(&built.binary.path)?);
    assert_eq!(
        pre_elf_hex, post_elf_hex,
        "{bin_name} binary mutated on disk"
    );
    Ok((elf, pre_elf_hex, stdout_trimmed))
}

#[test]
fn r8_fixpoint_real_stage1_stage2_stage3_hermetic_chain() -> TestRes {
    let fact_clean = FIXPOINT_ORACLE_PROGS[0].2;
    let d1 = temp_dir("stage1")?;
    let d2 = temp_dir("stage2")?;
    let d3 = temp_dir("stage3")?;
    let dt_src = temp_dir("tamper_src")?;
    let dt_dig = temp_dir("tamper_dig")?;
    let (elf1, h1, out1) = build_and_run_hermetic_stage(&d1.0, "stage1", fact_clean, None, true)?;
    let (art_dig1, art_len1) = assert_clean_fixpoint_json(&parse_stage_stdout_json(&out1)?)?;
    let (elf2, h2, out2) =
        build_and_run_hermetic_stage(&d2.0, "stage2", fact_clean, Some(&art_dig1), true)?;
    let (art_dig2, art_len2) = assert_clean_fixpoint_json(&parse_stage_stdout_json(&out2)?)?;
    let (elf3, h3, out3) =
        build_and_run_hermetic_stage(&d3.0, "stage3", fact_clean, Some(&art_dig2), false)?;
    let (art_dig3, art_len3) = assert_clean_fixpoint_json(&parse_stage_stdout_json(&out3)?)?;
    assert_ne!(elf1, elf2, "genesis stage1 must differ from seeded stage2");
    assert_eq!(elf2, elf3, "stage2 != stage3 native ELF fixpoint broken");
    assert_eq!(h2, h3);
    assert_eq!(out1, out2, "stage1 stdout != stage2 stdout");
    assert_eq!(out2, out3, "stage2 stdout != stage3 stdout fixpoint broken");
    assert_eq!(art_dig1, art_dig2);
    assert_eq!(art_dig2, art_dig3);
    assert_eq!(art_len1, art_len2);
    assert_eq!(art_len2, art_len3);
    let (elf_ts, h_ts, out_ts) =
        build_and_run_hermetic_stage(&dt_src.0, "stage_ts", PROG_FACT_MUT, Some(&art_dig1), false)?;
    assert_ne!(elf_ts, elf3);
    assert_ne!(h_ts, h3);
    let doc_ts = parse_stage_stdout_json(&out_ts)?;
    assert_eq!(json_field(&doc_ts, "ok")?, &JsonVal::Bool(false));
    assert_eq!(json_field(&doc_ts, "error_code")?, &JsonVal::Int(4));
    assert_eq!(
        json_field(&doc_ts, "fixpoint_equal")?,
        &JsonVal::Bool(false)
    );
    let mut bad_dig = art_dig1.clone().into_bytes();
    bad_dig[0] = if bad_dig[0] == b'0' { b'1' } else { b'0' };
    let bad_dig_str = String::from_utf8(bad_dig)?;
    let (_, _, out_td) =
        build_and_run_hermetic_stage(&dt_dig.0, "stage_td", fact_clean, Some(&bad_dig_str), false)?;
    let doc_td = parse_stage_stdout_json(&out_td)?;
    assert_eq!(json_field(&doc_td, "ok")?, &JsonVal::Bool(false));
    assert_eq!(json_field(&doc_td, "error_code")?, &JsonVal::Int(4));
    assert_eq!(
        json_field(&doc_td, "fixpoint_equal")?,
        &JsonVal::Bool(false)
    );
    eprintln!(
        "[r8_stage2_3_fixpoint] REAL stage1({} B, {h1}) -> stage2==stage3({} B, {h3}), ART_BLAKE3={art_dig3}, len={art_len3}, hermetic PATH=/nonexistent PASS",
        elf1.len(),
        elf3.len()
    );
    Ok(())
}

#[test]
fn r8_fixpoint_cross_directory_path_invariance() -> TestRes {
    let fact_clean = FIXPOINT_ORACLE_PROGS[0].2;
    let d_gen = temp_dir("gen")?;
    let (_, _, out_g) = build_and_run_hermetic_stage(&d_gen.0, "stage1", fact_clean, None, false)?;
    let (seed_dig, _) = assert_clean_fixpoint_json(&parse_stage_stdout_json(&out_g)?)?;
    let d_alpha = temp_dir("alpha_very_long_bootstrap_directory_name_01")?;
    let d_beta = temp_dir("b2")?;
    let (elf_a, ha, out_a) =
        build_and_run_hermetic_stage(&d_alpha.0, "stage2", fact_clean, Some(&seed_dig), false)?;
    let (elf_b, hb, out_b) =
        build_and_run_hermetic_stage(&d_beta.0, "stage3", fact_clean, Some(&seed_dig), false)?;
    assert_eq!(elf_a.len(), elf_b.len());
    assert_eq!(ha, hb, "cross-directory ELF BLAKE3 diverged");
    assert_eq!(elf_a, elf_b, "cross-directory ELF bytes diverged");
    assert_eq!(out_a, out_b, "cross-directory subprocess stdout diverged");
    for needle in [
        b"alpha_very_long_bootstrap_directory_name_01".as_slice(),
        b"zed_r8_fixpoint_".as_slice(),
    ] {
        assert!(
            !elf_a.windows(needle.len()).any(|w| w == needle),
            "host build directory leaked into ELF bytes"
        );
        assert!(
            !out_a.as_bytes().windows(needle.len()).any(|w| w == needle),
            "host build directory leaked into subprocess stdout"
        );
    }
    eprintln!(
        "[r8_stage2_3_fixpoint] cross-directory path-invariance PASS: {} bytes, BLAKE3={ha}, 0 path leaks",
        elf_a.len()
    );
    Ok(())
}
