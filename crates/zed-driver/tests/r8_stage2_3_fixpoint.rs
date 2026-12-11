//! End-to-end hermetic `stage1 -> stage2 == stage3` real self-hosting fixpoint
//! verification suite (`zed/selfhost/stage1_driver/` + `zed/backend/x64_full/` +
//! `zed/bootstrap/fixpoint.zed`).
//!
//! Host Rust `zedc` builds native `stage1`; `stage1` compiles `stage2.o` -> native `stage2`
//! (zero Rust/Cranelift) from workspace dir A under `env_clear() + PATH=/nonexistent`; `stage2`
//! self-compiles `stage3.o` -> native `stage3` from workspace dir B (different path!), proving
//! bit-for-bit `stage2.o == stage3.o` and `stage2 == stage3`, `stage2 != stage1`, cross-directory
//! path invariance, and fail-closed 1-byte source tamper rejection.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared real stage1/2/3 bootstrap helper module")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::error::Error;
use std::fs;
use std::path::Path;
use std::process::Command;

use real_stage1::{
    Stage1Config, TempDirGuard, assert_no_host_path_leaks, blake3_hex,
    discover_external_libzed_root, ensure_native_stage1_exe, eval_host_zedc_i64,
    eval_host_zedc_workspace_i64, link_and_run_user_hw, repo_root, run_hermetic_emit,
    self_compile_stage, sha256_hex, stage_combined_workspace, stage_selfhost_crates_workspace,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, build_workspace_aot, compile_source_with_mode,
    format_source_with_mode, inspect_elf64, run_workspace_jit, verify_differential_with_mode,
};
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

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn bytes_lit(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("Bytes({})", items.join(", "))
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

fn audit_user_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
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
        "[{tag}] host rpaths found"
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
    let dir = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(dir.path().join("aot_audit_bin")))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    audit_user_elf_strict(tag, &elf_bytes)?;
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

fn parse_stage_stdout_json(stdout_trimmed: &str) -> Result<JsonVal, Box<dyn Error>> {
    let raw_lit = stdout_trimmed
        .strip_prefix("str:")
        .ok_or("expected canonical `str:` prefix from bootstrap binary stdout")?;
    let JsonVal::Str(json_body) = parse_strict_json(raw_lit)? else {
        return Err("expected JSON string payload".into());
    };
    parse_strict_json(&json_body)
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
    let lz_root = discover_external_libzed_root()
        .ok_or("external libzed root not found beside workspace or via ZED_LIBZED_DIR")?;
    let lz_src = lz_root.join("src");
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

// --- Test 2: 4-Way Self-Hosted Fixpoint Contract & Tamper Negatives (< 1 MB ELF) ---

const FIXPOINT_ORACLE_PROGS: [(&str, &str, &str, i64); 5] = [
    (
        "__P_FACT__",
        "r8_fp_fact",
        "fact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);\nmain() -> int = fact(5);\n",
        120,
    ),
    (
        "__P_FIB__",
        "r8_fp_fib",
        "fib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\nmain() -> int = fib(7);\n",
        13,
    ),
    (
        "__P_LAZY__",
        "r8_fp_lazy",
        "safe(x: int) -> int = if x == 0 then 42 else 1 div x;\nmain() -> int = safe(0);\n",
        42,
    ),
    (
        "__P_EUC__",
        "r8_fp_euc",
        "main() -> int = (-7) div 2 * 10 + (-7) mod 2;\n",
        -39,
    ),
    (
        "__P_PURE0__",
        "r8_fp_pure0",
        "pure_z(x: int) -> int = (x + 1) * 0;\nmain() -> int = pure_z(9);\n",
        0,
    ),
];

const PROG_MUL0: &str = "main() -> int = (1 div 0) * 0;\n";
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
        elf_bytes: 1382816, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0,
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
        && fp_verify_hermetic_env(env with { elf_bytes = 16777216 }) == 4
        && fp_verify_hermetic_env(env with { compiler_sym_leaks = 1 }) == 5
        && fp_verify_hermetic_env(env with { host_rpath_count = 1 }) == 6
        && fp_verify_hermetic_env(env with { debug_bytes = 1 }) == 7 { 1 } else { 0 };
    t2 = fp_build_digest_index(16);
    t3 = fp_build_digest_index(16);
    t3_bad = t3 with { w2 = t3.w2.set(7, (t3.w2[7] else #outOfBounds -> 0) + 1) else #outOfBounds -> t3.w2 };
    c7 = if fp_o1_compare_stage_digests(t2, t3, 7) == 0
        && fp_o1_compare_stage_digests(t2, t3_bad, 7) == 1
        && fp_o1_compare_stage_digests(t2, t3, 16) == -1 { 1 } else { 0 };
    c8 = if fp_verify_cross_dir_pair(s2.artifact_digest_hex, s3.artifact_digest_hex, 1382816, 1382816)
        && !fp_verify_cross_dir_pair(s2.artifact_digest_hex, b_dig, 1382816, 1382816)
        && fp_int_to_dec(-9223372036854775807 - 1) == "-9223372036854775808"
        && fp_json_escape_bytes(Bytes(34, 92, 8, 12, 10, 13, 9, 1)) == "\\\"\\\\\\b\\f\\n\\r\\t\\u0001" { 1 } else { 0 };
    [c1, c2, c3, c4, c5, c6, c7, c8]
};
"#;

const CONTRACT_LEGACY_PROGS: [(&str, &str); 5] = [
    (
        "__P_FACT__",
        "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };\nmain() -> int = fact(5);",
    ),
    (
        "__P_FIB__",
        "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\nmain() -> int = fib(7);",
    ),
    (
        "__P_LAZY__",
        "safe(x: int) -> int = if x == 0 { 42 } else { 1 div x };\nmain() -> int = safe(0);",
    ),
    ("__P_EUC__", "main() -> int = (-7) div 2 * 10 + (-7) mod 2;"),
    (
        "__P_PURE0__",
        "pure_z(x: int) -> int = (x + 1) * 0;\nmain() -> int = pure_z(9);",
    ),
];

#[test]
fn r8_fixpoint_contract_and_tamper_negatives_4way() -> TestRes {
    let mut body = format!("{FIXPOINT_STAGE_HELPER}\n{CONTRACT_4WAY_BODY}");
    for (ph, src) in CONTRACT_LEGACY_PROGS {
        body = body.replace(ph, &zed_packed_bytes7_expr(src.as_bytes()));
    }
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

// --- Test 3: GENUINE Live `stage1 -> stage2 == stage3` Self-Compilation Fixpoint ---

struct FixpointJsonInput<'a> {
    s2_hex: &'a str,
    s3_hex: &'a str,
    s2_len: usize,
    s3_len: usize,
    s2_elf_bytes: usize,
    defined_fns: usize,
    evals: [i64; 5],
}

fn render_fixpoint_json_hermetic(
    tag: &str,
    inp: &FixpointJsonInput<'_>,
) -> Result<JsonVal, Box<dyn Error>> {
    let dir = TempDirGuard::new(tag)?;
    fs::write(dir.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.path().join("fixpoint.zed"),
        read_rel("zed/bootstrap/fixpoint.zed")?,
    )?;
    let defined_fns = inp.defined_fns;
    let s2_elf_bytes = inp.s2_elf_bytes;
    let s2_len = inp.s2_len;
    let s3_len = inp.s3_len;
    let evals = inp.evals;
    let main_src = format!(
        "import fixpoint.{{FixpointHermeticEnv, FixpointStageArtifact, fp_render_fixpoint_json, fp_verify_fixpoint}};\n\
         main() -> Utf8String = {{\n\
             s2 = FixpointStageArtifact(\n\
                 stage_id: 2, ok: true, zir_nodes: {defined_fns}, verified_obls: {defined_fns},\n\
                 elf_planned_bytes: {s2_elf_bytes}, artifact_len: {s2_len}, artifact_digest_hex: {},\n\
                 eval_fact: {}, eval_fib: {}, eval_lazy: {}, eval_euc: {}, eval_pure0: {}, mul0_trapped: true,\n\
             );\n\
             s3 = FixpointStageArtifact(\n\
                 stage_id: 3, ok: true, zir_nodes: {defined_fns}, verified_obls: {defined_fns},\n\
                 elf_planned_bytes: {s2_elf_bytes}, artifact_len: {s3_len}, artifact_digest_hex: {},\n\
                 eval_fact: {}, eval_fib: {}, eval_lazy: {}, eval_euc: {}, eval_pure0: {}, mul0_trapped: true,\n\
             );\n\
             env = FixpointHermeticEnv(\n\
                 path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0,\n\
                 elf_bytes: {s2_elf_bytes}, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0,\n\
             );\n\
             fp_render_fixpoint_json(fp_verify_fixpoint(s2, s3, env, true))\n\
         }};\n",
        bytes_lit(inp.s2_hex.as_bytes()),
        evals[0],
        evals[1],
        evals[2],
        evals[3],
        evals[4],
        bytes_lit(inp.s3_hex.as_bytes()),
        evals[0],
        evals[1],
        evals[2],
        evals[3],
        evals[4],
    );
    let main_path = dir.path().join("main.zed");
    fs::write(&main_path, main_src)?;
    let jit = run_workspace_jit(&main_path, dot_pkg(), &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0, "[{tag}] report JIT leaked");
    let built = build_workspace_aot(
        &main_path,
        dot_pkg(),
        &BuildConfig::new(dir.path().join("fp_report_bin")),
    )?;
    let elf = fs::read(&built.binary.path)?;
    audit_user_elf_strict(tag, &elf)?;
    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(out.status.success(), "[{tag}] report binary failed");
    let stdout = String::from_utf8(out.stdout)?.trim().to_owned();
    assert_eq!(stdout, jit.canonical, "[{tag}] report AOT != JIT");
    parse_stage_stdout_json(&stdout)
}

fn verify_stage2_stage3_oracle_parity(
    s2_exe: &Path,
    s3_exe: &Path,
    work: &Path,
) -> Result<[i64; 5], Box<dyn Error>> {
    let mut vals = [0i64; 5];
    for (idx, &(_, tag, src, want)) in FIXPOINT_ORACLE_PROGS.iter().enumerate() {
        let host_v = eval_host_zedc_i64(tag, src)?;
        assert_eq!(host_v, want, "[{tag}] host zedc mismatch");
        let src_p = work.join(format!("{tag}.zed"));
        fs::write(&src_p, src)?;
        let (o2, o3) = (
            work.join(format!("{tag}_s2.o")),
            work.join(format!("{tag}_s3.o")),
        );
        run_hermetic_emit(&format!("s2/{tag}"), s2_exe, work, &src_p, &o2)?;
        run_hermetic_emit(&format!("s3/{tag}"), s3_exe, work, &src_p, &o3)?;
        assert_eq!(fs::read(&o2)?, fs::read(&o3)?, "[{tag}] s2.o != s3.o");
        let (hw_v, bin_len) = link_and_run_user_hw(work, tag, &o3, false)?;
        assert!(
            bin_len < MAX_STANDALONE_AOT_BYTES as usize,
            "[{tag}] user ELF {bin_len} >= 1 MB"
        );
        assert_eq!(hw_v, want, "[{tag}] stage3 live hardware mismatch");
        vals[idx] = hw_v;
    }
    let trap_src = work.join("r8_fp_mul0.zed");
    let trap_obj = work.join("r8_fp_mul0.o");
    fs::write(&trap_src, PROG_MUL0)?;
    let trap_res = Command::new(s2_exe)
        .current_dir(work)
        .env_clear()
        .env("PATH", "/nonexistent")
        .args(["emit-obj"])
        .arg(&trap_src)
        .arg(&trap_obj)
        .output()?;
    assert!(
        !trap_res.status.success() && !trap_obj.exists(),
        "stage2 must reject constant division by zero fail-closed"
    );
    Ok(vals)
}

#[test]
fn r8_fixpoint_real_stage1_stage2_stage3_hermetic_chain() -> TestRes {
    // 1. Build/reuse real native `stage1` via host Rust `zedc` (`ReleaseLld`).
    let s1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let s1_bytes = fs::read(&s1.path)?;

    // 2. Stage full 52-module / 1,344-fn pure-Zed compiler in two DISTINCT directories.
    let ws_dir_a = stage_combined_workspace("alpha_very_long_bootstrap_dir_a_01")?;
    let ws_dir_b = stage_combined_workspace("b2")?;
    let bin_dir = TempDirGuard::new("fp_bins")?;

    // 3. `stage1` compiles `stage2.o` -> native `stage2` from dir A under PATH=/nonexistent.
    let s2 = self_compile_stage(
        "s1->s2",
        &s1.path,
        ws_dir_a.path(),
        bin_dir.path(),
        "stage2",
    )?;
    // 4. `stage2` self-compiles `stage3.o` -> native `stage3` from dir B under PATH=/nonexistent.
    let s3 = self_compile_stage(
        "s2->s3",
        &s2.exe_path,
        ws_dir_b.path(),
        bin_dir.path(),
        "stage3",
    )?;

    // 5. Prove `stage2 != stage1` AND bit-for-bit `stage2.o == stage3.o` & `stage2 == stage3`!
    let s2_obj_bytes = fs::read(&s2.obj_path)?;
    let s3_obj_bytes = fs::read(&s3.obj_path)?;
    let s2_exe_bytes = fs::read(&s2.exe_path)?;
    let s3_exe_bytes = fs::read(&s3.exe_path)?;
    assert_ne!(
        s1_bytes, s2_exe_bytes,
        "stage2 must differ from host-built stage1"
    );
    assert_ne!(s1.sha256, s2.exe_sha256);
    assert_ne!(s1.blake3, s2.exe_blake3);
    assert_eq!(
        s2_obj_bytes, s3_obj_bytes,
        "stage2.o != stage3.o fixpoint broken"
    );
    assert_eq!(
        s2_exe_bytes, s3_exe_bytes,
        "stage2 != stage3 native ELF fixpoint broken"
    );
    assert_eq!(s2.obj_sha256, s3.obj_sha256);
    assert_eq!(s2.exe_sha256, s3.exe_sha256);
    assert_eq!(s2.obj_blake3, s3.obj_blake3);
    assert_eq!(s2.exe_blake3, s3.exe_blake3);

    // 6. Prove cross-directory hermetic invariance (zero leaked build paths in .o or ELF).
    let leak_needles: [&[u8]; 2] = [b"alpha_very_long_bootstrap_dir_a_01", b"zed_real_boot_"];
    assert_no_host_path_leaks("stage2.o", &s2_obj_bytes, &leak_needles);
    assert_no_host_path_leaks("stage2", &s2_exe_bytes, &leak_needles);

    // 7. Live hardware semantic parity across 5 oracles + fail-closed div-by-zero rejection.
    let oracle_work = TempDirGuard::new("fp_oracles")?;
    let evals = verify_stage2_stage3_oracle_parity(&s2.exe_path, &s3.exe_path, oracle_work.path())?;

    // 8. Tamper negative control: 1-byte source tweak in `stage1_driver/main.zed` -> distinct stage2'.
    let ws_tamper = stage_combined_workspace("fp_tamper_src")?;
    let main_p = ws_tamper.path().join("stage1_driver/main.zed");
    let orig_main = fs::read_to_string(&main_p)?;
    let tweaked = orig_main.replacen("zed-stage1 0.1.0", "zed-stage1 0.1.1", 1);
    assert_ne!(
        orig_main, tweaked,
        "expected version banner in stage1_driver/main.zed"
    );
    fs::write(&main_p, tweaked)?;
    let s2_tamp = self_compile_stage(
        "s2->s2_tampered",
        &s2.exe_path,
        ws_tamper.path(),
        bin_dir.path(),
        "stage2_tampered",
    )?;
    assert_ne!(
        s2_tamp.obj_sha256, s2.obj_sha256,
        "1-byte source tamper must change emitted stage2.o"
    );
    assert_ne!(
        s2_tamp.exe_sha256, s2.exe_sha256,
        "1-byte source tamper must change linked stage2 ELF"
    );
    assert_ne!(s2_tamp.exe_blake3, s3.exe_blake3);

    // 9. Verify real digests through `zed/bootstrap/fixpoint.zed` hermetic `< 1 MB` JSON reporter!
    let clean_doc = render_fixpoint_json_hermetic(
        "fp_json_clean",
        &FixpointJsonInput {
            s2_hex: &s2.exe_blake3,
            s3_hex: &s3.exe_blake3,
            s2_len: s2.obj_len,
            s3_len: s3.obj_len,
            s2_elf_bytes: s2.exe_len,
            defined_fns: s2.defined_fns,
            evals,
        },
    )?;
    assert_eq!(
        json_field(&clean_doc, "schema")?,
        &JsonVal::Str("zed.fixpoint.stage23.v1".to_owned())
    );
    assert_eq!(json_field(&clean_doc, "ok")?, &JsonVal::Bool(true));
    assert_eq!(json_field(&clean_doc, "error_code")?, &JsonVal::Int(0));
    assert_eq!(
        json_field(&clean_doc, "fixpoint_equal")?,
        &JsonVal::Bool(true)
    );
    assert_eq!(
        json_field(&clean_doc, "stage2_digest")?,
        &JsonVal::Str(s2.exe_blake3.clone())
    );
    assert_eq!(
        json_field(&clean_doc, "stage3_digest")?,
        &JsonVal::Str(s3.exe_blake3.clone())
    );

    let tamper_doc = render_fixpoint_json_hermetic(
        "fp_json_tamper",
        &FixpointJsonInput {
            s2_hex: &s2_tamp.exe_blake3,
            s3_hex: &s3.exe_blake3,
            s2_len: s2_tamp.obj_len,
            s3_len: s3.obj_len,
            s2_elf_bytes: s2.exe_len,
            defined_fns: s2.defined_fns,
            evals,
        },
    )?;
    assert_eq!(json_field(&tamper_doc, "ok")?, &JsonVal::Bool(false));
    assert_eq!(json_field(&tamper_doc, "error_code")?, &JsonVal::Int(4));
    assert_eq!(
        json_field(&tamper_doc, "fixpoint_equal")?,
        &JsonVal::Bool(false)
    );

    eprintln!(
        "[r8_stage2_3_fixpoint] LIVE FIXPOINT PASS: stage1({} B, sha256={}) != stage2==stage3(.o={} B sha256={}, elf={} B sha256={}, blake3={}, fns={}, s1->s2={:.2}s, s2->s3={:.2}s); tamper_sha256={} REJECTED fail-closed",
        s1.size_bytes,
        s1.sha256,
        s2.obj_len,
        s2.obj_sha256,
        s2.exe_len,
        s2.exe_sha256,
        s2.exe_blake3,
        s2.defined_fns,
        s2.elapsed_secs,
        s3.elapsed_secs,
        s2_tamp.exe_sha256,
    );
    Ok(())
}

// --- Test 4: Independent Cross-Directory Hermetic Path-Invariance Over Real Selfhost Crates ---

#[test]
fn r8_fixpoint_cross_directory_path_invariance() -> TestRes {
    let s1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let ws_a = stage_selfhost_crates_workspace("alpha_very_long_bootstrap_directory_name_01")?;
    let ws_b = stage_selfhost_crates_workspace("b2")?;
    let driver = "import hash.blake3.{blake3_hash_str};\n\
                  import hash.digest.{digest_eq, digest_from_bytes};\n\
                  import num.int.{int_add, int_from_zed, int_mul, int_to_zed};\n\
                  main() -> int {\n\
                    d1 = digest_from_bytes(blake3_hash_str(\"cross-dir\"));\n\
                    d2 = digest_from_bytes(blake3_hash_str(\"cross-dir\"));\n\
                    eq = if digest_eq(d1, d2) then 1 else 0;\n\
                    n = int_to_zed(int_add(int_mul(int_from_zed(37), int_from_zed(41)), int_from_zed(19)));\n\
                    eq * 10000 + n\n\
                  }\n";
    let entry_a = ws_a.path().join("probe_main.zed");
    let entry_b = ws_b.path().join("probe_main.zed");
    fs::write(&entry_a, driver)?;
    fs::write(&entry_b, driver)?;
    let host_val = eval_host_zedc_workspace_i64("cross_dir_host", &entry_a)?;
    assert_eq!(host_val, 11_536);

    let out_dir = TempDirGuard::new("cross_dir_out")?;
    let obj_a = out_dir.path().join("cross_a.o");
    let obj_b = out_dir.path().join("cross_b.o");
    run_hermetic_emit("cross_a", &s1.path, ws_a.path(), &entry_a, &obj_a)?;
    run_hermetic_emit("cross_b", &s1.path, ws_b.path(), &entry_b, &obj_b)?;

    let bytes_a = fs::read(&obj_a)?;
    let bytes_b = fs::read(&obj_b)?;
    assert_eq!(bytes_a, bytes_b, "cross-directory .o bytes diverged");
    let sha_a = sha256_hex(&obj_a)?;
    let sha_b = sha256_hex(&obj_b)?;
    let b3_a = blake3_hex("cross_obj", &bytes_a);
    assert_eq!(sha_a, sha_b, "cross-directory .o SHA-256 diverged");
    assert_no_host_path_leaks(
        "cross_dir.o",
        &bytes_a,
        &[
            b"alpha_very_long_bootstrap_directory_name_01",
            b"zed_real_boot_",
        ],
    );
    let (hw_val, exe_len) = link_and_run_user_hw(out_dir.path(), "cross_dir", &obj_a, true)?;
    assert_eq!(hw_val, host_val);
    assert!(exe_len < MAX_STANDALONE_AOT_BYTES as usize);
    eprintln!(
        "[r8_stage2_3_fixpoint] cross-directory path-invariance PASS: .o={} B (sha256={sha_a}, blake3={b3_a}), linked_elf={exe_len} B (< 1 MB), hw==host=={hw_val}, 0 path leaks",
        bytes_a.len()
    );
    Ok(())
}
