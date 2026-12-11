//! Shared helpers, strict RFC-8259 JSON parser, full 256-bit digest codec,
//! ELF audit, and apples-to-apples 64-program benchmark suite for
//! `r8_equiv_scale_bench`.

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
    SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_hash::Hasher;
use zed_rt::RtContext;
use zed_zir::FuncId;

pub type Res<T> = Result<T, Box<dyn Error>>;
pub type TestRes = Res<()>;

// Pure-Zed framed BLAKE3-256 matching `zed_hash::Hasher::with_domain("esb1") + write_bytes(bs)`.
pub const SELF_B3_FRAMED_FN: &str = r#"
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
    s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(s.a))
};
"#;

// Full pure-Zed self-compiled stage1 pipeline over arbitrary raw source `Bytes`:
// lex -> parse -> resolve -> typecheck -> ZIR -> opt -> verify -> CLIF/ELF -> eval -> 256-bit hash
// of `src || ":" || exit_val_le8`. Returns `(ok_flag, exit_val, hex64_bytes)`.
pub const SELF_PIPELINE_RUN_FN: &str = r#"
self_compile_and_hash_prog(src: Bytes) -> (int, int, Bytes) = {
    fe = s1_frontend_compile(src);
    if !fe.ok { (0, -1, Bytes()) }
    else {
        z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        z1 = s1_opt_zir(z0);
        obls = s1_verify_zir_cert(z1);
        cg = s1_codegen_clif_and_elf(z1, 0, 0);
        ev = s1_eval_zir(z1);
        if obls <= 0 || !cg.ok || !ev[0] {
            (0, -2, Bytes())
        } else {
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
"#;

pub struct TempDirGuard(pub PathBuf);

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

pub fn temp_dir(label: &str) -> Res<TempDirGuard> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_r8_esb_{label}_{}_{id}", std::process::id()));
    fs::create_dir_all(&dir)?;
    Ok(TempDirGuard(dir))
}

pub fn rust_esb1_hex(data: &[u8]) -> String {
    let mut h = Hasher::with_domain("esb1");
    h.write_bytes(data);
    h.finish().to_hex()
}

pub fn rust_prog_result_hex(src: &[u8], exit_val: i64) -> String {
    let mut payload = Vec::with_capacity(src.len() + 9);
    payload.extend_from_slice(src);
    payload.push(b':');
    payload.extend_from_slice(&exit_val.to_le_bytes());
    rust_esb1_hex(&payload)
}

// Decodes ALL 256 bits of a 64-char BLAKE3 hex string into 4 signed 64-bit limbs (zero truncation).
pub fn hex_to_4xi64(hex64: &str) -> Res<[i64; 4]> {
    if hex64.len() != 64 {
        return Err(format!("expected 64-char hex digest, got {}", hex64.len()).into());
    }
    let mut raw = [0u8; 32];
    for (i, slot) in raw.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex64[i * 2..i * 2 + 2], 16)?;
    }
    Ok([
        i64::from_le_bytes([
            raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        ]),
        i64::from_le_bytes([
            raw[8], raw[9], raw[10], raw[11], raw[12], raw[13], raw[14], raw[15],
        ]),
        i64::from_le_bytes([
            raw[16], raw[17], raw[18], raw[19], raw[20], raw[21], raw[22], raw[23],
        ]),
        i64::from_le_bytes([
            raw[24], raw[25], raw[26], raw[27], raw[28], raw[29], raw[30], raw[31],
        ]),
    ])
}

pub fn zed_i64_lit(v: i64) -> String {
    if v == i64::MIN {
        "(-9223372036854775807 - 1)".to_owned()
    } else {
        v.to_string()
    }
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
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(elf_bytes)?.is_empty(), "[{tag}] rpath");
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
                "[{tag}] `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

pub fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        rep.kernel_canonical == rep.jit_pre_pe_canonical
            && rep.jit_pre_pe_canonical == rep.jit_post_pe_canonical
            && rep.jit_post_pe_canonical == rep.aot_canonical
            && rep.aot_canonical == want
            && rep.max_check_executions <= 1
            && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] 4-way mismatch: aot={} want={want}",
        rep.aot_canonical
    );
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    let dir = temp_dir(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(dir.0.join("aot_bin")))?;
    audit_elf_strict(tag, &fs::read(&built.binary.path)?)?;
    eprintln!(
        "[r8_equiv_scale_bench] `{tag}` 4-way OK: stripped_aot={} B",
        rep.aot_size_bytes
    );
    Ok(())
}

pub fn compile_unit_and_fids(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Res<(CompiledUnit, AtomTable, Vec<FuncId>)> {
    compile_unit_and_fids_with_mode(tag, src, names, SyntaxMode::Legacy)
}

pub fn compile_unit_and_fids_with_mode(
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
    let rmod = &unit
        .residual()
        .ok_or("missing residual ZIR")?
        .residual_module;
    let mut ids = Vec::with_capacity(names.len());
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
        ids.push(fid);
    }
    let atoms = AtomTable::from_interner(&mut unit.interner);
    Ok((unit, atoms, ids))
}

pub fn jit_from_unit(unit: &CompiledUnit, atoms: AtomTable) -> Res<JitModule> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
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

pub fn self_compiled_esb1_hex(
    jit: &JitModule,
    fn_hash: FuncId,
    ctx: &mut RtContext,
    payload: &[u8],
) -> Res<String> {
    let before = ctx.heap.live_objects();
    let arg = ctx.heap.alloc_bytes_owned(payload)?;
    let out_word = jit.call_func_owned(fn_hash, ctx, &[&arg])?;
    let hex_str =
        std::str::from_utf8(ctx.heap.inspect_bytes(out_word.as_ref(&ctx.heap)?)?)?.to_owned();
    ctx.heap
        .release(out_word)
        .map_err(|e| format!("release out: {e}"))?;
    ctx.heap
        .release(arg)
        .map_err(|e| format!("release arg: {e}"))?;
    assert_eq!(ctx.heap.live_objects(), before);
    Ok(hex_str)
}

pub fn self_compile_and_run_prog(
    jit: &JitModule,
    fn_run: FuncId,
    ctx: &mut RtContext,
    src: &[u8],
) -> Res<(bool, i64, String)> {
    let before = ctx.heap.live_objects();
    let arg = ctx.heap.alloc_bytes_owned(src)?;
    let out_word = jit.call_func_owned(fn_run, ctx, &[&arg])?;
    let parsed = {
        let items = ctx.heap.inspect_tuple_items(out_word.as_ref(&ctx.heap)?)?;
        let ok = items[0].as_int() == Some(1);
        let val = items[1].as_int().ok_or("expected int exit_val")?;
        let hex = std::str::from_utf8(ctx.heap.inspect_bytes(items[2])?)?.to_owned();
        (ok, val, hex)
    };
    ctx.heap
        .release(out_word)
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
    fn ws(&mut self) {
        while self.src.get(self.pos).is_some_and(u8::is_ascii_whitespace) {
            self.pos += 1;
        }
    }

    fn eat(&mut self, ch: u8) -> bool {
        self.ws();
        let hit = self.src.get(self.pos) == Some(&ch);
        if hit {
            self.pos += 1;
        }
        hit
    }

    fn sep(&mut self, close: u8) -> Res<bool> {
        if self.eat(close) {
            Ok(true)
        } else if self.eat(b',') {
            Ok(false)
        } else {
            Err(format!("expected ',' or '{}'", close as char).into())
        }
    }

    fn esc(&mut self) -> Res<char> {
        let e = *self.src.get(self.pos).ok_or("eof")?;
        self.pos += 1;
        match e {
            b'"' | b'\\' | b'/' => Ok(e as char),
            b'b' => Ok('\u{0008}'),
            b'f' => Ok('\u{000C}'),
            b'n' => Ok('\n'),
            b'r' => Ok('\r'),
            b't' => Ok('\t'),
            b'u' => {
                let s = self.src.get(self.pos..self.pos + 4).ok_or("bad \\u")?;
                self.pos += 4;
                char::from_u32(u32::from_str_radix(std::str::from_utf8(s)?, 16)?)
                    .ok_or_else(|| "bad scalar".into())
            }
            _ => Err(format!("bad escape \\{}", e as char).into()),
        }
    }

    fn str_lit(&mut self) -> Res<String> {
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
                return Err("unescaped ctrl".into());
            }
            out.push(if b == b'\\' { self.esc()? } else { b as char });
        }
        Err("unterminated str".into())
    }

    fn val(&mut self) -> Res<JsonVal> {
        self.ws();
        match *self.src.get(self.pos).ok_or("eof")? {
            b'"' => Ok(JsonVal::Str(self.str_lit()?)),
            b'{' => self.obj(),
            b'[' => self.arr(),
            b't' if self.src[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(JsonVal::Bool(true))
            }
            b'f' if self.src[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(JsonVal::Bool(false))
            }
            b'-' | b'0'..=b'9' => {
                let st = self.pos;
                if self.src.get(self.pos) == Some(&b'-') {
                    self.pos += 1;
                }
                while self.src.get(self.pos).is_some_and(u8::is_ascii_digit) {
                    self.pos += 1;
                }
                Ok(JsonVal::Int(
                    std::str::from_utf8(&self.src[st..self.pos])?.parse()?,
                ))
            }
            b => Err(format!("bad json byte {b}").into()),
        }
    }

    fn arr(&mut self) -> Res<JsonVal> {
        self.pos += 1;
        let mut items = Vec::new();
        if !self.eat(b']') {
            loop {
                items.push(self.val()?);
                if self.sep(b']')? {
                    break;
                }
            }
        }
        Ok(JsonVal::Arr(items))
    }

    fn obj(&mut self) -> Res<JsonVal> {
        self.pos += 1;
        let mut entries = Vec::new();
        if !self.eat(b'}') {
            loop {
                self.ws();
                let k = self.str_lit()?;
                if !self.eat(b':') {
                    return Err("expected ':'".into());
                }
                entries.push((k, self.val()?));
                if self.sep(b'}')? {
                    break;
                }
            }
        }
        Ok(JsonVal::Obj(entries))
    }
}

pub fn parse_strict_json(text: &str) -> Res<JsonVal> {
    let mut p = JsonParser {
        src: text.as_bytes(),
        pos: 0,
    };
    let val = p.val()?;
    p.ws();
    (p.pos == p.src.len())
        .then_some(val)
        .ok_or_else(|| "trailing JSON".into())
}

pub fn json_field<'a>(obj: &'a JsonVal, key: &str) -> Res<&'a JsonVal> {
    let JsonVal::Obj(es) = obj else {
        return Err("expected JSON object".into());
    };
    es.iter()
        .find_map(|(k, v)| (k == key).then_some(v))
        .ok_or_else(|| format!("missing `{key}`").into())
}

pub fn json_int(obj: &JsonVal, key: &str) -> Res<i64> {
    match *json_field(obj, key)? {
        JsonVal::Int(v) => Ok(v),
        _ => Err(format!("`{key}` not int").into()),
    }
}

pub fn parse_canon_json_str(canon: &str) -> Res<JsonVal> {
    let raw = canon.strip_prefix("str:").ok_or("expected `str:` prefix")?;
    let JsonVal::Str(body) = parse_strict_json(raw)? else {
        return Err("not JSON str".into());
    };
    parse_strict_json(&body)
}
