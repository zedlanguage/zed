//! Shared helpers, strict RFC-8259 JSON parser, full 256-bit digest codec,
//! standalone `< 1 MB` ELF audit, and diverse 64-program native-codegen benchmark
//! generator for `r8_equiv_scale_bench`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_hash::Hasher;

pub type Res<T> = Result<T, Box<dyn Error>>;
pub type TestRes = Res<()>;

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

pub fn temp_dir(label: &str) -> Res<TempDirGuard> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_r8_esb_{label}_{}_{id}", std::process::id()));
    fs::create_dir_all(&dir)?;
    Ok(TempDirGuard(fs::canonicalize(&dir)?))
}

pub fn blake3_esb_hex(domain: &str, data: &[u8]) -> String {
    let mut h = Hasher::with_domain(domain);
    h.write_bytes(data);
    h.finish().to_hex()
}

pub fn prog_result_hex(tag: &str, exit_val: i64) -> String {
    let mut payload = Vec::with_capacity(tag.len() + 9);
    payload.extend_from_slice(tag.as_bytes());
    payload.push(b':');
    payload.extend_from_slice(&exit_val.to_le_bytes());
    blake3_esb_hex("esb_hw_v2", &payload)
}

/// Decodes ALL 256 bits of a 64-char BLAKE3 hex string into 4 signed 64-bit limbs.
pub fn hex_to_4xi64(hex64: &str) -> Res<[i64; 4]> {
    if hex64.len() != 64 {
        return Err(format!("expected 64-char hex digest, got {}", hex64.len()).into());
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

pub fn zed_i64_lit(v: i64) -> String {
    if v == i64::MIN {
        "(-9223372036854775807 - 1)".to_owned()
    } else {
        v.to_string()
    }
}

pub fn bytes_lit(bytes: &[u8]) -> String {
    let parts: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("Bytes({})", parts.join(", "))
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

/// Builds 64 distinct multi-function real Zed compilation units exercising loops, structs,
/// recursion, arrays, `for` comprehensions, SSE2 `f64`, closures, and `is` intervals.
pub fn build_64_real_codegen_units() -> Vec<(String, String, bool)> {
    (0..64i64)
        .map(|i| {
            let k = i / 8;
            let (src, needs_rt) = match i % 8 {
                0 => (
                    format!(
                        "SCALE_{i} = {};\n\
                         mix_{i}(a: int, b: int) -> int = (a + b) * SCALE_{i} + bitXor(a, b);\n\
                         sum_loop_{i}(n: int) -> int = loop j {{ initial .acc = 0; while j <= n; acc' = acc + mix_{i}(j, {}); }}.acc;\n\
                         main() -> int = sum_loop_{i}({});\n",
                        3 + k,
                        5 + k,
                        12 + (k * 3)
                    ),
                    false,
                ),
                1 => (
                    format!(
                        "fib_{i}(n: int) -> int = if n <= 1 then n else fib_{i}(n - 1) + fib_{i}(n - 2);\n\
                         tail_{i}(n: int, acc: int) -> int = if n <= 0 then acc else tail_{i}(n - 1, acc + n * 2);\n\
                         main() -> int = fib_{i}({}) + tail_{i}({}, 0);\n",
                        8 + (k % 5),
                        20 + i
                    ),
                    false,
                ),
                2 => (
                    format!(
                        "struct Pair_{i} {{ x: int, y: int }}\n\
                         step_{i}(p: Pair_{i}, d: int) -> Pair_{i} = p with {{ x = p.x + d, y = p.y * 2 + 1 }};\n\
                         run_{i}(n: int) -> int = loop t {{ initial p: Pair_{i} = Pair_{i}(x: {}, y: 1); while t < n; p' = step_{i}(p, t + 1); p.x + p.y }};\n\
                         main() -> int = run_{i}({});\n",
                        i + 2,
                        4 + (k % 4)
                    ),
                    false,
                ),
                3 => (
                    format!(
                        "type Res_{i} = #ok(int) | #err(int);\n\
                         safe_{i}(a: int, b: int) -> Res_{i} = if b <= 0 then #err(-7) else #ok(a div b + a mod b);\n\
                         score_{i}(r: Res_{i}) -> int = match r {{ #ok(v) -> v * 3 + 1, #err(e) -> e }};\n\
                         main() -> int = score_{i}(safe_{i}({}, {})) + score_{i}(safe_{i}(11, 0));\n",
                        40 + i * 3,
                        3 + (k % 5)
                    ),
                    false,
                ),
                4 => (
                    format!(
                        "sum_arr_{i}(xs: [int]) -> int = loop j {{ initial .acc = 0; while j < xs.len; acc' = acc + (xs[j] else #outOfBounds -> 0); }}.acc;\n\
                         main() -> int {{ a = for x in 1..={} where x mod 2 == 1 {{ x * x + {} }}; sum_arr_{i}(a) }}\n",
                        9 + (k % 5),
                        i + 1
                    ),
                    true,
                ),
                5 => (
                    format!(
                        "poly_{i}(x: f64, c: f64) -> f64 {{ a = x * x + c; b = a / 2.0 - 0.5; if b > 0.0 then b * 4.0 else 0.0 }}\n\
                         main() -> int {{ r = poly_{i}(f64({}), 1.25); int(r * 10.0) else #notFinite -> -1 }}\n",
                        3 + (k % 6)
                    ),
                    false,
                ),
                6 => (
                    format!(
                        "apply2_{i}(f: (int) -> int, x: int) -> int = f(f(x));\n\
                         main() -> int {{ bias = {}; bump = (v: int) -> v * 2 + bias; apply2_{i}(bump, {}) }}\n",
                        3 + k,
                        2 + (i % 7)
                    ),
                    true,
                ),
                _ => (
                    format!(
                        "bucket_{i}(x: int) -> int = if x is int[0..=4, 10..<15] then x * 10 + 1 else if x is not int[-5..=20] then 99 else x + 2;\n\
                         main() -> int = bucket_{i}({}) + bucket_{i}(12) + bucket_{i}(25);\n",
                        k % 8
                    ),
                    false,
                ),
            };
            (format!("bench_u{i:02}.zed"), src, needs_rt)
        })
        .collect()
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
