//! Regression suite for Wasm WASI Preview 2 Canonical ABI imports, arena no-op
//! `free` semantics, Browser Zed0 Euclidean division & checked signed overflow,
//! and real V8-validatable Wasm benchmark module outputs.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode, word_to_kernel,
};
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};

type TestRes = Result<(), Box<dyn Error>>;

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(p)?)
}

fn compile_bundle(name: &str, files: &[&str]) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let mut src = String::new();
    for rel in files {
        src.push_str(&read_zed(rel)?);
        src.push('\n');
    }
    let unit =
        compile_source_with_mode(name, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{name}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn call_byte_vec(
    unit: &CompiledUnit,
    jit: &JitModule,
    fn_name: &str,
    args: &[Word],
) -> Result<Vec<u8>, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}`"))?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned: Vec<OwnedWord> = args
        .iter()
        .map(|&w| OwnedWord::from_scalar(w))
        .collect::<Result<Vec<_>, _>>()?;
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    for a in owned {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] heap leak");
    let Value::Tuple(items) = &val else {
        return Err(format!("`{fn_name}` did not return byte Vec, got {val:?}").into());
    };
    let mut bytes = Vec::with_capacity(items.len());
    for elem in items {
        let Value::Int(n) = elem else {
            return Err(format!("`{fn_name}` non-int byte element").into());
        };
        let b = n
            .to_i64()
            .and_then(|v| u8::try_from(v).ok())
            .ok_or("byte out of 0..=255 range")?;
        bytes.push(b);
    }
    Ok(bytes)
}

fn read_uleb(bytes: &[u8], pos: &mut usize) -> Result<usize, Box<dyn Error>> {
    let mut val = 0_usize;
    let mut shift = 0_u32;
    loop {
        let b = *bytes.get(*pos).ok_or("truncated uleb128")?;
        *pos += 1;
        val |= usize::from(b & 0x7f) << shift;
        if (b & 0x80) == 0 {
            return Ok(val);
        }
        shift += 7;
    }
}

fn read_str(bytes: &[u8], pos: &mut usize) -> Result<String, Box<dyn Error>> {
    let len = read_uleb(bytes, pos)?;
    let end = *pos + len;
    let slice = bytes.get(*pos..end).ok_or("truncated wasm string")?;
    *pos = end;
    Ok(String::from_utf8(slice.to_vec())?)
}

struct DecodedImport {
    module: String,
    name: String,
    params: Vec<u8>,
    results: Vec<u8>,
}

fn decode_wasm_imports(bytes: &[u8]) -> Result<Vec<DecodedImport>, Box<dyn Error>> {
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0");
    let mut pos = 8_usize;
    let mut types: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut imports = Vec::new();
    while pos < bytes.len() {
        let sec_id = bytes[pos];
        pos += 1;
        let sec_len = read_uleb(bytes, &mut pos)?;
        let sec_end = pos + sec_len;
        if sec_id == 1 {
            let count = read_uleb(bytes, &mut pos)?;
            for _ in 0..count {
                assert_eq!(bytes[pos], 0x60);
                pos += 1;
                let np = read_uleb(bytes, &mut pos)?;
                let params = bytes[pos..pos + np].to_vec();
                pos += np;
                let nr = read_uleb(bytes, &mut pos)?;
                let results = bytes[pos..pos + nr].to_vec();
                pos += nr;
                types.push((params, results));
            }
        } else if sec_id == 2 {
            let count = read_uleb(bytes, &mut pos)?;
            for _ in 0..count {
                let module = read_str(bytes, &mut pos)?;
                let name = read_str(bytes, &mut pos)?;
                let kind = bytes[pos];
                pos += 1;
                assert_eq!(kind, 0, "expected func import");
                let tidx = read_uleb(bytes, &mut pos)?;
                let (params, results) = types.get(tidx).ok_or("bad type idx")?.clone();
                imports.push(DecodedImport {
                    module,
                    name,
                    params,
                    results,
                });
            }
        }
        pos = sec_end;
    }
    Ok(imports)
}

fn js_u8_array(bytes: &[u8]) -> String {
    let mut out = String::from("new Uint8Array([");
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&b.to_string());
    }
    out.push_str("])");
    out
}

fn run_node(script: &str) -> Result<String, Box<dyn Error>> {
    let out = Command::new("node").args(["-e", script]).output()?;
    assert!(
        out.status.success(),
        "node failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?.trim().to_string())
}

#[test]
fn wasi_preview2_import_names_and_canonical_abi_types() -> TestRes {
    let (unit, jit) = compile_bundle("wasi_p2_decode", &["zed/backend/wasm/wasi.zed"])?;
    let wasi_bytes = call_byte_vec(
        &unit,
        &jit,
        "wasm_wasi_emit_import_module",
        &[Word::int(31), Word::bool(false)],
    )?;
    let imports = decode_wasm_imports(&wasi_bytes)?;
    assert_eq!(imports.len(), 6);

    const I32: u8 = 0x7f;
    const I64: u8 = 0x7e;
    let expected: [(&str, &str, Vec<u8>, Vec<u8>); 6] = [
        ("wasi:cli/stdout@0.2.0", "get-stdout", vec![], vec![I32]),
        (
            "wasi:io/streams@0.2.0",
            "[method]output-stream.blocking-write-and-flush",
            vec![I32; 4],
            vec![],
        ),
        (
            "wasi:filesystem/types@0.2.0",
            "[method]descriptor.open-at",
            vec![I32; 7],
            vec![],
        ),
        (
            "wasi:clocks/monotonic-clock@0.2.0",
            "now",
            vec![],
            vec![I64],
        ),
        (
            "wasi:random/random@0.2.0",
            "get-random-bytes",
            vec![I64, I32],
            vec![],
        ),
        (
            "wasi:sockets/tcp@0.2.0",
            "[method]tcp-socket.start-connect",
            vec![I32; 15],
            vec![],
        ),
    ];
    for (got, (em, en, ep, er)) in imports.iter().zip(expected.iter()) {
        assert_eq!(got.module, *em);
        assert_eq!(got.name, *en);
        assert_eq!(got.params, *ep, "param sig mismatch for {en}");
        assert_eq!(got.results, *er, "result sig mismatch for {en}");
    }
    assert!(imports.iter().all(|i| i.name != "connect"));
    assert!(imports.iter().all(|i| i.name != "blocking-write-and-flush"));
    Ok(())
}

fn build_v8_validation_script(
    shim: &[u8],
    z0: &[u8],
    bench_zir: &[u8],
    bench_lut: &[u8],
    mv: &[u8],
) -> String {
    format!(
        r#"
const assert = require('node:assert/strict');
const shimB = {shim};
const z0B = {z0};
const zirB = {zir};
const lutB = {lut};
const mvB = {mv};

const hasWasmGc = WebAssembly.validate(new Uint8Array([0,97,115,109,1,0,0,0,1,5,1,95,1,126,0]));
for (const [name, b] of [['shim', shimB], ['z0', z0B], ['lut', lutB], ['mv', mvB]]) {{
  assert.equal(WebAssembly.validate(b), true, name + ' failed WebAssembly.validate');
}}
if (hasWasmGc) {{
  assert.equal(WebAssembly.validate(zirB), true, 'zir failed WebAssembly.validate');
}}

for (const [name, b] of [['shim', shimB], ['z0', z0B]]) {{
  const ex = new WebAssembly.Instance(new WebAssembly.Module(b)).exports;
  const p1 = ex.zed_browser_alloc(16);
  ex.zed_browser_free(p1);
  ex.zed_browser_free(p1);
  const p2 = ex.zed_browser_alloc(16);
  assert.ok(p2 >= p1 + 16, name + ': alloc overlapped after double free: p1=' + p1 + ' p2=' + p2);
}}

const z0 = new WebAssembly.Instance(new WebAssembly.Module(z0B)).exports;
const enc = new TextEncoder();
const evalZ0 = (src) => {{
  const bytes = enc.encode(src);
  const p = z0.zed_browser_alloc(bytes.length);
  new Uint8Array(z0.memory.buffer, p, bytes.length).set(bytes);
  const val = z0.zed_zed0_eval_expr(p, bytes.length);
  const err = z0.zed_zed0_last_err();
  return {{ val, err }};
}};
assert.deepEqual(evalZ0('-7/2'), {{ val: -4n, err: 0 }});
assert.deepEqual(evalZ0('7/-2'), {{ val: -3n, err: 0 }});
assert.deepEqual(evalZ0('-7/-2'), {{ val: 4n, err: 0 }});
assert.equal(evalZ0('9223372036854775807+1').err, 3);
assert.equal(evalZ0('-9223372036854775807-2').err, 3);
assert.equal(evalZ0('4611686018427387904*2').err, 3);
assert.equal(evalZ0('9223372036854775808').err, 3);
assert.equal(evalZ0('-(-9223372036854775807-1)').err, 3);

if (hasWasmGc) {{
  const zirInst = new WebAssembly.Instance(new WebAssembly.Module(zirB));
  assert.equal(typeof zirInst.exports.entry(), 'bigint');
}}
const lutInst = new WebAssembly.Instance(new WebAssembly.Module(lutB));
assert.equal(typeof lutInst.exports.lut_eval(), 'number');
console.log('A20_WASM_ALL_PASS');
"#,
        shim = js_u8_array(shim),
        z0 = js_u8_array(z0),
        zir = js_u8_array(bench_zir),
        lut = js_u8_array(bench_lut),
        mv = js_u8_array(mv),
    )
}

#[test]
fn browser_arena_free_zed0_euclidean_overflow_and_bench_validate() -> TestRes {
    let (w_unit, w_jit) = compile_bundle(
        "wasm_emit_bundle",
        &[
            "zed/backend/wasm/binary.zed",
            "zed/backend/wasm/gc.zed",
            "zed/backend/wasm/wasi.zed",
            "zed/backend/wasm.zed",
        ],
    )?;
    let (s_unit, s_jit) = compile_bundle(
        "wasm_simd_bundle",
        &[
            "zed/backend/wasm_simd/lut_i4.zed",
            "zed/backend/wasm_simd/lut_t158.zed",
            "zed/backend/wasm_simd/browser_zed0.zed",
            "zed/backend/wasm_simd.zed",
        ],
    )?;

    let shim = call_byte_vec(&w_unit, &w_jit, "wasm_wasi_emit_browser_shim_module", &[])?;
    let z0 = call_byte_vec(&s_unit, &s_jit, "ws_emit_browser_zed0_bundle", &[])?;
    let bench_zir = call_byte_vec(&w_unit, &w_jit, "wasm_bench_emit_zir_ops", &[Word::int(32)])?;
    let bench_lut = call_byte_vec(
        &s_unit,
        &s_jit,
        "wasm_simd_bench_emit_lut_groups",
        &[Word::int(32)],
    )?;
    let mv = call_byte_vec(
        &s_unit,
        &s_jit,
        "ws_emit_t158_matvec_module",
        &[Word::int(5), Word::bool(false), Word::bool(false)],
    )?;

    assert_eq!(&bench_zir[..8], b"\0asm\x01\0\0\0");
    assert!(bench_zir.windows(2).any(|w| w == [0x4e, 0x01]));
    assert!(bench_zir.windows(5).any(|w| w == b"entry"));
    assert_eq!(bench_zir.last().copied(), Some(0x0b));
    let script = build_v8_validation_script(&shim, &z0, &bench_zir, &bench_lut, &mv);
    assert_eq!(run_node(&script)?, "A20_WASM_ALL_PASS");
    Ok(())
}
