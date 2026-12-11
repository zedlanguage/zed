#![forbid(unsafe_code)]
//! End-to-end verification of `R9-02a/wasm-simd`: Wasm Fixed-Width SIMD128
//! `i8x16.swizzle` LUT kernels for quantized `i4` and `#t1_58` (`T158Pair`
//! T-MAC split-`i16` matvec + `Base3FivePerByte` 1.6-bit dot) and the Browser
//! Zed0 Compiler Bundle (`zed/backend/wasm_simd.zed` and
//! `zed/backend/wasm_simd/{lut_i4,lut_t158,browser_zed0}.zed`).
//!
//! Verifies:
//! 1. Parse, formatter idempotence, LOC budgets (`<= 500`), and default uniform
//!    4-form block typechecking across all 4 pure-Zed SIMD modules.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols across defined & undefined,
//!    `live_objects() == 0`).
//! 3. Fail-closed policy guards (`WasmScalar -> #targetBlocker`, secret-indexed
//!    swizzle in `@cryptosafe -> #cryptosafeViolation`) and LUT parity against
//!    Rust `zed_codegen::quant_simd`.
//! 4. Live Node 22 V8 `WebAssembly.validate` + `WebAssembly.instantiate`
//!    bit-exact differential execution of all 4 emitted Wasm binaries against
//!    Rust scalar reference oracles (`eval_lut_quant_dot_ref`,
//!    `eval_lut_matvec_ref`, `eval_t1_58_dot_ref`) and live Browser Zed0 lexing,
//!    parsing, evaluation, memory growth, and fail-closed diagnostics.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::quant_simd::{
    LutQuantFormat, TernaryPack, build_lut_matvec_tables, eval_lut_matvec_ref,
    eval_lut_quant_dot_ref, eval_t1_58_dot_ref, pack_lut_matvec_weights, pack_lut_quant_1d,
    pack_t1_58_base3,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const SIMD_MODULES: [&str; 4] = [
    "zed/backend/wasm_simd/lut_i4.zed",
    "zed/backend/wasm_simd/lut_t158.zed",
    "zed/backend/wasm_simd/browser_zed0.zed",
    "zed/backend/wasm_simd.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn load_combined_source() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in SIMD_MODULES {
        out.push_str(&read_zed(rel)?);
        out.push('\n');
    }
    Ok(out)
}

fn assert_4way(tag: &str, body_src: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let full = format!("{body_src}\n{entry_src}\n");
    let rep =
        verify_differential_with_mode(tag, &full, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    if rep.kernel_canonical != rep.jit_pre_pe_canonical
        || rep.jit_pre_pe_canonical != rep.jit_post_pe_canonical
        || rep.jit_post_pe_canonical != rep.aot_canonical
    {
        return Err(format!(
            "{tag}: 4-way mismatch k={} pre={} post={} aot={}",
            rep.kernel_canonical,
            rep.jit_pre_pe_canonical,
            rep.jit_post_pe_canonical,
            rep.aot_canonical
        )
        .into());
    }
    if rep.max_check_executions > 1 {
        return Err(format!(
            "{tag}: max_check_executions={} > 1",
            rep.max_check_executions
        )
        .into());
    }
    if rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!("{tag}: AOT {} B >= 1 MB", rep.aot_size_bytes).into());
    }
    Ok(rep.aot_canonical)
}

fn compile_combined_jit() -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let src = format!(
        "{}\nmain() -> int = ws_i4_self_check() + ws_t158_self_check() + ws_browser_zed0_self_check() + wasm_simd_self_check();\n",
        load_combined_source()?
    );
    let unit = compile_source_with_mode(
        "wasm_simd_combined.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "compile failed:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((unit, jit))
}

fn call_jit(
    unit: &zed_driver::CompiledUnit,
    jit: &JitModule,
    name: &str,
    args: &[Word],
) -> Result<Value, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    let mut ctx = RtContext::default();
    let owned: Vec<OwnedWord> = args
        .iter()
        .map(|&w| OwnedWord::from_scalar(w))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    for a in owned {
        ctx.heap.release(a).map_err(|e| format!("{e:?}"))?;
    }
    let live = ctx.heap.live_objects();
    if live != 0 {
        return Err(format!("{name}: leaked {live} runtime heap objects").into());
    }
    Ok(val)
}

fn value_to_wasm_bytes(val: &Value, label: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let Value::Tuple(items) = val else {
        return Err(format!("{label}: expected Vec(int) Tuple, got {val:?}").into());
    };
    let mut out = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let Value::Int(n) = item else {
            return Err(format!("{label}[{idx}]: expected int byte, got {item:?}").into());
        };
        let b = n
            .to_i64()
            .and_then(|v| u8::try_from(v).ok())
            .ok_or_else(|| format!("{label}[{idx}]: byte out of 0..=255: {n}"))?;
        out.push(b);
    }
    Ok(out)
}

fn u8_js(bytes: &[u8]) -> String {
    let inner: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("new Uint8Array([{}])", inner.join(","))
}

fn i8_js(vals: &[i8]) -> String {
    let inner: Vec<String> = vals.iter().map(i8::to_string).collect();
    format!("new Int8Array([{}])", inner.join(","))
}

fn i32_js(vals: &[i32]) -> String {
    let inner: Vec<String> = vals.iter().map(i32::to_string).collect();
    format!("[{}]", inner.join(","))
}

fn run_node(script: &str) -> Result<String, Box<dyn Error>> {
    let out = Command::new("node").arg("-e").arg(script).output()?;
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).trim().to_owned();
    if !out.status.success() {
        return Err(format!(
            "node failed ({}):\nSTDOUT: {stdout}\nSTDERR: {stderr}",
            out.status
        )
        .into());
    }
    Ok(stdout)
}

#[test]
fn wasm_simd_modules_parse_format_and_check_cleanly() -> TestRes {
    for rel in SIMD_MODULES {
        let src = read_zed(rel)?;
        let loc = src.lines().count();
        if loc > 500 {
            return Err(format!("{rel} exceeds 500 LOC budget ({loc})").into());
        }
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
        if !parsed.errors.is_empty() || parsed.top_decls.is_empty() {
            return Err(format!("{rel} parse errors: {:?}", parsed.errors).into());
        }
        let fmt1 = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        if fmt1.changed {
            return Err(format!("{rel}: CanonFmt(DotAssign) drift detected").into());
        }
        let fmt2 =
            format_source_canonical_with_mode(FileId(1), &fmt1.formatted, SyntaxMode::DotAssign)?;
        if fmt1.formatted != fmt2.formatted {
            return Err(format!("{rel}: formatter not idempotent").into());
        }
        let unit =
            compile_source_with_mode(rel, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
            return Err(format!(
                "{rel} compile diagnostics:\n{}",
                unit.render_diagnostics(zed_driver::DiagFormat::Plain)
            )
            .into());
        }
    }
    Ok(())
}

#[test]
fn wasm_simd_4way_differential_parity_and_stripped_elf_audit() -> TestRes {
    let items = [
        (
            "r9_ws_i4",
            "zed/backend/wasm_simd/lut_i4.zed",
            "main() -> int = ws_i4_self_check();",
        ),
        (
            "r9_ws_t158",
            "zed/backend/wasm_simd/lut_t158.zed",
            "main() -> int = ws_t158_self_check();",
        ),
        (
            "r9_ws_z0",
            "zed/backend/wasm_simd/browser_zed0.zed",
            "main() -> int = ws_browser_zed0_self_check();",
        ),
        (
            "r9_ws_main",
            "zed/backend/wasm_simd.zed",
            "main() -> int = wasm_simd_self_check();",
        ),
    ];
    for (tag, rel, entry) in items {
        let canon = assert_4way(tag, &read_zed(rel)?, entry)?;
        if !canon.starts_with("int:") {
            return Err(format!("{tag}: expected int canonical, got {canon}").into());
        }
    }

    let combined = load_combined_source()?;
    let entry = "main() -> int = ws_i4_self_check() + ws_t158_self_check() + ws_browser_zed0_self_check() + wasm_simd_self_check();";
    let combined_canon = assert_4way("r9_ws_combined", &combined, entry)?;
    if !combined_canon.starts_with("int:") {
        return Err(format!("combined: expected int canonical, got {combined_canon}").into());
    }

    // Build stripped AOT ELF and verify < 1 MB and zero compiler symbols (defined + undefined).
    let full = format!("{combined}\n{entry}\n");
    let unit = compile_source_with_mode(
        "r9_ws_combined_elf.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let tmp_bin = std::env::temp_dir().join(format!("zed-r9-ws-aot-{}", std::process::id()));
    let mut cfg = BuildConfig::new(&tmp_bin);
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let _ = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&tmp_bin)?;
    let _ = fs::remove_file(&tmp_bin);
    eprintln!(
        "r9_wasm_simd: stripped AOT ELF size = {} bytes",
        elf_bytes.len()
    );
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            if sym.contains(bad) {
                return Err(format!("disallowed compiler symbol `{sym}` matched `{bad}`").into());
            }
        }
    }
    Ok(())
}

#[test]
fn wasm_simd_policy_guards_and_lut_tables_match_quant_simd() -> TestRes {
    let (unit, jit) = compile_combined_jit()?;

    let expect_atom = |v: Value, name: &str| -> Result<(), Box<dyn Error>> {
        let sym = unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing atom `{name}`"))?;
        if v != Value::atom(sym) {
            return Err(format!("expected #{name}, got {v:?}").into());
        }
        Ok(())
    };

    // Fail-closed policy refusals: WasmScalar -> #targetBlocker; @cryptosafe secret swizzle -> #cryptosafeViolation.
    for fn_name in [
        "ws_emit_i4_dot_module",
        "ws_emit_t158_matvec_module",
        "ws_emit_t158_base3_dot_module",
    ] {
        expect_atom(
            call_jit(
                &unit,
                &jit,
                fn_name,
                &[Word::int(6), Word::bool(false), Word::bool(false)],
            )?,
            "targetBlocker",
        )?;
        expect_atom(
            call_jit(
                &unit,
                &jit,
                fn_name,
                &[Word::int(5), Word::bool(true), Word::bool(true)],
            )?,
            "cryptosafeViolation",
        )?;
        expect_atom(
            call_jit(
                &unit,
                &jit,
                fn_name,
                &[Word::int(99), Word::bool(false), Word::bool(false)],
            )?,
            "invalidTarget",
        )?;
    }
    // Public-index @cryptosafe SIMD128 is allowed; Browser Zed0 runs on WasmScalar too!
    assert_eq!(
        call_jit(
            &unit,
            &jit,
            "wasm_simd_plan_kernel",
            &[
                Word::int(5),
                Word::int(1),
                Word::bool(true),
                Word::bool(false)
            ]
        )?,
        Value::Int(1.into())
    );
    assert_eq!(
        call_jit(
            &unit,
            &jit,
            "wasm_simd_plan_kernel",
            &[
                Word::int(6),
                Word::int(4),
                Word::bool(false),
                Word::bool(false)
            ]
        )?,
        Value::Int(4.into())
    );
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_simd_plan_kernel",
            &[
                Word::int(6),
                Word::int(2),
                Word::bool(false),
                Word::bool(false),
            ],
        )?,
        "targetBlocker",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_simd_plan_kernel",
            &[
                Word::int(5),
                Word::int(9),
                Word::bool(false),
                Word::bool(false),
            ],
        )?,
        "invalidKernel",
    )?;
    expect_atom(
        call_jit(&unit, &jit, "wasm_simd_opcode_code", &[Word::int(99)])?,
        "invalidSimdOp",
    )?;
    expect_atom(
        call_jit(&unit, &jit, "ws_i4_decode_nibble", &[Word::int(16)])?,
        "invalidNibble",
    )?;
    expect_atom(
        call_jit(&unit, &jit, "ws_t158_decode_two_bit", &[Word::int(4)])?,
        "invalidTrit",
    )?;

    // Cross-check all 16 i4 nibbles & t1_58 nibble pairs against Rust quant_simd!
    for nib in 0..16_u8 {
        let want_i4 = i64::from(LutQuantFormat::I4.decode_nibble_scalar(nib));
        assert_eq!(
            call_jit(
                &unit,
                &jit,
                "ws_i4_decode_nibble",
                &[Word::int(i64::from(nib))]
            )?,
            Value::Int(want_i4.into())
        );
        let (w0, w1) = LutQuantFormat::T158Pair.decode_nibble_weights(nib);
        let want_sum = i64::from(w0) * 13 + i64::from(w1) * (-7);
        assert_eq!(
            call_jit(
                &unit,
                &jit,
                "wasm_simd_t158_pair_decode_sum",
                &[Word::int(i64::from(nib)), Word::int(13), Word::int(-7)],
            )?,
            Value::Int(want_sum.into())
        );
    }
    Ok(())
}

#[test]
fn wasm_simd_emitted_i4_t158_and_browser_zed0_execute_bit_exact_in_v8() -> TestRes {
    let (unit, jit) = compile_combined_jit()?;

    let i4_mod = value_to_wasm_bytes(
        &call_jit(
            &unit,
            &jit,
            "ws_emit_i4_dot_module",
            &[Word::int(5), Word::bool(false), Word::bool(false)],
        )?,
        "i4_mod",
    )?;
    let t158_mv_mod = value_to_wasm_bytes(
        &call_jit(
            &unit,
            &jit,
            "ws_emit_t158_matvec_module",
            &[Word::int(5), Word::bool(false), Word::bool(false)],
        )?,
        "t158_mv_mod",
    )?;
    let t158_b3_mod = value_to_wasm_bytes(
        &call_jit(
            &unit,
            &jit,
            "ws_emit_t158_base3_dot_module",
            &[Word::int(5), Word::bool(false), Word::bool(false)],
        )?,
        "t158_b3_mod",
    )?;
    let zed0_mod = value_to_wasm_bytes(
        &call_jit(&unit, &jit, "ws_emit_browser_zed0_bundle", &[])?,
        "zed0_mod",
    )?;
    eprintln!(
        "r9_wasm_simd: wasm sizes i4={}B t158_mv={}B t158_b3={}B browser_zed0={}B",
        i4_mod.len(),
        t158_mv_mod.len(),
        t158_b3_mod.len(),
        zed0_mod.len()
    );

    // Build deterministic i4 test cases (including extremes -8 * -128 = +1024!) using Rust quant_simd oracle.
    let mut i4_cases_js = String::new();
    for &n in &[0_usize, 1, 7, 15, 16, 31, 32, 33, 64, 97] {
        let mut ws = Vec::with_capacity(n);
        let mut acts = Vec::with_capacity(n);
        for i in 0..n {
            let w = if i == 0 {
                -8_i8
            } else if i == 1 {
                7_i8
            } else {
                ((i * 5 + 3) % 16) as i8 - 8
            };
            let a = if i == 0 {
                -128_i8
            } else if i == 1 {
                127_i8
            } else {
                (((i * 37 + 11) % 255) as i16 - 128) as i8
            };
            ws.push(w);
            acts.push(a);
        }
        let packed = pack_lut_quant_1d(LutQuantFormat::I4, &ws)?;
        let expected = eval_lut_quant_dot_ref(LutQuantFormat::I4, &packed, &acts)?;
        i4_cases_js.push_str(&format!(
            "{{ n: {n}, w: {}, a: {}, want: {expected}n }},\n",
            u8_js(&packed),
            i8_js(&acts)
        ));
    }

    // Build deterministic T-MAC split-i16 t1_58 matvec cases across 16-row SIMD waves & odd tails!
    let mut mv_cases_js = String::new();
    for &(rows, cols) in &[(1_usize, 1_usize), (3, 5), (16, 8), (19, 11), (35, 17)] {
        let mut w_rm = Vec::with_capacity(rows * cols);
        for r in 0..rows {
            for c in 0..cols {
                let t = match (r * 7 + c * 3 + 1) % 3 {
                    0 => -1_i8,
                    1 => 0_i8,
                    _ => 1_i8,
                };
                w_rm.push(t);
            }
        }
        let mut acts = Vec::with_capacity(cols);
        for c in 0..cols {
            let a = if c == 0 {
                -128_i8
            } else if c == 1 {
                127_i8
            } else {
                (((c * 29 + 5) % 255) as i16 - 128) as i8
            };
            acts.push(a);
        }
        let packed_w = pack_lut_matvec_weights(LutQuantFormat::T158Pair, rows, cols, &w_rm)?;
        let luts = build_lut_matvec_tables(LutQuantFormat::T158Pair, &acts);
        let mut expected = vec![0_i32; rows];
        eval_lut_matvec_ref(
            LutQuantFormat::T158Pair,
            rows,
            cols,
            &packed_w,
            &acts,
            &mut expected,
        )?;
        mv_cases_js.push_str(&format!(
            "{{ rows: {rows}, cols: {cols}, w: {}, luts: {}, want: {} }},\n",
            u8_js(&packed_w),
            u8_js(&luts),
            i32_js(&expected)
        ));
    }

    // Build deterministic Base-3 (1.6 bits/elem) t1_58 dot cases using Rust quant_simd oracle!
    let mut b3_cases_js = String::new();
    for &n in &[0_usize, 1, 5, 14, 15, 16, 31, 47, 80] {
        let mut trits = Vec::with_capacity(n);
        let mut acts = Vec::with_capacity(n);
        for i in 0..n {
            let t = match (i * 5 + 2) % 3 {
                0 => -1_i8,
                1 => 0_i8,
                _ => 1_i8,
            };
            let a = (((i * 41 + 7) % 255) as i16 - 128) as i8;
            trits.push(t);
            acts.push(a);
        }
        let packed = pack_t1_58_base3(&trits)?;
        let expected = eval_t1_58_dot_ref(TernaryPack::Base3FivePerByte, &packed, &acts)?;
        b3_cases_js.push_str(&format!(
            "{{ n: {n}, w: {}, a: {}, want: {expected}n }},\n",
            u8_js(&packed),
            i8_js(&acts)
        ));
    }

    let js = format!(
        r#"
const assert = require('node:assert/strict');
const i4Mod = {i4_mod};
const mvMod = {mv_mod};
const b3Mod = {b3_mod};
const z0Mod = {z0_mod};

for (const [name, b] of [['i4', i4Mod], ['t158_mv', mvMod], ['t158_b3', b3Mod], ['zed0', z0Mod]]) {{
  assert.equal(WebAssembly.validate(b), true, name + ' failed WebAssembly.validate');
}}

// 1. i4 packed-nibble SIMD128 i8x16.swizzle dot bit-exact parity vs Rust oracle
const i4Inst = new WebAssembly.Instance(new WebAssembly.Module(i4Mod));
const i4Cases = [{i4_cases}];
for (const tc of i4Cases) {{
  const mem = new Uint8Array(i4Inst.exports.memory.buffer);
  mem.set(tc.w, 64);
  new Int8Array(i4Inst.exports.memory.buffer, 4096, tc.a.length).set(tc.a);
  const got = i4Inst.exports.i4_dot(64, 4096, tc.n);
  assert.equal(got, tc.want, 'i4_dot mismatch at n=' + tc.n);
}}
assert.equal(i4Inst.exports.i4_dot(-1, 4096, 8), 0n);
assert.equal(i4Inst.exports.i4_dot(64, 4096, 2147483647), 0n);
assert.equal(i4Inst.exports.i4_dot(200000, 4096, 32), 0n);

// 2. t1_58 T-MAC split-i16 SIMD128 i8x16.swizzle matvec bit-exact parity vs Rust oracle
const mvInst = new WebAssembly.Instance(new WebAssembly.Module(mvMod));
const mvCases = [{mv_cases}];
for (const tc of mvCases) {{
  const mem = new Uint8Array(mvInst.exports.memory.buffer);
  mem.set(tc.w, 64);
  mem.set(tc.luts, 16384);
  const rc = mvInst.exports.t158_matvec(64, 16384, 32768, tc.rows, tc.cols);
  assert.equal(rc, tc.rows);
  const got = Array.from(new Int32Array(mvInst.exports.memory.buffer, 32768, tc.rows));
  assert.deepEqual(got, tc.want, 't158_matvec mismatch at ' + tc.rows + 'x' + tc.cols);
}}
assert.equal(mvInst.exports.t158_matvec(64, 16384, 32768, -1, 4), -1);
assert.equal(mvInst.exports.t158_matvec(64, 16384, 32768, 100000, 16), -1);
assert.equal(mvInst.exports.t158_matvec(64, 16384, 32768, 2147483647, 4), -1);

// 3. t1_58 Base-3 (5 trits/byte) SIMD128 dot bit-exact parity + >= 243 fail-closed guard
const b3Inst = new WebAssembly.Instance(new WebAssembly.Module(b3Mod));
const b3Cases = [{b3_cases}];
for (const tc of b3Cases) {{
  new Uint8Array(b3Inst.exports.memory.buffer, 64, tc.w.length).set(tc.w);
  new Int8Array(b3Inst.exports.memory.buffer, 4096, tc.a.length).set(tc.a);
  const got = b3Inst.exports.t158_base3_dot(64, 4096, tc.n);
  assert.equal(b3Inst.exports.last_err(), 0);
  assert.equal(got, tc.want, 't158_base3_dot mismatch at n=' + tc.n);
}}
new Uint8Array(b3Inst.exports.memory.buffer, 64, 1).set([243]);
assert.equal(b3Inst.exports.t158_base3_dot(64, 4096, 5), 0n);
assert.equal(b3Inst.exports.last_err(), 1);
assert.equal(b3Inst.exports.t158_base3_dot(64, 4096, 2147483647), 0n);
assert.equal(b3Inst.exports.last_err(), 2);
assert.equal(b3Inst.exports.t158_base3_dot(200000, 4096, 16), 0n);
assert.equal(b3Inst.exports.last_err(), 2);

// 4. Browser Zed0 Compiler Bundle: runtime shim + lexer + parser/evaluator + fail-closed errors
const z0 = new WebAssembly.Instance(new WebAssembly.Module(z0Mod)).exports;
assert.equal(z0.zed_zed0_abi_version(), 1);
assert.equal(z0.zed_browser_alloc(-32), -1);
assert.equal(z0.zed_browser_alloc(2000000), -1);
assert.equal(z0.zed_browser_handle_count(), 0);
const enc = new TextEncoder();
const runExpr = (src) => {{
  const bytes = enc.encode(src);
  const p = z0.zed_browser_alloc(bytes.length);
  assert.ok(p >= 1024);
  new Uint8Array(z0.memory.buffer, p, bytes.length).set(bytes);
  const lex = z0.zed_zed0_lex_count(p, bytes.length);
  const val = z0.zed_zed0_eval_expr(p, bytes.length);
  const err = z0.zed_zed0_last_err();
  assert.equal(z0.zed_browser_free(p), z0.zed_browser_handle_count());
  return {{ lex, val, err }};
}};
assert.deepEqual(runExpr('(10 + 4) * 3'), {{ lex: 7, val: 42n, err: 0 }});
assert.deepEqual(runExpr('100 - 8 * (4 + 3) - 2 // comment\n'), {{ lex: 11, val: 42n, err: 0 }});
assert.deepEqual(runExpr('-(-42)'), {{ lex: 5, val: 42n, err: 0 }});
assert.deepEqual(runExpr('126 / 3'), {{ lex: 3, val: 42n, err: 0 }});
assert.deepEqual(runExpr('10 / 0'), {{ lex: 3, val: 0n, err: 2 }});
assert.deepEqual(runExpr('(10 / 0)'), {{ lex: 5, val: 0n, err: 2 }});
assert.deepEqual(runExpr('(-9223372036854775807 - 1) / -1'), {{ lex: 9, val: 0n, err: 3 }});
assert.deepEqual(runExpr('(10 + 2'), {{ lex: 4, val: 0n, err: 1 }});
assert.deepEqual(runExpr('10 20'), {{ lex: 2, val: 0n, err: 1 }});
assert.equal(runExpr('foo_1 + Bar_2 = 42; // zed0 ident lex\n').lex, 6);
assert.equal(runExpr('@bad').lex, -1);
assert.equal(runExpr('('.repeat(70) + '1' + ')'.repeat(70)).err, 1);
// Memory grow + header-validated idempotent free + arena monotonicity (alloc never overlaps prior handles)
const prevHandles = z0.zed_browser_handle_count();
const big = z0.zed_browser_alloc(70000);
assert.ok(big >= 1024);
assert.ok(z0.memory.buffer.byteLength >= 131072);
assert.equal(z0.zed_browser_free(big), prevHandles);
assert.equal(z0.zed_browser_free(big), prevHandles);
assert.ok(z0.zed_browser_alloc(8) >= big + 70000);
console.log('V8_WASM_SIMD128_AND_ZED0_ALL_PASS');
"#,
        i4_mod = u8_js(&i4_mod),
        mv_mod = u8_js(&t158_mv_mod),
        b3_mod = u8_js(&t158_b3_mod),
        z0_mod = u8_js(&zed0_mod),
        i4_cases = i4_cases_js,
        mv_cases = mv_cases_js,
        b3_cases = b3_cases_js,
    );
    let out = run_node(&js)?;
    assert_eq!(out, "V8_WASM_SIMD128_AND_ZED0_ALL_PASS");
    Ok(())
}
