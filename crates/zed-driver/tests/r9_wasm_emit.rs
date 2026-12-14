#![forbid(unsafe_code)]
//! End-to-end verification of `R9-02a/wasm-emit`: pure-Zed WasmGC + WASI
//! Preview 2 + Browser Runtime Shim emitter (`zed/backend/wasm.zed` and
//! `zed/backend/wasm/{binary,gc,wasi}.zed`).
//!
//! Verifies:
//! 1. Parse, formatter idempotence, LOC budgets (`<= 500`), and default uniform
//!    4-form block typechecking across all 4 pure-Zed backend modules.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols across defined & undefined,
//!    `live_objects() == 0`).
//! 3. Field-for-field `TargetProfile` & `TargetHooks` parity against Rust
//!    `zed_codegen::strategy::target_profile` (`WasmSimd128` & `WasmScalar`).
//! 4. Deterministic binary framing validation + live V8 `WebAssembly.validate`
//!    and `WebAssembly.instantiate` execution of emitted Core, WasmGC, WASI
//!    Preview 2, Browser Runtime Shim, and ZIR-lowered `.wasm` modules.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::strategy::{LowerSupport, NumericCarrier, TargetKind, target_profile};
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

const WASM_MODULES: [&str; 4] = [
    "zed/backend/wasm/binary.zed",
    "zed/backend/wasm/gc.zed",
    "zed/backend/wasm/wasi.zed",
    "zed/backend/wasm.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_module(rel: &str) -> Result<String, Box<dyn Error>> {
    let full = repo_root().join(rel);
    Ok(fs::read_to_string(&full)?)
}

fn load_combined_source() -> Result<String, Box<dyn Error>> {
    let mut combined = String::new();
    for rel in WASM_MODULES {
        combined.push_str(&read_zed_module(rel)?);
        combined.push('\n');
    }
    Ok(combined)
}

fn assert_4way_with_entry(
    tag: &str,
    body_src: &str,
    entry_src: &str,
) -> Result<String, Box<dyn Error>> {
    let full = format!("{body_src}\n{entry_src}\n");
    let rep =
        verify_differential_with_mode(tag, &full, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    if rep.jit_pre_pe_canonical != rep.jit_post_pe_canonical
        || rep.jit_post_pe_canonical != rep.aot_canonical
        || rep.kernel_canonical != rep.aot_canonical
    {
        return Err(format!(
            "{tag}: 4-way mismatch kernel={} pre={} post={} aot={}",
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
        return Err(format!(
            "{tag}: stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
            rep.aot_size_bytes
        )
        .into());
    }
    Ok(rep.aot_canonical)
}

fn compile_combined_jit() -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let src = format!(
        "{}\nmain() -> int = wasm_bin_self_check() + wasm_gc_self_check() + wasm_wasi_self_check() + wasm_emit_self_check();\n",
        load_combined_source()?
    );
    let unit = compile_source_with_mode(
        "wasm_backend_combined.zed",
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
    let owned_args: Vec<OwnedWord> = args
        .iter()
        .map(|&w| OwnedWord::from_scalar(w))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    for arg in owned_args {
        ctx.heap.release(arg).map_err(|e| format!("{e:?}"))?;
    }
    let live = ctx.heap.live_objects();
    if live != 0 {
        return Err(format!("{name}: leaked {live} runtime heap objects").into());
    }
    Ok(val)
}

fn call_jit_owned(
    unit: &zed_driver::CompiledUnit,
    jit: &JitModule,
    ctx: &mut RtContext,
    name: &str,
    args: &[&OwnedWord],
) -> Result<Value, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    let out = jit.call_by_name_owned(sym, ctx, args)?;
    let val = word_to_kernel(ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    Ok(val)
}

fn make_int_vec_word(ctx: &mut RtContext, elems: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let owned: Vec<OwnedWord> = elems
        .iter()
        .map(|&v| OwnedWord::from_scalar(Word::int(v)))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let vec_w = ctx.heap.alloc_pvec_owned(&refs)?;
    for elem in owned {
        ctx.heap.release(elem).map_err(|e| format!("{e:?}"))?;
    }
    Ok(vec_w)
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
            .ok_or_else(|| format!("{label}[{idx}]: byte out of 0..=255 range: {n}"))?;
        out.push(b);
    }
    Ok(out)
}

fn decode_uleb32(bytes: &[u8], pos: &mut usize) -> Result<u32, String> {
    let mut result = 0_u32;
    let mut shift = 0_u32;
    for _ in 0..5 {
        let b = *bytes
            .get(*pos)
            .ok_or_else(|| "truncated ULEB128".to_owned())?;
        *pos += 1;
        result |= u32::from(b & 0x7f) << shift;
        if (b & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
    Err("overlong ULEB128".to_owned())
}

/// Deterministic Rust WebAssembly binary structure & section-framing validator.
fn validate_wasm_binary_structure(bytes: &[u8]) -> Result<Vec<u8>, String> {
    if bytes.len() < 8 {
        return Err("wasm binary shorter than 8-byte header".to_owned());
    }
    if &bytes[..4] != b"\0asm" {
        return Err("missing \\0asm magic header".to_owned());
    }
    if bytes[4..8] != [1, 0, 0, 0] {
        return Err(format!("unexpected wasm version {:?}", &bytes[4..8]));
    }
    let mut pos = 8_usize;
    let mut sec_ids = Vec::new();
    let mut prev_non_custom = 0_u8;
    while pos < bytes.len() {
        let sec_id = bytes[pos];
        pos += 1;
        if sec_id > 12 {
            return Err(format!("invalid section id {sec_id}"));
        }
        if sec_id != 0 {
            if sec_id <= prev_non_custom {
                return Err(format!(
                    "out-of-order section id {sec_id} after {prev_non_custom}"
                ));
            }
            prev_non_custom = sec_id;
        }
        let sec_len = usize::try_from(decode_uleb32(bytes, &mut pos)?)
            .map_err(|_| "section length overflow".to_owned())?;
        let end = pos
            .checked_add(sec_len)
            .ok_or_else(|| "section offset overflow".to_owned())?;
        if end > bytes.len() {
            return Err(format!(
                "section {sec_id} truncated: needs {end} bytes, have {}",
                bytes.len()
            ));
        }
        pos = end;
        sec_ids.push(sec_id);
    }
    Ok(sec_ids)
}

fn bytes_to_js_array(bytes: &[u8]) -> String {
    let inner: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("new Uint8Array([{}])", inner.join(","))
}

fn run_node_script(script: &str) -> Result<String, Box<dyn Error>> {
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

fn lower_support_tag(s: LowerSupport) -> i64 {
    match s {
        LowerSupport::Native => 1,
        LowerSupport::VerifiedEmulation => 2,
        LowerSupport::TargetBlocker(_) => 3,
    }
}

#[test]
fn wasm_backend_modules_parse_format_and_check_cleanly() -> TestRes {
    for rel in WASM_MODULES {
        let src = read_zed_module(rel)?;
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
            return Err(format!("{rel}: formatter is not idempotent").into());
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
fn wasm_backend_4way_differential_parity_and_stripped_elf_audit() -> TestRes {
    let entries = [
        (
            "r9_wasm_binary",
            "zed/backend/wasm/binary.zed",
            "main() -> int = wasm_bin_self_check();",
        ),
        (
            "r9_wasm_gc",
            "zed/backend/wasm/gc.zed",
            "main() -> int = wasm_gc_self_check();",
        ),
        (
            "r9_wasm_wasi",
            "zed/backend/wasm/wasi.zed",
            "main() -> int = wasm_wasi_self_check();",
        ),
        (
            "r9_wasm_main",
            "zed/backend/wasm.zed",
            "main() -> int = wasm_emit_self_check();",
        ),
    ];
    let mut sum_tags = Vec::new();
    for (tag, rel, entry) in entries {
        let src = read_zed_module(rel)?;
        let canon = assert_4way_with_entry(tag, &src, entry)?;
        sum_tags.push((tag, canon));
    }

    let combined = load_combined_source()?;
    let combined_entry = "main() -> int = wasm_bin_self_check() + wasm_gc_self_check() + wasm_wasi_self_check() + wasm_emit_self_check();";
    let combined_canon = assert_4way_with_entry("r9_wasm_combined", &combined, combined_entry)?;
    if !combined_canon.starts_with("int:") {
        return Err(format!("expected int canonical result, got {combined_canon}").into());
    }

    // Build a stripped standalone AOT ELF of the combined Wasm backend and audit
    // size < 1 MB AND zero compiler symbols across BOTH defined and undefined tables!
    let full = format!("{combined}\n{combined_entry}\n");
    let unit = compile_source_with_mode(
        "r9_wasm_combined_elf.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let tmp_bin = std::env::temp_dir().join(format!("zed-r9-wasm-aot-{}", std::process::id()));
    let mut build_cfg = BuildConfig::new(&tmp_bin);
    build_cfg.opt_level = OptLevel::Speed;
    build_cfg.enable_proof_opts = true;
    build_cfg.strip = true;
    build_cfg.emit_dwarf = false;
    let _build = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&tmp_bin)?;
    let _ = fs::remove_file(&tmp_bin);
    if (elf_bytes.len() as u64) >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!(
            "stripped ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
            elf_bytes.len()
        )
        .into());
    }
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
    if sum_tags.len() != 4 {
        return Err("expected 4 module parity results".into());
    }
    Ok(())
}

#[test]
fn wasm_backend_target_hooks_match_rust_strategy_manifest() -> TestRes {
    let (unit, jit) = compile_combined_jit()?;

    let targets = [
        (5_i64, TargetKind::WasmSimd128),
        (6_i64, TargetKind::WasmScalar),
    ];
    let carriers = [
        (0_i64, NumericCarrier::I64),
        (1_i64, NumericCarrier::F64),
        (2_i64, NumericCarrier::F32),
        (3_i64, NumericCarrier::Fp8),
        (4_i64, NumericCarrier::FixedPoint),
        (5_i64, NumericCarrier::QuantI4),
    ];

    for (tid, kind) in targets {
        let prof = target_profile(kind);
        assert_eq!(
            call_jit(&unit, &jit, "wasm_target_simd_bits", &[Word::int(tid)])?,
            Value::Int(i64::from(prof.simd_lane_bits).into())
        );
        assert_eq!(
            call_jit(
                &unit,
                &jit,
                "wasm_target_has_swizzle_tbl",
                &[Word::int(tid)]
            )?,
            Value::Bool(prof.has_pshufb_tbl)
        );
        assert_eq!(
            call_jit(&unit, &jit, "wasm_target_tau_fork_us", &[Word::int(tid)])?,
            Value::Int(i64::from(prof.tau_fork_us).into())
        );
        assert_eq!(
            call_jit(&unit, &jit, "wasm_target_pointer_width", &[Word::int(tid)])?,
            Value::Int(4.into())
        );
        assert_eq!(
            call_jit(&unit, &jit, "wasm_target_supports_f64", &[Word::int(tid)])?,
            Value::Bool(prof.supports_f64)
        );
        assert_eq!(
            call_jit(
                &unit,
                &jit,
                "wasm_target_allows_par_fork",
                &[Word::int(tid)]
            )?,
            Value::Bool(prof.scheduler.allows_parallel_fork())
        );
        assert_eq!(
            call_jit(&unit, &jit, "wasm_target_dit_support", &[Word::int(tid)])?,
            Value::Int(i64::from(prof.dit_support.tag()).into())
        );
        assert_eq!(
            call_jit(&unit, &jit, "wasm_target_scheduler", &[Word::int(tid)])?,
            Value::Int(i64::from(prof.scheduler.tag()).into())
        );
        for (cid, carrier) in carriers {
            let want = lower_support_tag(prof.hooks.support_for(carrier));
            assert_eq!(
                call_jit(
                    &unit,
                    &jit,
                    "wasm_target_hook_support",
                    &[Word::int(tid), Word::int(cid)],
                )?,
                Value::Int(want.into())
            );
        }
    }

    // Fail-closed error checks across TargetHooks, LEB128 bounds, WasmGC, WASI, and @cryptosafe!
    let expect_atom = |v: Value, name: &str| -> Result<(), Box<dyn Error>> {
        let want_sym = unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing atom `{name}`"))?;
        if v != Value::atom(want_sym) {
            return Err(format!("expected #{name}, got {v:?}").into());
        }
        Ok(())
    };
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_target_hook_support",
            &[Word::int(99), Word::int(0)],
        )?,
        "invalidTarget",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_target_hook_support",
            &[Word::int(5), Word::int(99)],
        )?,
        "invalidCarrier",
    )?;
    expect_atom(
        call_jit(&unit, &jit, "wasm_bin_encode_u32", &[Word::int(-1)])?,
        "wasmBoundsError",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_bin_encode_i32",
            &[Word::int(3_000_000_000)],
        )?,
        "wasmBoundsError",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_gc_val_repr_stack_slots",
            &[Word::int(9), Word::bool(true)],
        )?,
        "invalidValRepr",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_wasi_check_grant",
            &[Word::int(5), Word::int(31), Word::bool(false)],
        )?,
        "targetBlocker",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_wasi_check_grant",
            &[Word::int(2), Word::int(1), Word::bool(false)],
        )?,
        "permissionDenied",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_wasi_check_grant",
            &[Word::int(0), Word::int(1), Word::bool(true)],
        )?,
        "cryptosafeViolation",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_wasi_emit_import_module",
            &[Word::int(0), Word::bool(false)],
        )?,
        "permissionDenied",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_wasi_emit_import_module",
            &[Word::int(32), Word::bool(false)],
        )?,
        "permissionDenied",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_wasi_emit_import_module",
            &[Word::int(1), Word::bool(true)],
        )?,
        "cryptosafeViolation",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_bin_emit_canon_nan_f64",
            &[Word::int(4_294_967_296)],
        )?,
        "wasmBoundsError",
    )?;
    expect_atom(
        call_jit(
            &unit,
            &jit,
            "wasm_bin_emit_ct_select_i64",
            &[Word::int(4_294_967_296), Word::int(0), Word::int(1)],
        )?,
        "wasmBoundsError",
    )?;
    Ok(())
}

#[test]
fn wasm_backend_emitted_binaries_decode_validate_and_execute_in_v8() -> TestRes {
    let (unit, jit) = compile_combined_jit()?;

    // 1. Exact LEB128 spec test vectors
    assert_eq!(
        value_to_wasm_bytes(
            &call_jit(&unit, &jit, "wasm_bin_encode_u32", &[Word::int(624_485)])?,
            "u32"
        )?,
        vec![0xe5, 0x8e, 0x26]
    );
    assert_eq!(
        value_to_wasm_bytes(
            &call_jit(&unit, &jit, "wasm_bin_encode_i32", &[Word::int(-123_456)])?,
            "i32"
        )?,
        vec![0xc0, 0xbb, 0x78]
    );
    assert_eq!(
        value_to_wasm_bytes(
            &call_jit(&unit, &jit, "wasm_bin_encode_i32", &[Word::int(-64)])?,
            "i32_m64"
        )?,
        vec![0x40]
    );
    assert_eq!(
        value_to_wasm_bytes(
            &call_jit(&unit, &jit, "wasm_bin_encode_i32", &[Word::int(-65)])?,
            "i32_m65"
        )?,
        vec![0xbf, 0x7f]
    );
    assert_eq!(
        value_to_wasm_bytes(
            &call_jit(&unit, &jit, "wasm_bin_encode_i64", &[Word::int(i64::MAX)])?,
            "i64_max"
        )?,
        vec![0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00]
    );
    assert_eq!(
        value_to_wasm_bytes(
            &call_jit(&unit, &jit, "wasm_bin_encode_i64", &[Word::int(i64::MIN)])?,
            "i64_min"
        )?,
        vec![0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f]
    );

    // 2. Emit all real WebAssembly modules from pure Zed running natively in JIT!
    let sum_bytes = value_to_wasm_bytes(
        &call_jit(&unit, &jit, "wasm_bin_emit_structured_sum_module", &[])?,
        "sum",
    )?;
    let gc_bytes = value_to_wasm_bytes(
        &call_jit(&unit, &jit, "wasm_gc_emit_demo_module", &[])?,
        "gc",
    )?;
    let wasi_bytes = value_to_wasm_bytes(
        &call_jit(
            &unit,
            &jit,
            "wasm_wasi_emit_import_module",
            &[Word::int(31), Word::bool(false)],
        )?,
        "wasi",
    )?;
    let wasi_net_bytes = value_to_wasm_bytes(
        &call_jit(
            &unit,
            &jit,
            "wasm_wasi_emit_import_module",
            &[Word::int(16), Word::bool(false)],
        )?,
        "wasi_net",
    )?;
    let shim_bytes = value_to_wasm_bytes(
        &call_jit(&unit, &jit, "wasm_wasi_emit_browser_shim_module", &[])?,
        "shim",
    )?;

    // Wrap wasm_bin_emit_canon_nan_f64(0) and wasm_bin_emit_ct_select_i64(0, 1, 2)
    // in minimal Wasm modules to verify live execution semantics in V8!
    let nan_ops = value_to_wasm_bytes(
        &call_jit(&unit, &jit, "wasm_bin_emit_canon_nan_f64", &[Word::int(0)])?,
        "nan_ops",
    )?;
    let mut nan_mod: Vec<u8> = vec![
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x06, 0x01, 0x60, 0x01, 0x7c, 0x01,
        0x7c, 0x03, 0x02, 0x01, 0x00, 0x07, 0x07, 0x01, 0x03, b'n', b'a', b'n', 0x00, 0x00,
    ];
    let nan_body_len = u8::try_from(1 + nan_ops.len() + 1)?;
    nan_mod.extend_from_slice(&[0x0a, nan_body_len + 2, 0x01, nan_body_len, 0x00]);
    nan_mod.extend_from_slice(&nan_ops);
    nan_mod.push(0x0b);

    let ct_ops = value_to_wasm_bytes(
        &call_jit(
            &unit,
            &jit,
            "wasm_bin_emit_ct_select_i64",
            &[Word::int(0), Word::int(1), Word::int(2)],
        )?,
        "ct_ops",
    )?;
    let mut ct_mod: Vec<u8> = vec![
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x08, 0x01, 0x60, 0x03, 0x7e, 0x7e,
        0x7e, 0x01, 0x7e, 0x03, 0x02, 0x01, 0x00, 0x07, 0x06, 0x01, 0x02, b'c', b't', 0x00, 0x00,
    ];
    let ct_body_len = u8::try_from(1 + ct_ops.len() + 1)?;
    ct_mod.extend_from_slice(&[0x0a, ct_body_len + 2, 0x01, ct_body_len, 0x00]);
    ct_mod.extend_from_slice(&ct_ops);
    ct_mod.push(0x0b);

    // Emit ZIR-lowered WasmGC module + Gamma-clamp + exact i31 boundaries via RtContext!
    let (zir_bytes, gamma_bytes, i31_min_bytes, i31_max_bytes) = {
        let mut ctx = RtContext::default();
        let ops_w = make_int_vec_word(&mut ctx, &[1, 1, 2, 6, 7, 8])?;
        let args_w = make_int_vec_word(&mut ctx, &[999, 10, 22, 2, 10, 0])?;
        let tgt_w = OwnedWord::from_scalar(Word::int(5))?;
        let cs_w = OwnedWord::from_scalar(Word::bool(true))?;
        let non_cs_w = OwnedWord::from_scalar(Word::bool(false))?;
        let val = call_jit_owned(
            &unit,
            &jit,
            &mut ctx,
            "wasm_emit_zir_module",
            &[&ops_w, &args_w, &tgt_w, &cs_w],
        )?;
        // Gamma clamp: const -9, clamp to 42 -> 42
        let g_ops_w = make_int_vec_word(&mut ctx, &[1, 5])?;
        let g_args_w = make_int_vec_word(&mut ctx, &[-9, 42])?;
        let g_val = call_jit_owned(
            &unit,
            &jit,
            &mut ctx,
            "wasm_emit_zir_module",
            &[&g_ops_w, &g_args_w, &tgt_w, &non_cs_w],
        )?;
        // Exact i31ref signed 31-bit boundaries [-2^30, 2^30 - 1]
        let i31_ops_w = make_int_vec_word(&mut ctx, &[7])?;
        let i31_min_a = make_int_vec_word(&mut ctx, &[-1_073_741_824])?;
        let i31_max_a = make_int_vec_word(&mut ctx, &[1_073_741_823])?;
        let i31_min_v = call_jit_owned(
            &unit,
            &jit,
            &mut ctx,
            "wasm_emit_zir_module",
            &[&i31_ops_w, &i31_min_a, &tgt_w, &non_cs_w],
        )?;
        let i31_max_v = call_jit_owned(
            &unit,
            &jit,
            &mut ctx,
            "wasm_emit_zir_module",
            &[&i31_ops_w, &i31_max_a, &tgt_w, &non_cs_w],
        )?;
        // P0-1 fail-closed refusals for out-of-range i31ref immediates!
        let inv_sym = unit
            .interner
            .get("invalidZirOp")
            .ok_or("missing invalidZirOp atom")?;
        for bad_i31 in [3_000_000_000_i64, 1_073_741_824, -1_073_741_825] {
            let bad_a = make_int_vec_word(&mut ctx, &[bad_i31])?;
            let bad_r = call_jit_owned(
                &unit,
                &jit,
                &mut ctx,
                "wasm_emit_zir_module",
                &[&i31_ops_w, &bad_a, &tgt_w, &non_cs_w],
            )?;
            assert_eq!(bad_r, Value::atom(inv_sym));
            ctx.heap.release(bad_a).map_err(|e| format!("{e:?}"))?;
        }
        // Also verify SecretBranch (op=9) and GammaClamp (op=5) are rejected in @cryptosafe!
        let bad_ops_w = make_int_vec_word(&mut ctx, &[9])?;
        let bad_args_w = make_int_vec_word(&mut ctx, &[0])?;
        let bad_val = call_jit_owned(
            &unit,
            &jit,
            &mut ctx,
            "wasm_emit_zir_module",
            &[&bad_ops_w, &bad_args_w, &tgt_w, &cs_w],
        )?;
        let bad_gamma_cs = call_jit_owned(
            &unit,
            &jit,
            &mut ctx,
            "wasm_emit_zir_module",
            &[&g_ops_w, &g_args_w, &tgt_w, &cs_w],
        )?;
        let cs_sym = unit
            .interner
            .get("cryptosafeViolation")
            .ok_or("missing cryptosafeViolation atom")?;
        assert_eq!(bad_val, Value::atom(cs_sym));
        assert_eq!(bad_gamma_cs, Value::atom(cs_sym));
        for owned in [
            ops_w, args_w, tgt_w, cs_w, non_cs_w, g_ops_w, g_args_w, i31_ops_w, i31_min_a,
            i31_max_a, bad_ops_w, bad_args_w,
        ] {
            ctx.heap.release(owned).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
        (
            value_to_wasm_bytes(&val, "zir_wasm")?,
            value_to_wasm_bytes(&g_val, "gamma_wasm")?,
            value_to_wasm_bytes(&i31_min_v, "i31_min")?,
            value_to_wasm_bytes(&i31_max_v, "i31_max")?,
        )
    };

    // 3. Deterministic Rust binary validator (plus negative control on truncated/bad magic!)
    assert_eq!(
        validate_wasm_binary_structure(&sum_bytes)?,
        vec![1, 3, 7, 10]
    );
    assert_eq!(
        validate_wasm_binary_structure(&gc_bytes)?,
        vec![1, 3, 7, 10]
    );
    assert_eq!(
        validate_wasm_binary_structure(&wasi_bytes)?,
        vec![1, 2, 3, 7, 10]
    );
    assert_eq!(
        validate_wasm_binary_structure(&wasi_net_bytes)?,
        vec![1, 2, 3, 7, 10]
    );
    assert_eq!(
        validate_wasm_binary_structure(&shim_bytes)?,
        vec![1, 3, 5, 6, 7, 10]
    );
    assert_eq!(
        validate_wasm_binary_structure(&zir_bytes)?,
        vec![1, 3, 7, 10]
    );
    assert_eq!(
        validate_wasm_binary_structure(&gamma_bytes)?,
        vec![1, 3, 7, 10]
    );
    assert_eq!(
        validate_wasm_binary_structure(&i31_min_bytes)?,
        vec![1, 3, 7, 10]
    );
    assert_eq!(
        validate_wasm_binary_structure(&i31_max_bytes)?,
        vec![1, 3, 7, 10]
    );
    for (label, bytes, exp_name) in [
        ("gc", &gc_bytes, b"run".as_slice()),
        ("zir", &zir_bytes, b"entry".as_slice()),
        ("gamma", &gamma_bytes, b"entry".as_slice()),
        ("i31_min", &i31_min_bytes, b"entry".as_slice()),
        ("i31_max", &i31_max_bytes, b"entry".as_slice()),
    ] {
        assert!(
            bytes
                .windows(2)
                .any(|w| w == [0x4e, 0x02] || w == [0x4e, 0x01]),
            "{label}: missing WasmGC 2.0 rec group"
        );
        assert!(
            bytes.windows(exp_name.len()).any(|w| w == exp_name),
            "{label}: missing expected export"
        );
        assert_eq!(
            bytes.last().copied(),
            Some(0x0b),
            "{label}: missing end opcode"
        );
    }
    assert!(validate_wasm_binary_structure(&sum_bytes[..sum_bytes.len() - 1]).is_err());
    assert!(validate_wasm_binary_structure(&[1, 2, 3, 4, 1, 0, 0, 0]).is_err());

    // 4. Live V8 WebAssembly.validate + WebAssembly.instantiate execution of ALL 11 emitted binaries!
    let js = format!(
        r#"
const assert = require('node:assert/strict');
const sumBytes = {sum};
const gcBytes = {gc};
const wasiBytes = {wasi};
const wasiNetBytes = {wasi_net};
const shimBytes = {shim};
const zirBytes = {zir};
const gammaBytes = {gamma};
const i31MinBytes = {i31_min};
const i31MaxBytes = {i31_max};
const nanBytes = {nan};
const ctBytes = {ct};

const hasWasmGc = WebAssembly.validate(new Uint8Array([0,97,115,109,1,0,0,0,1,5,1,95,1,126,0]));
for (const [name, b] of [['sum', sumBytes], ['wasi', wasiBytes], ['wasiNet', wasiNetBytes], ['shim', shimBytes], ['nan', nanBytes], ['ct', ctBytes]]) {{
  assert.equal(WebAssembly.validate(b), true, name + ' module invalid');
}}
if (hasWasmGc) {{
  for (const [name, b] of [['gc', gcBytes], ['zir', zirBytes], ['gamma', gammaBytes], ['i31Min', i31MinBytes], ['i31Max', i31MaxBytes]]) {{
    assert.equal(WebAssembly.validate(b), true, name + ' module invalid');
  }}
}}

const sumInst = new WebAssembly.Instance(new WebAssembly.Module(sumBytes));
assert.equal(sumInst.exports.sum_to(10n), 55n);
assert.equal(sumInst.exports.sum_to(0n), 0n);
assert.equal(sumInst.exports.sum_to(-4n), 0n);

if (hasWasmGc) {{
  const gcInst = new WebAssembly.Instance(new WebAssembly.Module(gcBytes));
  assert.equal(gcInst.exports.run(), 42n);
}}

const wasiImports = {{
  'wasi:cli/stdout@0.2.0': {{ 'get-stdout': () => 1 }},
  'wasi:io/streams@0.2.0': {{ '[method]output-stream.blocking-write-and-flush': () => {{}} }},
  'wasi:filesystem/types@0.2.0': {{ '[method]descriptor.open-at': () => {{}} }},
  'wasi:clocks/monotonic-clock@0.2.0': {{ 'now': () => 12345n }},
  'wasi:random/random@0.2.0': {{ 'get-random-bytes': () => {{}} }},
  'wasi:sockets/tcp@0.2.0': {{ '[method]tcp-socket.start-connect': () => {{}} }},
}};
const wasiInst = new WebAssembly.Instance(new WebAssembly.Module(wasiBytes), wasiImports);
assert.equal(wasiInst.exports.wasi_probe(), 31);
const wasiNetInst = new WebAssembly.Instance(new WebAssembly.Module(wasiNetBytes), wasiImports);
assert.equal(wasiNetInst.exports.wasi_probe(), 16);

const shimInst = new WebAssembly.Instance(new WebAssembly.Module(shimBytes));
assert.equal(shimInst.exports.zed_browser_alloc(-64), -1);
assert.equal(shimInst.exports.zed_browser_alloc(2000000), -1);
assert.equal(shimInst.exports.zed_browser_handle_count(), 0);
const ptr = shimInst.exports.zed_browser_alloc(16);
assert.equal(ptr, 1024);
assert.equal(shimInst.exports.zed_browser_handle_count(), 1);
new Uint8Array(shimInst.exports.memory.buffer, ptr, 3).set([10, 20, 12]);
assert.equal(shimInst.exports.zed_browser_eval(ptr, 3), 42n);
assert.equal(shimInst.exports.zed_browser_free(ptr), 0);
assert.equal(shimInst.exports.zed_browser_free(ptr), 0); // idempotent double-free
assert.equal(shimInst.exports.zed_browser_handle_count(), 0);
// Arena bump pointer advances monotonically without overlapping prior allocations and grows linear memory cleanly!
const bigPtr = shimInst.exports.zed_browser_alloc(70000);
assert.ok(bigPtr >= ptr + 16);
assert.ok(shimInst.exports.memory.buffer.byteLength >= 131072);
new Uint8Array(shimInst.exports.memory.buffer, bigPtr + 69998, 2).set([11, 31]);
assert.equal(shimInst.exports.zed_browser_eval(bigPtr + 69998, 2), 42n);
assert.equal(shimInst.exports.zed_browser_free(bigPtr), 0);
assert.ok(shimInst.exports.zed_browser_alloc(8) >= bigPtr + 70000);

if (hasWasmGc) {{
  assert.equal(new WebAssembly.Instance(new WebAssembly.Module(zirBytes)).exports.entry(), 42n);
  assert.equal(new WebAssembly.Instance(new WebAssembly.Module(gammaBytes)).exports.entry(), 42n);
  assert.equal(new WebAssembly.Instance(new WebAssembly.Module(i31MinBytes)).exports.entry(), -1073741824n);
  assert.equal(new WebAssembly.Instance(new WebAssembly.Module(i31MaxBytes)).exports.entry(), 1073741823n);
}}

const nanInst = new WebAssembly.Instance(new WebAssembly.Module(nanBytes));
assert.equal(nanInst.exports.nan(3.5), 3.5);
const f64Buf = new ArrayBuffer(8);
const f64View = new Float64Array(f64Buf);
const u64View = new BigUint64Array(f64Buf);
u64View[0] = 0xfff8000000000042n;
f64View[0] = nanInst.exports.nan(f64View[0]);
assert.equal(u64View[0], 0x7ff8000000000000n);
u64View[0] = 0x8000000000000000n;
f64View[0] = nanInst.exports.nan(f64View[0]);
assert.equal(u64View[0], 0x8000000000000000n);

const ctInst = new WebAssembly.Instance(new WebAssembly.Module(ctBytes));
assert.equal(ctInst.exports.ct(42n, 99n, -1n), 42n);
assert.equal(ctInst.exports.ct(42n, 99n, 0n), 99n);
console.log('V8_WASMGC_WASI_SHIM_ALL_PASS');
"#,
        sum = bytes_to_js_array(&sum_bytes),
        gc = bytes_to_js_array(&gc_bytes),
        wasi = bytes_to_js_array(&wasi_bytes),
        wasi_net = bytes_to_js_array(&wasi_net_bytes),
        shim = bytes_to_js_array(&shim_bytes),
        zir = bytes_to_js_array(&zir_bytes),
        gamma = bytes_to_js_array(&gamma_bytes),
        i31_min = bytes_to_js_array(&i31_min_bytes),
        i31_max = bytes_to_js_array(&i31_max_bytes),
        nan = bytes_to_js_array(&nan_mod),
        ct = bytes_to_js_array(&ct_mod),
    );
    let out = run_node_script(&js)?;
    assert_eq!(out, "V8_WASMGC_WASI_SHIM_ALL_PASS");
    Ok(())
}
