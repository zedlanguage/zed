#![forbid(unsafe_code)]
//! Cross-target differential oracle for `R9-02a/edge-oracle` (`zed/backend/edge_tests.zed`
//! and `zed/backend/edge_tests/cross_bridge.zed`), proving bit-exact agreement across:
//! - Oracle: `zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped AOT ELF (`< 1 MB`, `0` compiler syms, `0` rpaths)
//! - Target 1: WebAssembly (WasmGC & Wasm SIMD128) validated & executed live in Node 22 V8
//! - Target 2: FPU-less MCU (RV32IM, Cortex-M4-no-FPU, Cortex-M0) decoded & executed on bit-accurate ISA simulators
//! - Target 3: Hardware synthesis (SystemVerilog-2012 & Verilog-2001) parsed, synthesis-audited & cycle-simulated.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::quant_simd::{
    LutQuantFormat, build_lut_matvec_tables, eval_lut_matvec_ref, pack_lut_matvec_weights,
    pack_lut_quant_1d, pack_t1_58_base3,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
    word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const WASM_FILES: &[&str] = &[
    "zed/backend/wasm/binary.zed",
    "zed/backend/wasm/gc.zed",
    "zed/backend/wasm/wasi.zed",
    "zed/backend/wasm.zed",
    "zed/backend/wasm_simd/lut_i4.zed",
    "zed/backend/wasm_simd/lut_t158.zed",
    "zed/backend/wasm_simd/browser_zed0.zed",
    "zed/backend/wasm_simd.zed",
];
const MCU_FILES: &[&str] = &[
    "zed/backend/mcu/targets.zed",
    "zed/backend/mcu/fixed.zed",
    "zed/backend/mcu/cordic.zed",
    "zed/backend/mcu/layout.zed",
    "zed/backend/mcu/emit.zed",
    "zed/backend/mcu.zed",
];
const HDL_FILES: &[&str] = &[
    "zed/backend/hdl/targets.zed",
    "zed/backend/hdl/digest.zed",
    "zed/backend/hdl/graph.zed",
    "zed/backend/hdl/pipeline.zed",
    "zed/backend/hdl/circuits.zed",
    "zed/backend/hdl/verilog.zed",
    "zed/backend/hdl.zed",
];
const EDGE_FILES: &[&str] = &[
    "zed/backend/edge_tests.zed",
    "zed/backend/edge_tests/cross_bridge.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load_files(paths: &[&str]) -> Result<String, Box<dyn Error>> {
    let mut buf = String::new();
    for rel in paths {
        buf.push_str(&fs::read_to_string(repo_root().join(rel))?);
        buf.push('\n');
    }
    Ok(buf)
}

fn load_all_edge_backends() -> Result<String, Box<dyn Error>> {
    let mut s = load_files(WASM_FILES)?;
    s.push_str(&load_files(MCU_FILES)?);
    s.push_str(&load_files(HDL_FILES)?);
    s.push_str(&load_files(EDGE_FILES)?);
    Ok(s)
}

fn compile_jit(src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "r9_edge_oracle.zed",
        src,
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
    unit: &CompiledUnit,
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
    if ctx.heap.live_objects() != 0 {
        return Err(format!("{name}: leaked live_objects={}", ctx.heap.live_objects()).into());
    }
    Ok(val)
}

fn value_to_i64(v: &Value, label: &str) -> Result<i64, Box<dyn Error>> {
    let Value::Int(bi) = v else {
        return Err(format!("{label}: expected Int, got {v:?}").into());
    };
    bi.to_i64()
        .ok_or_else(|| format!("{label}: int out of i64").into())
}

fn value_to_i64s(v: &Value, label: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let Value::Tuple(items) = v else {
        return Err(format!("{label}: expected Tuple/Vec, got {v:?}").into());
    };
    items
        .iter()
        .enumerate()
        .map(|(i, x)| value_to_i64(x, &format!("{label}[{i}]")))
        .collect()
}

fn value_to_bytes(v: &Value, label: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    value_to_i64s(v, label)?
        .into_iter()
        .enumerate()
        .map(|(i, n)| u8::try_from(n).map_err(|_| format!("{label}[{i}]: bad byte {n}").into()))
        .collect()
}

fn value_to_u32s(v: &Value, label: &str) -> Result<Vec<u32>, Box<dyn Error>> {
    value_to_i64s(v, label)?
        .into_iter()
        .enumerate()
        .map(|(i, n)| u32::try_from(n).map_err(|_| format!("{label}[{i}]: bad u32 {n}").into()))
        .collect()
}

fn verify_4way_and_elf(label: &str, src: &str) -> Result<(String, usize), Box<dyn Error>> {
    let rep =
        verify_differential_with_mode(label, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    let eq = rep.kernel_canonical == rep.jit_pre_pe_canonical
        && rep.jit_pre_pe_canonical == rep.jit_post_pe_canonical
        && rep.jit_post_pe_canonical == rep.aot_canonical;
    if !eq
        || rep.max_check_executions > 1
        || rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES
        || rep.kernel_canonical.starts_with("err:")
    {
        return Err(format!(
            "{label}: k={} pre={} post={} aot={} chk={} elf={}",
            rep.kernel_canonical,
            rep.jit_pre_pe_canonical,
            rep.jit_post_pe_canonical,
            rep.aot_canonical,
            rep.max_check_executions,
            rep.aot_size_bytes
        )
        .into());
    }
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    let tmp = std::env::temp_dir().join(format!("zed-edge-aot-{}-{label}", std::process::id()));
    let mut cfg = BuildConfig::new(&tmp);
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let _ = build_aot(&unit, &cfg)?;
    let elf = fs::read(&tmp)?;
    let _ = fs::remove_file(&tmp);
    check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        extract_elf_rpaths(&elf)?.is_empty(),
        "{label}: unexpected host rpaths in stripped AOT ELF"
    );
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            if sym.contains(bad) {
                return Err(format!("{label}: disallowed compiler symbol `{sym}`").into());
            }
        }
    }
    eprintln!(
        "r9_edge_oracle[{label}]: 4-way PASS canonical={} elf={}B rpaths=0",
        rep.aot_canonical,
        elf.len()
    );
    Ok((rep.aot_canonical, elf.len()))
}

fn u8_js(bytes: &[u8]) -> String {
    let s: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("new Uint8Array([{}])", s.join(","))
}

fn i8_js(vals: &[i8]) -> String {
    let s: Vec<String> = vals.iter().map(i8::to_string).collect();
    format!("new Int8Array([{}])", s.join(","))
}

fn i32_js(vals: &[i32]) -> String {
    let s: Vec<String> = vals.iter().map(i32::to_string).collect();
    format!("[{}]", s.join(","))
}

fn run_node(script: &str) -> Result<String, Box<dyn Error>> {
    let out = Command::new("node").arg("-e").arg(script).output()?;
    if !out.status.success() {
        return Err(format!(
            "node failed ({}):\nstdout: {}\nstderr: {}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(String::from_utf8(out.stdout)?.trim().to_string())
}

#[path = "r9_edge_oracle/sim.rs"]
mod sim;
use sim::{exec_rv32im, exec_thumb, parse_and_audit_rtl, simulate_parsed_rtl};

#[test]
fn edge_oracle_modules_parse_format_and_check_cleanly() -> TestRes {
    for rel in EDGE_FILES {
        let src = fs::read_to_string(repo_root().join(rel))?;
        assert!(src.lines().count() <= 500, "{rel} > 500 LOC");
        let mut intr = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut intr, SyntaxMode::DotAssign);
        assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
        let fmt1 = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        assert!(!fmt1.changed, "{rel}: CanonFmt(DotAssign) drift");
        let fmt2 =
            format_source_canonical_with_mode(FileId(1), &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(fmt1.formatted, fmt2.formatted, "{rel}: non-idempotent fmt");
    }
    let standalone = format!(
        "{}\nmain() -> int = edge_tests_self_check();\n",
        load_files(&[EDGE_FILES[0]])?
    );
    let _ = compile_jit(&standalone)?;
    let composed = format!(
        "{}\nmain() -> int = edge_tests_self_check();\n",
        load_all_edge_backends()?
    );
    let _ = compile_jit(&composed)?;
    Ok(())
}

#[test]
fn edge_oracle_4way_differential_parity_and_stripped_elfs() -> TestRes {
    // 1. Standalone edge_tests.zed 4-way differential parity + < 1 MB stripped AOT ELF.
    let edge_src = load_files(&[EDGE_FILES[0]])?;
    let standalone = format!("{edge_src}\nmain() -> int = edge_tests_self_check();\n");
    let (c_alone, _) = verify_4way_and_elf("edge_standalone", &standalone)?;
    assert!(c_alone.starts_with("int:"));

    // 2. Composed edge_tests + Wasm/WasmSIMD 4-way differential parity + < 1 MB ELF.
    let wasm_comp = format!(
        "{}\n{edge_src}\nmain() -> int = edge_tests_self_check() + wasm_emit_self_check() + wasm_simd_self_check();\n",
        load_files(WASM_FILES)?
    );
    let (c_wasm, _) = verify_4way_and_elf("edge_composed_wasm", &wasm_comp)?;
    assert!(c_wasm.starts_with("int:"));

    // 3. Composed edge_tests + MCU 4-way differential parity + < 1 MB ELF.
    let mcu_comp = format!(
        "{}\n{edge_src}\nmain() -> int = edge_tests_self_check() + mcu_o1_hooks_and_fixed_probe(7) + fixed_mul(fixed_fmt_q16_16(2), 98304, 131072).value;\n",
        load_files(MCU_FILES)?
    );
    let (c_mcu, _) = verify_4way_and_elf("edge_composed_mcu", &mcu_comp)?;
    assert!(c_mcu.starts_with("int:"));

    // 4. Composed edge_tests + HDL 4-way differential parity + < 1 MB ELF.
    let hdl_comp = format!(
        "{}\n{edge_src}\nmain() -> int = {{ g = hdl_build_fir_alu_dag(); s = hdl_schedule_pipeline_raw(g, 1, 6).sched; y = hdl_sim_cycles_raw(g, s, 5, 1, 1, [10, 20, 7, 15, 1]); edge_tests_self_check() + (if edge_get_i(y, 0, -1) == edge_oracle_fir_mac(10, 20, 7, 15, 1) then 1 else 0) }};\n",
        load_files(HDL_FILES)?
    );
    let (c_hdl, _) = verify_4way_and_elf("edge_composed_hdl", &hdl_comp)?;
    assert!(c_hdl.starts_with("int:"));
    Ok(())
}

#[test]
fn edge_oracle_cross_target_live_execution_parity() -> TestRes {
    let extra = r#"
oracle_fir_batch() -> [int] = [
    edge_oracle_fir_mac(10, 20, 7, 15, 1),
    edge_oracle_fir_mac(10, 20, 7, 15, 0),
    edge_oracle_fir_mac(100, 250, 40, 99, 1),
    edge_oracle_fir_mac(65530, 12, 300, 1234, 1),
    edge_oracle_fir_mac(42, 9, 11, 77, 0),
    edge_oracle_fir_mac(0, 0, 0, 0, 0),
];
oracle_i4_case() -> int = edge_oracle_i4_dot([-8, 7, -3, 4, 0, -1, 6, -5, 2, 7, -8, 3, 1, -2, 5, -4], [-128, 127, 10, -25, 99, -40, 13, 60, -7, 18, 55, -12, 4, 80, -33, 21]);
oracle_t158_case() -> int = edge_oracle_t158_dot([-1, 0, 1, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, 1, -1], [-128, 127, 11, -30, 44, 5, -19, 70, 8, -22, 61, 14, -9, 35, 100]);
oracle_iir_batch() -> [int] = edge_oracle_iir_trace([13, 27, 1024, 65500, 5, 999, 0, 77]);
oracle_sys_batch(d_h: int, d_v: int) -> [int] = edge_oracle_systolic_trace(
    [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170, 180, 190, 200, 210, 220, 230, 240],
    d_h,
    d_v,
);
oracle_cordic_dsp() -> [int] = {
    d = mcu_eval_dsp_kernel(3, 2, 536870912, 536870912, 1073741824);
    [if d.ok then 1 else 0, d.sin_q30, d.cos_q30, d.atan2_q30, d.exp_q30, d.sqrt_q30]
};
main() -> int = edge_tests_self_check();
"#;
    let src = format!("{}\n{extra}\n", load_all_edge_backends()?);
    let (unit, jit) = compile_jit(&src)?;

    // === 1. WORKLOAD 1 (FIR/MAC): 7-ENGINE BIT-EXACT PARITY ===
    // zed-kernel (verified via 4-way!) == Node22 V8 WasmGC == RV32IM == Cortex-M4 == Cortex-M0 == HDL SV2012 == HDL V2001!
    let fir_oracle: Vec<u64> =
        value_to_i64s(&call_jit(&unit, &jit, "oracle_fir_batch", &[])?, "fir_o")?
            .into_iter()
            .map(|v| v as u64)
            .collect();
    assert_eq!(fir_oracle, vec![81, 5, 820, 912, 103, 0]);
    let fir_k_check = format!(
        "{}\nmain() -> int = edge_oracle_fir_mac(10, 20, 7, 15, 1) * 10000 + edge_oracle_fir_mac(100, 250, 40, 99, 1);\n",
        load_files(&[EDGE_FILES[0]])?
    );
    let (k_canon, _) = verify_4way_and_elf("fir_kernel_oracle", &fir_k_check)?;
    assert_eq!(k_canon, "int:810820");

    // Target 1 (WasmGC) + Target 2 (MCU RV32IM, Cortex-M4, Cortex-M0) on exact FIR true-branch vectors!
    let fir_true_cases = [
        (10_i32, 20_i32, 7_i32, 15_i32, 81_i32),
        (100, 250, 40, 99, 820),
        (500, 1200, 310, 88, 4330),
    ];
    let rv_fir_w = value_to_u32s(
        &call_jit(&unit, &jit, "edge_mcu_emit_fir_words", &[Word::int(3)])?,
        "rv_fir",
    )?;
    let m4_fir_w = value_to_u32s(
        &call_jit(&unit, &jit, "edge_mcu_emit_fir_words", &[Word::int(2)])?,
        "m4_fir",
    )?;
    let m0_fir_w = value_to_u32s(
        &call_jit(&unit, &jit, "edge_mcu_emit_fir_words", &[Word::int(1)])?,
        "m0_fir",
    )?;
    assert!(!rv_fir_w.is_empty() && !m4_fir_w.is_empty() && !m0_fir_w.is_empty());

    for &(x0, x1, x2, x3, want) in &fir_true_cases {
        let k_val = value_to_i64(
            &call_jit(
                &unit,
                &jit,
                "edge_oracle_fir_mac",
                &[
                    Word::int(x0.into()),
                    Word::int(x1.into()),
                    Word::int(x2.into()),
                    Word::int(x3.into()),
                    Word::int(1),
                ],
            )?,
            "fir_k",
        )?;
        assert_eq!(k_val, i64::from(want));
        // Execute real emitted RV32IM, Cortex-M4, and Cortex-M0 instruction streams!
        let mut rv_r = [0_i32; 32];
        rv_r[2] = 1024;
        rv_r[4] = x0;
        rv_r[5] = x1;
        rv_r[6] = x2;
        rv_r[7] = 3;
        assert_eq!(
            exec_rv32im(&rv_fir_w, rv_r)?[3],
            want,
            "RV32IM FIR mismatch"
        );
        let mut th_r = [0_i32; 16];
        th_r[13] = 1024;
        th_r[4] = x0;
        th_r[5] = x1;
        th_r[6] = x2;
        th_r[7] = 3;
        assert_eq!(
            exec_thumb(&m4_fir_w, th_r, false)?[3],
            want,
            "Cortex-M4 FIR mismatch"
        );
        assert_eq!(
            exec_thumb(&m0_fir_w, th_r, true)?[3],
            want,
            "Cortex-M0 FIR mismatch"
        );
    }

    let rv_mac_w = value_to_u32s(
        &call_jit(
            &unit,
            &jit,
            "edge_mcu_emit_mac_fixed_words",
            &[Word::int(3)],
        )?,
        "rv_mac",
    )?;
    let m4_mac_w = value_to_u32s(
        &call_jit(
            &unit,
            &jit,
            "edge_mcu_emit_mac_fixed_words",
            &[Word::int(2)],
        )?,
        "m4_mac",
    )?;
    let (x, a, b, c) = (12000_i32, 5000_i32, 70000_i32, 12345_i32);
    let mac32 = x.wrapping_add(a).wrapping_mul(b).wrapping_sub(c);
    let mul_hi = ((i64::from(mac32) * i64::from(x)) >> 32) as i32;
    let want_mcu_mac = mac32.wrapping_add(mul_hi.wrapping_add(mul_hi >> 2));
    let mut rv_m = [0_i32; 32];
    rv_m[2] = 1024;
    rv_m[4] = x;
    rv_m[5] = a;
    rv_m[6] = b;
    rv_m[7] = c;
    assert_eq!(
        exec_rv32im(&rv_mac_w, rv_m)?[3],
        want_mcu_mac,
        "RV32IM MAC+MULH mismatch"
    );
    let mut m4_m = [0_i32; 16];
    m4_m[13] = 1024;
    m4_m[4] = x;
    m4_m[5] = a;
    m4_m[6] = b;
    m4_m[7] = c;
    assert_eq!(
        exec_thumb(&m4_mac_w, m4_m, false)?[3],
        want_mcu_mac,
        "Cortex-M4 MAC+SMULL mismatch"
    );

    // === 3. WORKLOAD 3 (QUANTIZED i4 & #t1_58 SIMD128) IN LIVE NODE 22 V8 VS ZED-KERNEL ===
    let i4_oracle = value_to_i64(&call_jit(&unit, &jit, "oracle_i4_case", &[])?, "i4_o")?;
    let t158_oracle = value_to_i64(&call_jit(&unit, &jit, "oracle_t158_case", &[])?, "t158_o")?;
    let i4_w: [i8; 16] = [-8, 7, -3, 4, 0, -1, 6, -5, 2, 7, -8, 3, 1, -2, 5, -4];
    let i4_a: [i8; 16] = [
        -128, 127, 10, -25, 99, -40, 13, 60, -7, 18, 55, -12, 4, 80, -33, 21,
    ];
    let i4_pack = pack_lut_quant_1d(LutQuantFormat::I4, &i4_w)?;
    let t158_w: [i8; 15] = [-1, 0, 1, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, 1, -1];
    let t158_a: [i8; 15] = [
        -128, 127, 11, -30, 44, 5, -19, 70, 8, -22, 61, 14, -9, 35, 100,
    ];
    let t158_pack = pack_t1_58_base3(&t158_w)?;
    let mv_w_rm: Vec<i8> = (0..48)
        .map(|k| match k % 3 {
            0 => -1,
            1 => 0,
            _ => 1,
        })
        .collect();
    let mv_a: Vec<i8> = [-128, 127, 15, -40, 22, -7].to_vec();
    let mv_pack = pack_lut_matvec_weights(LutQuantFormat::T158Pair, 8, 6, &mv_w_rm)?;
    let mv_luts = build_lut_matvec_tables(LutQuantFormat::T158Pair, &mv_a);
    let mut mv_want = vec![0_i32; 8];
    eval_lut_matvec_ref(
        LutQuantFormat::T158Pair,
        8,
        6,
        &mv_pack,
        &mv_a,
        &mut mv_want,
    )?;

    let i4_mod = value_to_bytes(
        &call_jit(
            &unit,
            &jit,
            "ws_emit_i4_dot_module",
            &[Word::int(5), Word::bool(false), Word::bool(false)],
        )?,
        "i4_mod",
    )?;
    let b3_mod = value_to_bytes(
        &call_jit(
            &unit,
            &jit,
            "ws_emit_t158_base3_dot_module",
            &[Word::int(5), Word::bool(false), Word::bool(false)],
        )?,
        "b3_mod",
    )?;
    let mv_mod = value_to_bytes(
        &call_jit(
            &unit,
            &jit,
            "ws_emit_t158_matvec_module",
            &[Word::int(5), Word::bool(false), Word::bool(false)],
        )?,
        "mv_mod",
    )?;
    let js = format!(
        r#"
const assert = require('node:assert/strict');
const i4m = {i4m}; assert.equal(WebAssembly.validate(i4m), true);
const i4i = new WebAssembly.Instance(new WebAssembly.Module(i4m));
new Uint8Array(i4i.exports.memory.buffer, 0, {i4_pl}).set({i4_p});
new Int8Array(i4i.exports.memory.buffer, 1024, 16).set({i4_a});
assert.equal(i4i.exports.i4_dot(0, 1024, 16), {i4_oracle}n);
const b3m = {b3m}; assert.equal(WebAssembly.validate(b3m), true);
const b3i = new WebAssembly.Instance(new WebAssembly.Module(b3m));
new Uint8Array(b3i.exports.memory.buffer, 0, {b3_pl}).set({b3_p});
new Int8Array(b3i.exports.memory.buffer, 1024, 15).set({b3_a});
assert.equal(b3i.exports.t158_base3_dot(0, 1024, 15), {t158_oracle}n);
const mvm = {mvm}; assert.equal(WebAssembly.validate(mvm), true);
const mvi = new WebAssembly.Instance(new WebAssembly.Module(mvm));
new Uint8Array(mvi.exports.memory.buffer, 0, {mv_pl}).set({mv_p});
new Uint8Array(mvi.exports.memory.buffer, 2048, {mv_ll}).set({mv_l});
mvi.exports.t158_matvec(0, 2048, 8192, 8, 6);
assert.deepEqual(Array.from(new Int32Array(mvi.exports.memory.buffer, 8192, 8)), {mv_w});
console.log('EDGE_V8_ALL_PASS');
"#,
        i4m = u8_js(&i4_mod),
        i4_pl = i4_pack.len(),
        i4_p = u8_js(&i4_pack),
        i4_a = i8_js(&i4_a),
        b3m = u8_js(&b3_mod),
        b3_pl = t158_pack.len(),
        b3_p = u8_js(&t158_pack),
        b3_a = i8_js(&t158_a),
        mvm = u8_js(&mv_mod),
        mv_pl = mv_pack.len(),
        mv_p = u8_js(&mv_pack),
        mv_ll = mv_luts.len(),
        mv_l = u8_js(&mv_luts),
        mv_w = i32_js(&mv_want),
    );
    assert_eq!(run_node(&js)?, "EDGE_V8_ALL_PASS");

    // === 4. WORKLOAD 4 (Fixed(16,16) SATURATING MAC + CORDIC < 2 ULP VS IEEE-754 f64) ===
    assert_eq!(
        value_to_i64(
            &call_jit(&unit, &jit, "edge_mcu_fixed_cordic_check", &[])?,
            "fx_c"
        )?,
        4
    );
    let dsp = value_to_i64s(
        &call_jit(&unit, &jit, "oracle_cordic_dsp", &[])?,
        "cordic_dsp",
    )?;
    assert_eq!(dsp[0], 1);
    let q30 = (1_u64 << 30) as f64;
    let chk_ulp = |got: i64, ideal: f64, lbl: &str| -> TestRes {
        let want = (ideal * q30).round() as i64;
        assert!(
            (got - want).abs() < 2,
            "{lbl}: got={got} want={want} diff={}",
            (got - want).abs()
        );
        Ok(())
    };
    chk_ulp(dsp[1], (0.5_f64).sin(), "cordic_sin(0.5)")?;
    chk_ulp(dsp[2], (0.5_f64).cos(), "cordic_cos(0.5)")?;
    chk_ulp(dsp[3], 0.5_f64, "cordic_atan2(sin,cos)")?;
    chk_ulp(dsp[4], (0.5_f64).exp(), "cordic_exp(0.5)")?;
    chk_ulp(dsp[5], (1.0_f64).sqrt(), "cordic_sqrt(1.0)")?;

    // === 5. WORKLOADS 1, 5, 6 (HDL SV2012 & V2001 PARSED-AST RTL CYCLE PARITY) ===
    let fir_tr: [u64; 30] = [
        10, 20, 7, 15, 1, 10, 20, 7, 15, 0, 100, 250, 40, 99, 1, 65530, 12, 300, 1234, 1, 42, 9,
        11, 77, 0, 0, 0, 0, 0, 0,
    ];
    let fir_unpipe: Vec<u64> = value_to_i64s(
        &call_jit(&unit, &jit, "edge_hdl_sim_fir", &[Word::int(6)])?,
        "hf0",
    )?
    .into_iter()
    .map(|v| v as u64)
    .collect();
    let fir_pipe: Vec<u64> = value_to_i64s(
        &call_jit(&unit, &jit, "edge_hdl_sim_fir", &[Word::int(2)])?,
        "hf1",
    )?
    .into_iter()
    .map(|v| v as u64)
    .collect();
    assert_eq!(
        fir_unpipe, fir_oracle,
        "HDL unpipelined FIR != zed-kernel oracle"
    );
    assert_eq!(
        &fir_pipe[1..6],
        &fir_oracle[0..5],
        "HDL retimed FIR latency=1 != zed-kernel oracle"
    );
    for (md, want) in [(6_i64, &fir_unpipe), (2_i64, &fir_pipe)] {
        for (d, sv) in [(0_i64, true), (1_i64, false)] {
            let rtl = String::from_utf8(value_to_bytes(
                &call_jit(
                    &unit,
                    &jit,
                    "edge_hdl_emit_fir",
                    &[Word::int(md), Word::int(d)],
                )?,
                "h_fir",
            )?)?;
            assert_eq!(
                &simulate_parsed_rtl(&parse_and_audit_rtl(&rtl, sv)?, 5, 1, &fir_tr)?,
                want
            );
        }
    }
    let iir_tr: [u64; 8] = [13, 27, 1024, 65500, 5, 999, 0, 77];
    let iir_oracle: Vec<u64> =
        value_to_i64s(&call_jit(&unit, &jit, "oracle_iir_batch", &[])?, "iir_o")?
            .into_iter()
            .map(|v| v as u64)
            .collect();
    let iir_hdl: Vec<u64> =
        value_to_i64s(&call_jit(&unit, &jit, "edge_hdl_sim_iir", &[])?, "iir_h")?
            .into_iter()
            .map(|v| v as u64)
            .collect();
    assert_eq!(
        iir_hdl, iir_oracle,
        "HDL Delta(C)=1 IIR != zed-kernel oracle"
    );
    for (d, sv) in [(0_i64, true), (1_i64, false)] {
        let rtl = String::from_utf8(value_to_bytes(
            &call_jit(&unit, &jit, "edge_hdl_emit_iir", &[Word::int(d)])?,
            "h_iir",
        )?)?;
        assert_eq!(
            simulate_parsed_rtl(&parse_and_audit_rtl(&rtl, sv)?, 1, 1, &iir_tr)?,
            iir_oracle
        );
    }
    let sys_tr: [u64; 24] = [
        10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170, 180, 190, 200,
        210, 220, 230, 240,
    ];
    for (w0, w1, ii) in [(1_i64, 1_i64, 1_i64), (2_i64, 1_i64, 2_i64)] {
        let sys_oracle: Vec<u64> = value_to_i64s(
            &call_jit(
                &unit,
                &jit,
                "oracle_sys_batch",
                &[Word::int(w0 * ii), Word::int(w1 * ii)],
            )?,
            "sys_o",
        )?
        .into_iter()
        .map(|v| v as u64)
        .collect();
        let sys_h: Vec<u64> = value_to_i64s(
            &call_jit(
                &unit,
                &jit,
                "edge_hdl_sim_systolic",
                &[Word::int(w0), Word::int(w1), Word::int(ii)],
            )?,
            "sys_h",
        )?
        .into_iter()
        .map(|v| v as u64)
        .collect();
        assert_eq!(
            sys_h, sys_oracle,
            "HDL systolic != independent zed-kernel oracle ({w0},{w1},{ii})"
        );
        for (d, sv) in [(0_i64, true), (1_i64, false)] {
            let rtl = String::from_utf8(value_to_bytes(
                &call_jit(
                    &unit,
                    &jit,
                    "edge_hdl_emit_systolic",
                    &[Word::int(w0), Word::int(w1), Word::int(ii), Word::int(d)],
                )?,
                "h_sys",
            )?)?;
            assert_eq!(
                simulate_parsed_rtl(&parse_and_audit_rtl(&rtl, sv)?, 3, 1, &sys_tr)?,
                sys_oracle
            );
        }
    }
    Ok(())
}

#[test]
fn edge_oracle_adversarial_cross_target_blocker_parity() -> TestRes {
    let src = format!(
        "{}\nmain() -> int = edge_tests_self_check();\n",
        load_all_edge_backends()?
    );
    let (unit, jit) = compile_jit(&src)?;

    // 1. All 3 edge targets reject inadmissible inputs with ZERO false accepts!
    assert_eq!(
        value_to_i64(
            &call_jit(&unit, &jit, "edge_wasm_adversarial_check", &[])?,
            "w_adv"
        )?,
        8
    );
    // P0-1 regression: MCU (3..=5) & HDL (6..=8) MUST reject !is_total; Wasm (1..=2) admits !is_total.
    let non_total = unit
        .interner
        .get("nonTotalRejected")
        .ok_or("missing nonTotalRejected")?;
    for tid in 3..=8_i64 {
        assert_eq!(
            call_jit(
                &unit,
                &jit,
                "edge_check_admissible",
                &[
                    Word::int(tid),
                    Word::bool(false),
                    Word::bool(false),
                    Word::bool(false),
                    Word::bool(false),
                    Word::bool(false),
                    Word::bool(false)
                ]
            )?,
            Value::atom(non_total),
            "target {tid} must reject non-total"
        );
    }
    for tid in 1..=2_i64 {
        assert_eq!(
            value_to_i64(
                &call_jit(
                    &unit,
                    &jit,
                    "edge_check_admissible",
                    &[
                        Word::int(tid),
                        Word::bool(false),
                        Word::bool(false),
                        Word::bool(false),
                        Word::bool(false),
                        Word::bool(false),
                        Word::bool(false)
                    ]
                )?,
                "wasm_nt"
            )?,
            tid
        );
    }
    assert_eq!(
        value_to_i64(
            &call_jit(&unit, &jit, "edge_mcu_adversarial_check", &[])?,
            "m_adv"
        )?,
        9
    );
    assert_eq!(
        value_to_i64(
            &call_jit(&unit, &jit, "edge_hdl_adversarial_check", &[])?,
            "h_adv"
        )?,
        9
    );

    // 2. Exhaustive 8x11 cross-target capability matrix parity (zero invalid misses, fail-closed OOB).
    for tid in 1..=8_i64 {
        for cid in 1..=11_i64 {
            let disp = value_to_i64(
                &call_jit(
                    &unit,
                    &jit,
                    "edge_target_capability",
                    &[Word::int(tid), Word::int(cid)],
                )?,
                "cap",
            )?;
            assert!(
                (1..=3).contains(&disp),
                "bad disp {disp} for t={tid} c={cid}"
            );
            if cid == 9 {
                assert_eq!(disp, 3, "par_fork must be blocker on all edge targets");
            }
            if cid == 6 && tid >= 3 {
                assert_eq!(disp, 3, "f64 must be blocker on MCU/HDL");
            }
            if (cid == 7 || cid == 8) && tid >= 3 {
                assert_eq!(disp, 3, "dyn_alloc/rec must be blocker on MCU/HDL");
            }
        }
    }
    let inv_tgt = unit
        .interner
        .get("invalidEdgeTarget")
        .ok_or("missing invalidEdgeTarget")?;
    let inv_cap = unit
        .interner
        .get("invalidEdgeCap")
        .ok_or("missing invalidEdgeCap")?;
    assert_eq!(
        call_jit(
            &unit,
            &jit,
            "edge_target_capability",
            &[Word::int(99), Word::int(1)]
        )?,
        Value::atom(inv_tgt)
    );
    assert_eq!(
        call_jit(
            &unit,
            &jit,
            "edge_target_capability",
            &[Word::int(1), Word::int(99)]
        )?,
        Value::atom(inv_cap)
    );

    // 3. Independent simulator-level adversarial rejection checks (FPU opcode, VFP opcode, Thumb-2 on M0, #delay RTL).
    assert!(exec_rv32im(&[0x0000_0053, 0x0000_8067], [0; 32]).is_err());
    assert!(exec_thumb(&[0xee00_0a00, 0x4770], [0; 16], false).is_err());
    assert!(exec_thumb(&[0xfb04_f503, 0x4770], [0; 16], true).is_err());
    assert!(parse_and_audit_rtl("`timescale 1ns/1ps\nmodule zed_hdl_top (input logic clk);\nalways_comb begin\n#5;\nend\nendmodule\n", true).is_err());
    Ok(())
}

fn compiled_wasm(src: &str, host: zed_codegen::wasm::WasmHost) -> Result<Vec<u8>, Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "wasm_oracle.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    Ok(zed_codegen::wasm::compile_wasm(
        &unit.elaborated().ok_or("missing ZIR")?.module,
        &unit.interner,
        unit.atoms,
        host,
    )?)
}

struct WasmFile(PathBuf);
impl Drop for WasmFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn engines(label: &str, bytes: &[u8]) -> Result<(String, String), Box<dyn Error>> {
    let file = WasmFile(
        std::env::temp_dir().join(format!("zed-wasm-{}-{label}.wasm", std::process::id())),
    );
    fs::write(&file.0, bytes)?;
    let opt = Command::new("wasm-opt")
        .args(["--enable-simd", "--enable-bulk-memory", "-o"])
        .arg(std::path::Path::new("/dev/null"))
        .arg(&file.0)
        .output()?;
    assert!(
        opt.status.success(),
        "{label}: {}",
        String::from_utf8_lossy(&opt.stderr)
    );
    let wt = Command::new("wasmtime")
        .args(["run", "--invoke", "main"])
        .arg(&file.0)
        .output()?;
    assert!(
        wt.status.success(),
        "{label}: {}",
        String::from_utf8_lossy(&wt.stderr)
    );
    let node = run_node(&format!(
        "WebAssembly.instantiate({}).then(x=>console.log(String(x.instance.exports.main())))",
        u8_js(bytes)
    ))?;
    Ok((String::from_utf8(wt.stdout)?.trim_end().into(), node))
}

#[test]
fn real_zir_programs_agree_across_all_engines() -> TestRes {
    use zed_codegen::wasm::WasmHost;
    let cases = [
        ("arith", ARITH_SRC),
        ("fib", FIB_SRC),
        ("tail", TAIL_SRC),
        ("nested", NESTED_SRC),
        ("theta", THETA_SRC),
        ("array", ARRAY_SRC),
        ("record", RECORD_SRC),
        ("failure", FAILURE_SRC),
        ("i4", I4_SRC),
        ("t158", T158_SRC),
        ("float", FLOAT_SRC),
    ];
    for (label, src) in cases {
        let (canonical, _) = verify_4way_and_elf(label, src)?;
        let bytes = compiled_wasm(src, WasmHost::Standalone)?;
        assert!(bytes.len() < 65536);
        if matches!(label, "i4" | "t158") {
            assert!(
                bytes.windows(2).any(|op| op == [0xfd, 0x0e]),
                "{label}: missing swizzle"
            );
        }
        let want = canonical
            .strip_prefix("int:")
            .ok_or("expected integer result")?;
        let (wasmtime, node) = engines(label, &bytes)?;
        assert_eq!(wasmtime, want, "{label}: wasmtime");
        assert_eq!(node, want, "{label}: node");
        eprintln!(
            "{label}: kernel=native=wasmtime=node={want}, wasm={} B",
            bytes.len()
        );
    }
    Ok(())
}

#[test]
fn valid_binary_mutation_is_detected_by_differential_comparison() -> TestRes {
    let src = "main() -> int = 42;";
    let (oracle, _) = verify_4way_and_elf("wasm_mutation", src)?;
    let mut bytes = compiled_wasm(src, zed_codegen::wasm::WasmHost::Standalone)?;
    let pos = bytes
        .windows(3)
        .rposition(|b| b == [0x42, 42, 0x10])
        .ok_or("missing source literal")?;
    bytes[pos + 1] = 43;
    let (wt, node) = engines("mutation", &bytes)?;
    assert_eq!(wt, node);
    assert_ne!(format!("int:{wt}"), oracle);
    Ok(())
}

const ARITH_SRC: &str =
    "mix(x: int, y: int) -> int = (x + 15) * y - 30; main() -> int = mix(7, 12);";
const FIB_SRC: &str =
    "fib(n: int) -> int = if n <= 1 { n } else { fib(n-1) + fib(n-2) }; main() -> int = fib(10);";
const TAIL_SRC: &str = "sum(n: int, acc: int) -> int = if n <= 0 { acc } else { sum(n-1, acc+n) }; main() -> int = sum(60, 0);";
const NESTED_SRC: &str = "f(x: int) -> int = if x < 3 { if x == 0 { 9 } else { -3 } } else { 18 }; main() -> int = f(0)+f(1)+f(7);";
const THETA_SRC: &str = "s(n: int) -> int = loop { initial i = 0; initial .acc = 0; while i < n; i' = i + 1; acc' = acc + i; }.acc; main() -> int = s(12);";
const ARRAY_SRC: &str = "pick(xs: [int], k: int) -> int = (xs[k] else #outOfBounds -> 99) + xs.len; main() -> int = pick([2,7,13], 2) + pick([], -1);";
const RECORD_SRC: &str =
    "f(x: int) -> int = { r = { left: x, right: x*3 }; r.right - r.left }; main() -> int = f(14);";
const FAILURE_SRC: &str = "quot(x: int, y: int) -> int = x div y else #divByZero -> 77; main() -> int = quot(-7, 3) + quot(19, 0);";
const I4_SRC: &str = "weight(p: int, shift: int[0..]) -> int = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15][bitAnd(shr(p, shift), 15)] else #outOfBounds -> 0) - 8; main() -> int = weight(31,0)*9 + weight(31,4)*7;";
const T158_SRC: &str = "trit(p: int) -> int = ([0,1,2][p mod 3] else #outOfBounds -> 0) - 1; main() -> int = trit(5)*13 + trit(5 div 3)*7 + trit(5 div 9)*11;";
const FLOAT_SRC: &str = "score(x: f64) -> int = if x*1.5 < 4.0 { 17 } else { 33 }; main() -> int = score(2.25)+score(3.0);";
