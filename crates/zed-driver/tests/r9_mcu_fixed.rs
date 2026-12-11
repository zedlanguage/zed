//! End-to-end verification suite for `R9-02a/mcu-fixed`:
//! Pure-Zed FPU-less MCU backend (`zed/backend/mcu.zed` + `zed/backend/mcu/*.zed`)
//! verified across:
//! 1. Standalone parse, idempotent `format_source`, and `zed-check` validation of every
//!    `.zed` module plus the assembled MCU backend;
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`):
//!    - Exhaustive wildcard-free `TargetHooks` (`CortexM0`, `CortexM4NoFpu`, `Rv32im`)
//!      with `has_fpu == false`, `has_heap == false`, and fail-closed static RAM/Flash/stack
//!      budget enforcement;
//!    - `Fixed(m, n)` auto-integerization (`Wrapping`, `Saturating`, `Checked`, ties-to-even
//!      rounding shifts, fail-closed `#divByZero` and checked overflow, rescaling, and
//!      rejection of un-annotated raw float ops);
//!    - Deterministic integer-only shift-add CORDIC trigonometric, hyperbolic, `atan2`,
//!      `hypot`, `exp`, `ln`, and `sqrt` kernels checked against IEEE-754 `f64` reference
//!      oracles (`< 2 ULP` in both Q1.30 and Q16.16);
//!    - Static arena/BSS/stack frame-offset allocation, O(V + E) Kahn call-graph acyclicity
//!      & peak stack-depth proof, and bit-accurate ARM Thumb-16/Thumb-2 & RISC-V RV32IM
//!      instruction encoding with post-emit FPU/heap/budget refusal.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};
use zed_zir::FuncId;

type TestRes = Result<(), Box<dyn Error>>;

const MCU_SUBMODULES: &[&str] = &[
    "mcu/targets.zed",
    "mcu/fixed.zed",
    "mcu/cordic.zed",
    "mcu/layout.zed",
    "mcu/emit.zed",
];

fn backend_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/backend")
}

fn read_backend_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(backend_dir().join(rel))?)
}

fn assemble_full_mcu_backend() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in MCU_SUBMODULES {
        out.push_str(&read_backend_file(rel)?);
        out.push('\n');
    }
    out.push_str(&read_backend_file("mcu.zed")?);
    out.push('\n');
    Ok(out)
}

fn bytes_literal_expr(raw: &[u8]) -> String {
    let mut s = String::from("Bytes(");
    for (i, &b) in raw.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&b.to_string());
    }
    s.push(')');
    s
}

fn assert_4way_mcu(tag: &str, module_src: &str, driver_main: &str, expected: &str) -> TestRes {
    let full = format!("{module_src}\n\n{driver_main}\n");
    let compiled =
        compile_source_with_mode(tag, &full, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !compiled.has_errors(),
        "compile errors in `{tag}`:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let rep =
        verify_differential_with_mode(tag, &full, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[r9_mcu_fixed] {tag}: 4-way PASS canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

fn compile_jit_driver(
    tag: &str,
    base_src: &str,
    driver_main: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let full = format!("{base_src}\n\n{driver_main}\n");
    let mut unit =
        compile_source_with_mode(tag, &full, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "compile errors in `{tag}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry function")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok((jit, entry))
}

fn call_jit_i64(
    jit: &JitModule,
    entry: FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let live_before = ctx.heap.live_objects();
    let out = jit.call_func_owned(entry, ctx, args)?;
    let val = out.as_int().ok_or("JIT call did not return an int")?;
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        live_before,
        "JIT invocation leaked RtHeap objects"
    );
    Ok(val)
}

#[test]
fn r9_mcu_all_modules_parse_format_and_check_cleanly() -> TestRes {
    let all_files = [
        "mcu/targets.zed",
        "mcu/fixed.zed",
        "mcu/cordic.zed",
        "mcu/layout.zed",
        "mcu/emit.zed",
        "mcu.zed",
    ];
    for (idx, rel) in all_files.iter().enumerate() {
        let src = read_backend_file(rel)?;
        assert!(!src.is_empty(), "empty MCU module `{rel}`");
        let line_count = src.lines().count();
        assert!(
            line_count <= 500,
            "`{rel}` has {line_count} LOC (> 500 limit)"
        );
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(
            FileId(idx as u32 + 1),
            &src,
            &mut interner,
            SyntaxMode::DotAssign,
        );
        assert!(
            parsed.errors.is_empty(),
            "parse errors in `{rel}`: {:?}",
            parsed.errors
        );
        let fmt1 = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        assert!(!fmt1.changed, "CanonFmt(DotAssign) drift on `{rel}`");
        let fmt2 =
            format_source_canonical_with_mode(FileId(1), &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "formatter not idempotent on `{rel}`"
        );
    }

    for rel in MCU_SUBMODULES {
        let src = read_backend_file(rel)?;
        let with_stub = format!("{src}\n\nmain() -> int = 0;\n");
        let cu = compile_source_with_mode(
            rel,
            &with_stub,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !cu.has_errors(),
            "standalone zed-check errors in `{rel}`:\n{}",
            cu.render_diagnostics(DiagFormat::Plain)
        );
    }

    let assembled = format!("{}\nmain() -> int = 0;\n", assemble_full_mcu_backend()?);
    let cu_full = compile_source_with_mode(
        "mcu_assembled",
        &assembled,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !cu_full.has_errors(),
        "assembled MCU zed-check errors:\n{}",
        cu_full.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn r9_mcu_exhaustive_target_hooks_and_static_budgets_4way_parity() -> TestRes {
    let targets_src = read_backend_file("mcu/targets.zed")?;
    let driver = r#"
main() -> (bool, bool, bool, int, int, int, int, int, int, int) = {
    m0 = mcu_target_hooks(mcu_target_cortex_m0());
    m4 = mcu_target_hooks(mcu_target_cortex_m4_nofpu());
    rv = mcu_target_hooks(mcu_target_rv32im());
    bad = mcu_target_hooks(99);

    all_no_fpu_heap =
        m0.valid && m4.valid && rv.valid && !bad.valid
        && !m0.has_fpu && !m4.has_fpu && !rv.has_fpu
        && !m0.has_heap && !m4.has_heap && !rv.has_heap
        && !m0.supports_f64 && !m4.supports_f64 && !rv.supports_f64
        && m0.simd_lane_bits == 0 && m4.simd_lane_bits == 0 && rv.simd_lane_bits == 0
        && !m0.has_thumb2 && m4.has_thumb2 && !rv.has_thumb2
        && !m0.has_mul32_hi && m4.has_mul32_hi && rv.has_mul32_hi
        && m0.dit_kind == mcu_dit_software_branchless()
        && m4.dit_kind == mcu_dit_software_branchless()
        && rv.dit_kind == mcu_dit_riscv_zkt()
        && m0.ram_bytes == 16384 && m4.ram_bytes == 65536 && rv.ram_bytes == 65536
        && m0.max_stack_bytes == 2048 && m4.max_stack_bytes == 8192 && rv.max_stack_bytes == 8192;

    carriers_ok =
        mcu_carrier_disposition(1, mcu_carrier_i32()) == mcu_disp_native()
        && mcu_carrier_disposition(1, mcu_carrier_fixed()) == mcu_disp_native()
        && mcu_carrier_disposition(1, mcu_carrier_cordic()) == mcu_disp_emulated()
        && mcu_carrier_disposition(2, mcu_carrier_f32()) == mcu_disp_blocker()
        && mcu_carrier_disposition(3, mcu_carrier_f64()) == mcu_disp_blocker()
        && mcu_carrier_disposition(3, mcu_carrier_fp8()) == mcu_disp_blocker()
        && mcu_carrier_blocker(1, mcu_carrier_f32()) == mcu_err_fpu_rejected()
        && mcu_carrier_blocker(2, mcu_carrier_f64()) == mcu_err_fpu_rejected()
        && mcu_carrier_blocker(3, mcu_carrier_fp8()) == mcu_err_fpu_rejected()
        && mcu_carrier_blocker(3, mcu_carrier_fixed()) == mcu_err_ok();

    ports_ok =
        mcu_port_disposition(1, mcu_port_mmio()) == mcu_disp_native()
        && mcu_port_disposition(2, mcu_port_stdio()) == mcu_disp_emulated()
        && mcu_port_disposition(3, mcu_port_gpu_buffer()) == mcu_disp_blocker()
        && mcu_port_blocker(3, mcu_port_gpu_buffer()) == mcu_err_gpu_port_rejected()
        && mcu_port_blocker(3, mcu_port_mmio()) == mcu_err_ok()
        && mcu_target_ram_scalar(1) == m0.ram_bytes
        && mcu_target_flash_scalar(2) == m4.flash_bytes
        && mcu_target_stack_scalar(3) == rv.max_stack_bytes
        && mcu_target_dit_scalar(3) == rv.dit_kind
        && mcu_carrier_disp_scalar(3, mcu_carrier_f64()) == mcu_carrier_disposition(3, mcu_carrier_f64())
        && mcu_port_disp_scalar(3, mcu_port_gpu_buffer()) == mcu_port_disposition(3, mcu_port_gpu_buffer());

    b_ok = mcu_check_budgets(1, 4096, 1024, 32768, false, false, false, false);
    b_fpu = mcu_check_budgets(2, 1024, 512, 4096, false, false, true, false);
    b_heap = mcu_check_budgets(3, 1024, 512, 4096, true, false, false, false);
    b_rec = mcu_check_budgets(1, 1024, 512, 4096, false, true, false, false);
    b_ram = mcu_check_budgets(1, 16000, 1024, 4096, false, false, false, false);
    b_flash = mcu_check_budgets(1, 1024, 512, 70000, false, false, false, false);
    b_stk = mcu_check_budgets(1, 1024, 2056, 4096, false, false, false, false);
    (all_no_fpu_heap, carriers_ok, ports_ok, b_ok, b_fpu, b_heap, b_rec, b_ram, b_flash, b_stk)
};
"#;
    assert_4way_mcu(
        "r9_mcu_target_hooks",
        &targets_src,
        driver,
        "tuple:(bool:true,bool:true,bool:true,int:0,int:2,int:3,int:4,int:5,int:6,int:7)",
    )
}

#[test]
fn r9_mcu_fixed_auto_integerization_and_rounding_4way_parity() -> TestRes {
    let fixed_src = read_backend_file("mcu/fixed.zed")?;
    let driver = r#"
main() -> (bool, bool, bool, bool, int, int, int, int) = {
    q8_wrap = fixed_fmt_q8_8(fixed_mode_wrapping());
    q8_sat = fixed_fmt_q8_8(fixed_mode_saturating());
    q8_chk = fixed_fmt_q8_8(fixed_mode_checked());
    q16_sat = fixed_fmt_q16_16(fixed_mode_saturating());
    q30_chk = fixed_fmt_q1_30(fixed_mode_checked());

    // Exact ties-to-even checks (positive & negative halfway ties: 0.5->0, 1.5->2, -0.5->0, -1.5->-2)
    tte_ok =
        fixed_round_shift_tte(1, 1) == 0
        && fixed_round_shift_tte(3, 1) == 2
        && fixed_round_shift_tte(-1, 1) == 0
        && fixed_round_shift_tte(-3, 1) == -2
        && fixed_round_shift_tte(2, 2) == 0
        && fixed_round_shift_tte(6, 2) == 2
        && fixed_round_shift_tte(-6, 2) == -2;

    // Wrapping vs Saturating vs Checked overflow on Q8.8 (`[-32768..32767]`)
    w_add = fixed_add(q8_wrap, 32767, 1);
    s_add = fixed_add(q8_sat, 32767, 100);
    c_add = fixed_add(q8_chk, 32767, 1);
    s_sub = fixed_sub(q8_sat, -32768, 50);
    ovf_ok =
        w_add.ok && w_add.overflowed && w_add.value == -32768
        && s_add.ok && s_add.overflowed && s_add.value == 32767
        && !c_add.ok && c_add.overflowed && c_add.err == fixed_err_overflow()
        && s_sub.ok && s_sub.overflowed && s_sub.value == -32768;

    // Multiplication & Division in Q16.16 (`1.5 * 2.25 = 3.375`, `7.5 / 2.5 = 3.0`, `#divByZero`)
    m1 = fixed_mul(q16_sat, 98304, 147456);
    d1 = fixed_div(q16_sat, 491520, 163840);
    d_neg = fixed_div(q16_sat, -491520, 163840);
    d_zero = fixed_div(q16_sat, 65536, 0);
    mul_div_ok =
        m1.ok && m1.value == 221184
        && d1.ok && d1.value == 196608
        && d_neg.ok && d_neg.value == -196608
        && !d_zero.ok && d_zero.err == fixed_err_div_by_zero();

    // Rescaling up (`Q8.8 -> Q16.16`) and down (`Q1.30 -> Q16.16`) + truncation tracking
    up = fixed_rescale(q8_sat, q16_sat, 384);
    dn = fixed_rescale(q30_chk, q16_sat, 1610612736);
    dn_trunc = fixed_rescale(q30_chk, q16_sat, 1073741825);
    rescale_ok =
        up.ok && !up.truncated && up.value == 98304
        && dn.ok && !dn.truncated && dn.value == 98304
        && dn_trunc.ok && dn_trunc.truncated && dn_trunc.value == 65536;

    // Auto-integerization: un-annotated raw float rejected fail-closed; annotated float lowered
    rej_fadd = fixed_auto_integerize_op(fixed_ir_fadd(), false, q16_sat, 65536, 65536);
    ok_fmul = fixed_auto_integerize_op(fixed_ir_fmul(), true, q16_sat, 98304, 147456);
    bad_fmt = FixedFmt(m_bits: 10, n_bits: 14, signed: true, mode: fixed_mode_checked());
    rej_fmt = fixed_add(bad_fmt, 1, 2);
    ok_fdiv = fixed_auto_integerize_op(fixed_ir_fdiv(), true, q30_chk, 536870912, 1073741824);
    (tte_ok, ovf_ok, mul_div_ok, rescale_ok, rej_fadd.err, ok_fmul.value, rej_fmt.err, ok_fdiv.value)
};
"#;
    assert_4way_mcu(
        "r9_mcu_fixed_arith",
        &fixed_src,
        driver,
        "tuple:(bool:true,bool:true,bool:true,bool:true,int:2,int:221184,int:12,int:536870912)",
    )
}

fn verify_cordic_trig_ulp(jit: &JitModule, entry: FuncId, ctx: &mut RtContext) -> TestRes {
    let q30 = (1i64 << 30) as f64;
    let q16 = (1i64 << 16) as f64;
    let (mut max_s30, mut max_c30, mut max_s16, mut max_c16) = (0i64, 0i64, 0i64, 0i64);
    for deg in (-720..=720).step_by(9) {
        let rad = f64::from(deg) * std::f64::consts::PI / 180.0;
        let a30 = (rad * q30).round() as i64;
        let r30 = (a30 as f64) / q30;
        let s30 = call_jit_i64(
            jit,
            entry,
            ctx,
            &[&OwnedWord::int(1), &OwnedWord::int(a30), &OwnedWord::int(0)],
        )?;
        let c30 = call_jit_i64(
            jit,
            entry,
            ctx,
            &[&OwnedWord::int(2), &OwnedWord::int(a30), &OwnedWord::int(0)],
        )?;
        max_s30 = max_s30.max((s30 - (r30.sin() * q30).round() as i64).abs());
        max_c30 = max_c30.max((c30 - (r30.cos() * q30).round() as i64).abs());

        let a16 = (rad * q16).round() as i64;
        let r16 = (a16 as f64) / q16;
        let s16 = call_jit_i64(
            jit,
            entry,
            ctx,
            &[
                &OwnedWord::int(10),
                &OwnedWord::int(a16),
                &OwnedWord::int(0),
            ],
        )?;
        let c16 = call_jit_i64(
            jit,
            entry,
            ctx,
            &[
                &OwnedWord::int(11),
                &OwnedWord::int(a16),
                &OwnedWord::int(0),
            ],
        )?;
        max_s16 = max_s16.max((s16 - (r16.sin() * q16).round() as i64).abs());
        max_c16 = max_c16.max((c16 - (r16.cos() * q16).round() as i64).abs());
    }
    assert!(max_s30 < 2 && max_c30 < 2 && max_s16 < 2 && max_c16 < 2);
    Ok(())
}

fn verify_cordic_atan2_ulp(jit: &JitModule, entry: FuncId, ctx: &mut RtContext) -> TestRes {
    let q30 = (1i64 << 30) as f64;
    let q16 = (1i64 << 16) as f64;
    let (mut max_a30, mut max_h30, mut max_a16) = (0i64, 0i64, 0i64);
    for iy in -8..=8 {
        for ix in -8..=8 {
            let y30 = i64::from(iy) * ((1i64 << 30) / 10);
            let x30 = i64::from(ix) * ((1i64 << 30) / 10);
            let a30 = call_jit_i64(
                jit,
                entry,
                ctx,
                &[
                    &OwnedWord::int(3),
                    &OwnedWord::int(y30),
                    &OwnedWord::int(x30),
                ],
            )?;
            let h30 = call_jit_i64(
                jit,
                entry,
                ctx,
                &[
                    &OwnedWord::int(4),
                    &OwnedWord::int(y30),
                    &OwnedWord::int(x30),
                ],
            )?;
            let ref_a30 = (((y30 as f64) / q30).atan2((x30 as f64) / q30) * q30).round() as i64;
            let ref_h30 = (((y30 as f64) / q30).hypot((x30 as f64) / q30) * q30).round() as i64;
            max_a30 = max_a30.max((a30 - ref_a30).abs());
            max_h30 = max_h30.max((h30 - ref_h30).abs());

            let y16 = i64::from(iy) * 4096;
            let x16 = i64::from(ix) * 4096;
            let a16 = call_jit_i64(
                jit,
                entry,
                ctx,
                &[
                    &OwnedWord::int(12),
                    &OwnedWord::int(y16),
                    &OwnedWord::int(x16),
                ],
            )?;
            let ref_a16 = (((y16 as f64) / q16).atan2((x16 as f64) / q16) * q16).round() as i64;
            max_a16 = max_a16.max((a16 - ref_a16).abs());
        }
    }
    assert!(max_a30 < 2 && max_h30 < 2 && max_a16 < 2);
    Ok(())
}

fn verify_cordic_hyp_exp_ulp(jit: &JitModule, entry: FuncId, ctx: &mut RtContext) -> TestRes {
    let q30 = (1i64 << 30) as f64;
    let q16 = (1i64 << 16) as f64;
    let (mut max_sh, mut max_ch, mut max_e30, mut max_e16) = (0i64, 0i64, 0i64, 0i64);
    for ix in -50..=32 {
        let x30 = i64::from(ix) * ((1i64 << 30) / 50);
        let xf = (x30 as f64) / q30;
        let sh = call_jit_i64(
            jit,
            entry,
            ctx,
            &[&OwnedWord::int(5), &OwnedWord::int(x30), &OwnedWord::int(0)],
        )?;
        let ch = call_jit_i64(
            jit,
            entry,
            ctx,
            &[&OwnedWord::int(6), &OwnedWord::int(x30), &OwnedWord::int(0)],
        )?;
        let ex = call_jit_i64(
            jit,
            entry,
            ctx,
            &[&OwnedWord::int(7), &OwnedWord::int(x30), &OwnedWord::int(0)],
        )?;
        max_sh = max_sh.max((sh - (xf.sinh() * q30).round() as i64).abs());
        max_ch = max_ch.max((ch - (xf.cosh() * q30).round() as i64).abs());
        max_e30 = max_e30.max((ex - (xf.exp() * q30).round() as i64).abs());
    }
    for ix in -80..=95 {
        let x16 = i64::from(ix) * (65536 / 10);
        let xf = (x16 as f64) / q16;
        let e16 = call_jit_i64(
            jit,
            entry,
            ctx,
            &[
                &OwnedWord::int(13),
                &OwnedWord::int(x16),
                &OwnedWord::int(0),
            ],
        )?;
        max_e16 = max_e16.max((e16 - (xf.exp() * q16).round() as i64).abs());
    }
    assert!(max_sh < 2 && max_ch < 2 && max_e30 < 2 && max_e16 < 2);
    Ok(())
}

fn verify_cordic_sqrt_ln_ulp(jit: &JitModule, entry: FuncId, ctx: &mut RtContext) -> TestRes {
    let q30 = (1i64 << 30) as f64;
    let q16 = (1i64 << 16) as f64;
    let (mut max_sq30, mut max_sq16, mut max_ln30) = (0i64, 0i64, 0i64);
    let q30_samples: [i64; 12] = [
        0,
        1,
        7,
        256,
        65536,
        1 << 24,
        1 << 28,
        1 << 29,
        1 << 30,
        3 << 29,
        2_000_000_000,
        i64::from(i32::MAX),
    ];
    for x30 in q30_samples {
        let sq = call_jit_i64(
            jit,
            entry,
            ctx,
            &[&OwnedWord::int(8), &OwnedWord::int(x30), &OwnedWord::int(0)],
        )?;
        let ref_sq = (((x30 as f64) / q30).sqrt() * q30).round() as i64;
        max_sq30 = max_sq30.max((sq - ref_sq).abs());
        if x30 > 0 {
            let ln = call_jit_i64(
                jit,
                entry,
                ctx,
                &[&OwnedWord::int(9), &OwnedWord::int(x30), &OwnedWord::int(0)],
            )?;
            let ref_ln = (((x30 as f64) / q30).ln() * q30).round() as i64;
            max_ln30 = max_ln30.max((ln - ref_ln).abs());
        }
    }
    for x16 in [0i64, 1, 16, 4096, 65536, 262144, 6_553_600, 1_000_000_000] {
        let sq16 = call_jit_i64(
            jit,
            entry,
            ctx,
            &[
                &OwnedWord::int(14),
                &OwnedWord::int(x16),
                &OwnedWord::int(0),
            ],
        )?;
        let ref_sq16 = (((x16 as f64) / q16).sqrt() * q16).round() as i64;
        max_sq16 = max_sq16.max((sq16 - ref_sq16).abs());
    }
    assert!(max_sq30 < 2 && max_sq16 < 2 && max_ln30 < 2);
    Ok(())
}

#[test]
fn r9_mcu_cordic_ieee754_ulp_accuracy_and_4way_parity() -> TestRes {
    let cordic_src = read_backend_file("mcu/cordic.zed")?;
    let probe_driver = r#"
main(op: int, a: int, b: int) -> int =
    if op == 1 {
        cordic_sin_cos_q30(a).first
    } else if op == 2 {
        cordic_sin_cos_q30(a).second
    } else if op == 3 {
        cordic_atan2_hypot_q30(a, b).first
    } else if op == 4 {
        cordic_atan2_hypot_q30(a, b).second
    } else if op == 5 {
        cordic_sinh_cosh_q30(a).first
    } else if op == 6 {
        cordic_sinh_cosh_q30(a).second
    } else if op == 7 {
        cordic_exp_q30(a).value
    } else if op == 8 {
        cordic_sqrt_q30(a).value
    } else if op == 9 {
        cordic_ln_q30(a).value
    } else if op == 10 {
        cordic_sin_cos_q16(a).first
    } else if op == 11 {
        cordic_sin_cos_q16(a).second
    } else if op == 12 {
        cordic_atan2_hypot_q16(a, b).first
    } else if op == 13 {
        cordic_exp_q16(a).value
    } else {
        cordic_sqrt_q16(a).value
    };
"#;
    let (jit, entry) = compile_jit_driver("r9_mcu_cordic_probe", &cordic_src, probe_driver)?;
    let mut ctx = RtContext::default();
    verify_cordic_trig_ulp(&jit, entry, &mut ctx)?;
    verify_cordic_atan2_ulp(&jit, entry, &mut ctx)?;
    verify_cordic_hyp_exp_ulp(&jit, entry, &mut ctx)?;
    verify_cordic_sqrt_ln_ulp(&jit, entry, &mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let q30 = (1i64 << 30) as f64;
    let full_mcu = assemble_full_mcu_backend()?;
    let dsp_driver = r#"
main() -> (bool, int, int, int, int, int, int) = {
    d = mcu_eval_dsp_kernel(mcu_target_rv32im(), fixed_mode_checked(), 562210118, 268435456, 536870912);
    z_sin = cordic_sin_q30_zero_alloc(562210118);
    bad_sqrt = cordic_sqrt_q30(-1);
    bad_ln = cordic_ln_q30(0);
    bad_exp = cordic_exp_q30(2147483647);
    bad_sh = cordic_sinh_cosh_q30(1200000000);
    (d.ok && z_sin == d.sin_q30 && !bad_sqrt.ok && !bad_ln.ok && !bad_exp.ok && !bad_sh.ok, d.sin_q30, d.cos_q30, d.sqrt_q30, bad_sqrt.err, bad_exp.err, bad_sh.err)
};
"#;
    let got_s = call_jit_i64(
        &jit,
        entry,
        &mut ctx,
        &[
            &OwnedWord::int(1),
            &OwnedWord::int(562_210_118),
            &OwnedWord::int(0),
        ],
    )?;
    let got_c = call_jit_i64(
        &jit,
        entry,
        &mut ctx,
        &[
            &OwnedWord::int(2),
            &OwnedWord::int(562_210_118),
            &OwnedWord::int(0),
        ],
    )?;
    let got_sq = call_jit_i64(
        &jit,
        entry,
        &mut ctx,
        &[
            &OwnedWord::int(8),
            &OwnedWord::int(536_870_912),
            &OwnedWord::int(0),
        ],
    )?;
    assert!((got_s - ((562_210_118f64 / q30).sin() * q30).round() as i64).abs() < 2);
    assert!((got_c - ((562_210_118f64 / q30).cos() * q30).round() as i64).abs() < 2);
    assert!((got_sq - ((536_870_912f64 / q30).sqrt() * q30).round() as i64).abs() < 2);
    let expected =
        format!("tuple:(bool:true,int:{got_s},int:{got_c},int:{got_sq},int:15,int:13,int:15)");
    assert_4way_mcu("r9_mcu_cordic_dsp_4way", &full_mcu, dsp_driver, &expected)
}

fn verify_rv32im_word_decoding(jit: &JitModule, entry: FuncId, ctx: &mut RtContext) -> TestRes {
    let rv_len = call_jit_i64(jit, entry, ctx, &[&OwnedWord::int(3), &OwnedWord::int(-1)])?;
    assert_eq!(rv_len, 13);
    let mut rv_words = Vec::with_capacity(rv_len as usize);
    for i in 0..rv_len {
        let w = call_jit_i64(jit, entry, ctx, &[&OwnedWord::int(3), &OwnedWord::int(i)])?;
        assert!(w >= 0 && w <= i64::from(u32::MAX));
        rv_words.push(w as u32);
    }
    assert_eq!(rv_words[0] & 0x7F, 0x13);
    assert_eq!((rv_words[0] >> 7) & 0x1F, 2);
    assert_eq!((rv_words[0] >> 15) & 0x1F, 2);
    assert_eq!((rv_words[0] >> 20) & 0xFFF, (-16i32 as u32) & 0xFFF);
    // ADD x3, x4, x5 = 0x0052_01B3
    assert_eq!(rv_words[1], 0x0052_01B3);
    // MULH x6, x4, x5 (`opcode=0x33, funct3=1, funct7=1, rd=6, rs1=4, rs2=5`)
    assert_eq!(rv_words[4] & 0x7F, 0x33);
    assert_eq!((rv_words[4] >> 12) & 0x7, 1);
    assert_eq!((rv_words[4] >> 25) & 0x7F, 1);
    assert_eq!((rv_words[4] >> 7) & 0x1F, 6);
    assert_eq!((rv_words[11] >> 20) & 0xFFF, 16);
    assert_eq!(rv_words[12], 0x0000_8067);
    for &w in &rv_words {
        let op = w & 0x7F;
        assert!(!matches!(
            op,
            0x07 | 0x27 | 0x43 | 0x47 | 0x4B | 0x4F | 0x53
        ));
    }
    Ok(())
}

fn verify_cortex_m_word_decoding(
    jit_full: &JitModule,
    entry_full: FuncId,
    jit_m0: &JitModule,
    entry_m0: FuncId,
    ctx: &mut RtContext,
) -> TestRes {
    let m4_len = call_jit_i64(
        jit_full,
        entry_full,
        ctx,
        &[&OwnedWord::int(2), &OwnedWord::int(-1)],
    )?;
    assert_eq!(m4_len, 13);
    let mut m4_words = Vec::with_capacity(m4_len as usize);
    for i in 0..m4_len {
        let w = call_jit_i64(
            jit_full,
            entry_full,
            ctx,
            &[&OwnedWord::int(2), &OwnedWord::int(i)],
        )?;
        m4_words.push(w as u32);
    }
    // Prologue SUB SP,#16 (0xB084), ADDS r3,r4,r5 (0x1963), Thumb-2 MUL r5,r4,r3 (0xFB04_F503),
    // Thumb-2 SMULL r12,r6,r4,r5 (RdLo=IP, RdHi=r6 -> 0xFB84_C605), ADD SP,#16 (0xB004), BX LR (0x4770).
    assert_eq!(m4_words[0], 0xB084);
    assert_eq!(m4_words[1], 0x1963);
    assert_eq!(m4_words[3], 0xFB04_F503);
    assert_eq!(m4_words[4], 0xFB84_C605);
    assert_eq!(m4_words[11], 0xB004);
    assert_eq!(m4_words[12], 0x4770);
    for &w in &m4_words {
        if w > 0xFFFF {
            let hw1 = (w >> 16) & 0xFFFF;
            assert!((hw1 & 0xEC00) != 0xEC00);
        }
    }
    // Cortex-M0 rejects `ir_op_fixed_mul_hi` fail-closed (`-10`) on `valid_ir`.
    let m0_rej = call_jit_i64(
        jit_full,
        entry_full,
        ctx,
        &[&OwnedWord::int(1), &OwnedWord::int(-1)],
    )?;
    assert_eq!(m0_rej, -10);

    // Cortex-M0 compiles pure Thumb-16 IR (3-address MUL -> MOVS+MULS, 2-address MUL -> MULS).
    let m0_len = call_jit_i64(
        jit_m0,
        entry_m0,
        ctx,
        &[&OwnedWord::int(1), &OwnedWord::int(-1)],
    )?;
    assert_eq!(m0_len, 14);
    let mut m0_words = Vec::with_capacity(m0_len as usize);
    for i in 0..m0_len {
        let w = call_jit_i64(
            jit_m0,
            entry_m0,
            ctx,
            &[&OwnedWord::int(1), &OwnedWord::int(i)],
        )?;
        assert!((0..=0xFFFF).contains(&w));
        m0_words.push(w as u32);
    }
    assert_eq!(m0_words[3], 0x001D);
    assert_eq!(m0_words[4], 0x4365);
    assert_eq!(m0_words[5], 0x435C);
    assert_eq!(m0_words[13], 0x4770);
    Ok(())
}

#[test]
fn r9_mcu_static_layout_call_stack_and_isa_emit_4way_parity() -> TestRes {
    let full_mcu = assemble_full_mcu_backend()?;
    let valid_slots: [u8; 20] = [
        1, 1, 0, 0, // BSS offset 0, size 1
        1, 4, 0, 2, // BSS aligned to 4 -> offset 4, size 4 (end 8)
        2, 16, 0, 3, // Arena aligned to 8 -> offset 8, size 16 (end 24)
        3, 4, 0, 2, // Stack local offset 0, size 4
        3, 8, 0, 3, // Stack local aligned to 8 -> offset 8, size 8 (end 16 -> frame 16)
    ];
    // All destinations `rd in 3..=7` (zero clobber of RV32IM x0/ra/sp; valid Thumb-16 r0..r7; CORDIC rd != r1).
    let valid_ir: [u8; 40] = [
        1, 3, 4, 5, // ADD r3, r4, r5
        2, 4, 3, 5, // SUB r4, r3, r5
        3, 5, 4, 3, // MUL r5, r4, r3
        4, 6, 4, 5, // FixedMulHi r6, r4, r5 (RV32 MULH / M4 SMULL r12,r6,r4,r5)
        5, 7, 6, 3, // SHL r7, r6, #3
        6, 7, 7, 2, // ASHR r7, r7, #2
        7, 3, 0, 0, // LOAD_FRAME r3, [SP + 0]
        8, 7, 2, 0, // STORE_FRAME r7, [SP + 8]
        9, 3, 4, 5, // CORDIC_STEP r3 <- r4 + (r4 >> 5)
        10, 0, 0, 0, // RET
    ];
    // Pure Thumb-16 IR for Cortex-M0 (tests both 3-addr MUL r5,r4,r3 and 2-addr MUL r4,r4,r3).
    let valid_ir_m0: [u8; 40] = [
        1, 3, 4, 5, // ADD r3, r4, r5
        2, 4, 3, 5, // SUB r4, r3, r5
        3, 5, 4, 3, // MUL r5, r4, r3 -> MOVS r5,r3 + MULS r5,r4
        3, 4, 4, 3, // MUL r4, r4, r3 -> MULS r4,r3
        5, 7, 5, 3, // SHL r7, r5, #3
        6, 7, 7, 2, // ASHR r7, r7, #2
        7, 3, 0, 0, // LOAD_FRAME r3, [SP + 0]
        8, 7, 2, 0, // STORE_FRAME r7, [SP + 8]
        9, 3, 4, 5, // CORDIC_STEP r3 <- r4 + (r4 >> 5)
        10, 0, 0, 0, // RET
    ];
    let ir_lit = bytes_literal_expr(&valid_ir);
    let ir_m0_lit = bytes_literal_expr(&valid_ir_m0);

    let make_probe = |lit: &str| {
        format!(
            r#"
main(target_id: int, idx: int) -> int = {{
    em = mcu_emit_ir_program(target_id, 16, {lit}, 65536);
    if !em.ok {{
        -em.err
    }} else if idx < 0 {{
        em.words.len
    }} else {{
        em.words[idx] else #outOfBounds -> -999
    }}
}};
"#
        )
    };
    let (jit, entry) = compile_jit_driver("r9_mcu_isa_decode", &full_mcu, &make_probe(&ir_lit))?;
    let (jit_m0, entry_m0) =
        compile_jit_driver("r9_mcu_isa_decode_m0", &full_mcu, &make_probe(&ir_m0_lit))?;
    let mut ctx = RtContext::default();
    verify_rv32im_word_decoding(&jit, entry, &mut ctx)?;
    verify_cortex_m_word_decoding(&jit, entry, &jit_m0, entry_m0, &mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let slots_lit = bytes_literal_expr(&valid_slots);
    let heap_slots_lit = bytes_literal_expr(&[4, 16, 0, 2]);
    let fpu_ir_lit = bytes_literal_expr(&[20, 3, 4, 5]);
    let heap_ir_lit = bytes_literal_expr(&[24, 3, 0, 0]);
    let t2_ir_lit = bytes_literal_expr(&[11, 3, 4, 5]);
    let rv_clobber_zero_lit = bytes_literal_expr(&[1, 0, 4, 5]);
    let rv_clobber_ra_lit = bytes_literal_expr(&[1, 1, 4, 5]);
    let rv_clobber_sp_lit = bytes_literal_expr(&[4, 2, 4, 5]);
    let cordic_alias_lit = bytes_literal_expr(&[9, 4, 4, 5]);
    let dag_edges_lit = bytes_literal_expr(&[0, 1, 0, 2, 1, 3, 2, 3]);
    let cyc_edges_lit = bytes_literal_expr(&[0, 1, 1, 2, 2, 0]);
    let self_edges_lit = bytes_literal_expr(&[0, 0]);

    let full_driver = format!(
        r#"
main() -> (bool, bool, bool, int, int, int, int, int, int, int) = {{
    lay = mcu_layout_static_slots({slots_lit});
    offs_ok = lay.ok && lay.bss_bytes == 24 && lay.frame_bytes == 16
        && (lay.offsets[0] else #outOfBounds -> -1) == 0
        && (lay.offsets[1] else #outOfBounds -> -1) == 4
        && (lay.offsets[2] else #outOfBounds -> -1) == 8
        && (lay.offsets[3] else #outOfBounds -> -1) == 0
        && (lay.offsets[4] else #outOfBounds -> -1) == 8;

    r_m0 = mcu_compile_program(mcu_target_cortex_m0(), {slots_lit}, {ir_m0_lit}, [48, 80, 32], {dag_edges_lit});
    r_m4 = mcu_compile_program(mcu_target_cortex_m4_nofpu(), {slots_lit}, {ir_lit}, [48, 80, 32], {dag_edges_lit});
    r_rv = mcu_compile_program(mcu_target_rv32im(), {slots_lit}, {ir_lit}, [48, 80, 32], {dag_edges_lit});
    all_ok = offs_ok && r_m0.ok && r_m4.ok && r_rv.ok
        && r_m0.stack_bytes == 128 && r_m4.stack_bytes == 128 && r_rv.stack_bytes == 128
        && r_m0.flash_bytes == 28 && r_m4.flash_bytes == 30 && r_rv.flash_bytes == 52;

    // VFP/FP post-emit verifier regressions: VLDR, VSTR, VPUSH, VADD.F32, and RV32F OP-FP all rejected.
    vfp_ok =
        mcu_verify_emitted_words(2, [3985639936], 4096) == 2
        && mcu_verify_emitted_words(2, [3984591360], 4096) == 2
        && mcu_verify_emitted_words(2, [3979151874], 4096) == 2
        && mcu_verify_emitted_words(2, [3996125696], 4096) == 2
        && mcu_verify_emitted_words(3, [83], 4096) == 2;

    // ISA regressions: M0 rejects FixedMulHi & Thumb-2; RV32IM rejects rd in {{0,1,2}}; CORDIC rejects rd == r1.
    isa_guard_ok =
        mcu_compile_program(1, {slots_lit}, {ir_lit}, [], Bytes()).err == 10
        && mcu_compile_program(1, {slots_lit}, {t2_ir_lit}, [], Bytes()).err == 10
        && mcu_compile_program(3, {slots_lit}, {rv_clobber_zero_lit}, [], Bytes()).err == 11
        && mcu_compile_program(3, {slots_lit}, {rv_clobber_ra_lit}, [], Bytes()).err == 11
        && mcu_compile_program(3, {slots_lit}, {rv_clobber_sp_lit}, [], Bytes()).err == 11
        && mcu_compile_program(3, {slots_lit}, {cordic_alias_lit}, [], Bytes()).err == 11
        && mcu_compile_program(2, {slots_lit}, {cordic_alias_lit}, [], Bytes()).err == 11;

    rej_heap_slot = mcu_compile_program(3, {heap_slots_lit}, {ir_lit}, [], Bytes());
    rej_fpu_ir = mcu_compile_program(3, {slots_lit}, {fpu_ir_lit}, [], Bytes());
    rej_heap_ir = mcu_compile_program(2, {slots_lit}, {heap_ir_lit}, [], Bytes());
    rej_t2_m0 = mcu_compile_program(1, {slots_lit}, {t2_ir_lit}, [], Bytes());
    rej_cyc = mcu_compile_program(3, {slots_lit}, {ir_lit}, [32, 32], {cyc_edges_lit});
    rej_self = mcu_check_call_stack_depth([16], {self_edges_lit}, 2048);
    rej_stk_ovf = mcu_check_call_stack_depth([1200, 1200], Bytes(0, 1), 2048);
    (all_ok, vfp_ok, isa_guard_ok, rej_heap_slot.err, rej_fpu_ir.err, rej_heap_ir.err, rej_t2_m0.err, rej_cyc.err, rej_self.err, rej_stk_ovf.err)
}};
"#
    );
    assert_4way_mcu(
        "r9_mcu_end_to_end_compile",
        &full_mcu,
        &full_driver,
        "tuple:(bool:true,bool:true,bool:true,int:3,int:2,int:3,int:10,int:4,int:4,int:7)",
    )
}
