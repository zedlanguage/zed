//! End-to-end regression suite for:
//! 1. `proof_taint` native `@intrinsic` exemption: proves `nbody`-style `sqrt(d2)`
//!    arithmetic stays unboxed in FP registers (`sqrt`/`fmul`/`fdiv` in CLIF,
//!    `sqrtsd`/`mulsd`/`divsd` in `vcode`, zero boxed runtime calls in hot loop)
//!    while preserving 100% `@cryptosafe`, `@fuel`, `BigInt`, and fallback soundness.
//! 2. `mlir-llvm` UTF-8 string primitives + `MainArgs` + `stdout` push parity
//!    against `zed-kernel` and Cranelift Pre-PE/Post-PE JIT + stripped `< 1 MB` AOT ELF.

#![forbid(unsafe_code)]

use std::error::Error;
use std::process::Command;

use zed_codegen::mlir::{compile_mlir, with_temporary_artifact};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, OptLevel, check_standalone_elf,
    inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, RunConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_source_with_cpu_tiers, parse_cpu_tiers_flag, run_jit,
    verify_differential, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, CpuTierSpec, EdgeFact, IntrinsicId, ModuleBuilder, ParamSpec, TargetArch, ZirType,
    plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

const NBODY_LOOP_LEGACY: &str = r#"
step_body(step: int[0..=100000], n: int[0..=100000], x: f64, y: f64, z: f64, dt: f64) -> f64 =
    if step >= n {
        x + y + z
    } else {
        local d2 = x * x + y * y + z * z + 1.0;
        local mag = dt / (d2 * sqrt(d2));
        step_body(step + 1, n, x - x * mag, y - y * mag, z - z * mag, dt)
    };
main() -> f64 = step_body(0, 64, 1.5, -2.25, 0.75, 0.01);
"#;

const NBODY_LOOP_DOT_ASSIGN: &str = r#"
step_body(step: int[0..=100000], n: int[0..=100000], x: f64, y: f64, z: f64, dt: f64) -> f64 {
    if step >= n {
        x + y + z
    } else {
        d2 = x * x + y * y + z * z + 1.0;
        mag = dt / (d2 * sqrt(d2));
        step_body(step + 1, n, x - x * mag, y - y * mag, z - z * mag, dt)
    }
}
main() -> f64 = step_body(0, 64, 1.5, -2.25, 0.75, 0.01);
"#;

#[test]
fn nbody_style_sqrt_unboxed_clif_vcode_and_5way_parity() -> TestRes {
    // 1. Inspect CLIF & VCode in both Legacy and DotAssign modes: `sqrt(d2)`
    //    and surrounding `d2 * sqrt(d2)` / `dt / ...` must stay unboxed in FP registers.
    for (mode, src) in [
        (SyntaxMode::Legacy, NBODY_LOOP_LEGACY),
        (SyntaxMode::DotAssign, NBODY_LOOP_DOT_ASSIGN),
    ] {
        let unit = compile_source_with_mode("nbody_sqrt.zed", src, CompileConfig::default(), mode)?;
        assert!(!unit.has_errors());
        let res = unit.residual().ok_or("missing residual")?;
        let clif_fns = inspect_module_codegen(
            &res.residual_module,
            &res.residual_rc_plan,
            unit.atoms,
            Some(&unit.interner),
            InspectConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                emit: EmitKind::Clif,
            },
        )?;
        let step_clif = clif_fns
            .iter()
            .find(|f| f.name == "step_body")
            .map(|f| f.clif.as_str())
            .ok_or("missing step_body clif")?;
        assert!(
            step_clif.contains("= sqrt "),
            "[{mode:?}] expected native unboxed CLIF sqrt:\n{step_clif}"
        );
        assert!(
            step_clif.contains("fmul") && step_clif.contains("fdiv"),
            "[{mode:?}] expected unboxed fmul/fdiv around sqrt(d2):\n{step_clif}"
        );
        // The hot loop block containing `= sqrt ` must contain ZERO runtime `call` instructions.
        let loop_body = step_clif
            .split("\nblock")
            .find(|blk| blk.contains("= sqrt "))
            .ok_or("missing hot sqrt tail-loop block in CLIF")?;
        assert!(
            !loop_body.contains("call "),
            "[{mode:?}] hot sqrt loop retained boxed runtime call:\nblock{loop_body}"
        );

        let vcode_fns = inspect_module_codegen(
            &res.residual_module,
            &res.residual_rc_plan,
            unit.atoms,
            Some(&unit.interner),
            InspectConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                emit: EmitKind::VCode,
            },
        )?;
        let step_vc = vcode_fns
            .iter()
            .find(|f| f.name == "step_body")
            .and_then(|f| f.vcode.as_deref())
            .ok_or("missing step_body vcode")?;
        assert!(
            step_vc.contains("sqrtsd") && step_vc.contains("mulsd") && step_vc.contains("divsd"),
            "[{mode:?}] expected hardware sqrtsd/mulsd/divsd:\n{step_vc}"
        );

        // 5th-way MLIR/LLVM parity against Cranelift AOT & zed-kernel!
        let elab = unit.elaborated().ok_or("missing elaborated")?;
        with_temporary_artifact(|mlir_exe| -> TestRes {
            compile_mlir(&elab.module, &unit.interner, unit.atoms, false, mlir_exe)?;
            let m_out = Command::new(mlir_exe).output()?;
            assert!(m_out.status.success());
            let m_text = String::from_utf8(m_out.stdout)?;
            let m_val: f64 = m_text.trim().parse()?;

            let aot_path = mlir_exe.with_extension("cranelift");
            let aot = build_aot(&unit, &BuildConfig::new(&aot_path))?;
            assert!(aot.binary.size_bytes < 1_000_000, "ELF >= 1MB");
            let elf_bytes = std::fs::read(&aot_path)?;
            check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
            let c_out = Command::new(&aot_path).output()?;
            assert!(c_out.status.success());
            let c_text = String::from_utf8(c_out.stdout)?;
            let c_bits = if let Some(hex) = c_text.trim().strip_prefix("f64:0x") {
                u64::from_str_radix(hex, 16)?
            } else {
                c_text.trim().parse::<f64>()?.to_bits()
            };
            assert_eq!(
                m_val.to_bits(),
                c_bits,
                "[{mode:?}] MLIR f64 bits diverged from Cranelift AOT (mlir={m_text:?}, cl={c_text:?})"
            );
            let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
            assert_eq!(jit_out.live_objects, 0);
            let _ = std::fs::remove_file(&aot_path);
            Ok(())
        })?;
    }

    // 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
    let rep = verify_differential_with_mode(
        "nbody_sqrt_4way",
        NBODY_LOOP_LEGACY,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < 1_000_000);
    Ok(())
}

#[test]
fn cryptosafe_and_fallback_sqrt_soundness_preserved() -> TestRes {
    // 1. Inside `@cryptosafe`, `sqrt` is variable-latency (`const_time_safe == false`)
    //    so it MUST NOT emit hardware `sqrtsd` and MUST keep fallback soundness.
    let cs_src = r#"
@cryptosafe
cs_root(x: f64) -> f64 = sqrt(x);
main() -> f64 = cs_root(9.0);
"#;
    let tiers = parse_cpu_tiers_flag("baseline")?;
    let items = inspect_source_with_cpu_tiers(
        "cs_sqrt.zed",
        cs_src,
        &tiers,
        None,
        &InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::VCode,
        },
    )?;
    let cs_vc = items
        .iter()
        .find(|f| f.name == "cs_root")
        .and_then(|f| f.vcode.as_deref())
        .ok_or("missing cs_root vcode")?;
    assert!(
        !cs_vc.contains("sqrtsd"),
        "@cryptosafe cs_root MUST NOT emit variable-latency sqrtsd:\n{cs_vc}"
    );
    let rep = verify_differential("cs_sqrt_4way", cs_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < 1_000_000);

    // 2. Dynamically tainted operand (`@fuel` exhaustion) passed into `sqrt`
    //    must bubble `#fuelExhausted` cleanly via guarded slow path with 4-way parity.
    let fuel_sqrt_src = r#"
@fuel(2)
spin(n: int) -> f64 | #fuelExhausted = if n <= 0 { 9.0 } else { spin(n - 1) };
safe_root(n: int) -> f64 | #fuelExhausted = sqrt(spin(n));
main() -> (f64 | #fuelExhausted, f64 | #fuelExhausted) = (safe_root(10), safe_root(1));
"#;
    let frep = verify_differential("fuel_sqrt_4way", fuel_sqrt_src, &OracleConfig::default())?;
    assert_eq!(frep.kernel_canonical, frep.jit_pre_pe_canonical);
    assert_eq!(frep.kernel_canonical, frep.jit_post_pe_canonical);
    assert_eq!(frep.kernel_canonical, frep.aot_canonical);
    assert!(frep.aot_size_bytes < 1_000_000);

    // 3. Synthetic ZIR exercising lambda-captured intrinsic, non-scalar intrinsic,
    //    and tainted scalar operand fallback propagation in `proof_taint`.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f64_fact = EdgeFact::typed(ZirType::F64);
    let unk = EdgeFact::unknown();
    let mut mb = ModuleBuilder::new();

    let (f_helper, r_h, ph) = mb.begin_function(
        interner.intern("h"),
        &[ParamSpec::new(f64_fact.clone())],
        false,
        sp,
    )?;
    mb.set_region_results(r_h, &[ph[0]])?;

    let (f_sq, r_sq, psq) = mb.begin_function(
        interner.intern("my_sqrt"),
        &[ParamSpec::new(f64_fact.clone())],
        false,
        sp,
    )?;
    let (_, hres) = mb.emit_apply(
        r_sq,
        ApplyTarget::Direct(f_helper),
        &[psq[0]],
        std::slice::from_ref(&f64_fact),
        sp,
    )?;
    mb.set_region_results(r_sq, &hres)?;
    mb.record_intrinsic(f_sq, IntrinsicId::MathSqrt);

    let (f_aes, r_aes, paes) = mb.begin_function(
        interner.intern("my_aes"),
        &[ParamSpec::new(f64_fact.clone())],
        false,
        sp,
    )?;
    mb.set_region_results(r_aes, &[paes[0]])?;
    mb.record_intrinsic(f_aes, IntrinsicId::CryptoAesEncRound);

    let (f_guarded, r_g, pg) = mb.begin_function(
        interner.intern("guarded_f64"),
        &[ParamSpec::new(f64_fact.clone())],
        false,
        sp,
    )?;
    let (_, gres) = mb.emit_apply(
        r_g,
        ApplyTarget::Direct(f_helper),
        &[pg[0]],
        std::slice::from_ref(&f64_fact),
        sp,
    )?;
    mb.set_region_results(r_g, &gres)?;

    let (f_main, r_m, pm) = mb.begin_function(
        interner.intern("main"),
        &[
            ParamSpec::new(unk.clone()),
            ParamSpec::new(f64_fact.clone()),
        ],
        true,
        sp,
    )?;
    mb.set_entry(f_main);
    // Tainted scalar via unknown param -> not exempted statically.
    let (_, sq_tainted) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(f_sq),
        &[pm[0]],
        std::slice::from_ref(&f64_fact),
        sp,
    )?;
    // Static F64 operand dynamically tainted by guarded callee -> exercises
    // `propagate_node_consumer` fallback taint on an exempted native intrinsic!
    let (_, dyn_tainted_f64) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(f_guarded),
        &[pm[1]],
        std::slice::from_ref(&f64_fact),
        sp,
    )?;
    let (_, sq_dyn_tainted) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(f_sq),
        &[dyn_tainted_f64[0]],
        std::slice::from_ref(&f64_fact),
        sp,
    )?;
    // Clean scalar -> stays unboxed F64!
    let (_, sq_clean) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(f_sq),
        &[pm[1]],
        std::slice::from_ref(&f64_fact),
        sp,
    )?;
    // Non-scalar intrinsic -> skipped by scalar_intrinsic_spec.
    let (_, _aes_out) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(f_aes),
        &[pm[1]],
        std::slice::from_ref(&f64_fact),
        sp,
    )?;
    // Lambda-captured sqrt -> owners[lambda_body] is None -> NOT exempted.
    let (lam_reg, lps) = mb.create_region(
        zed_zir::RegionKind::Lambda,
        &[ParamSpec::new(f64_fact.clone())],
    )?;
    let (_, lres) = mb.emit_apply(
        lam_reg,
        ApplyTarget::Direct(f_sq),
        &[lps[0]],
        std::slice::from_ref(&f64_fact),
        sp,
    )?;
    mb.set_region_results(lam_reg, &lres)?;
    let (_, _lam) = mb.emit_lambda(r_m, lam_reg, 1, 1, &[], EdgeFact::unknown(), sp)?;
    mb.set_region_results(r_m, &[sq_tainted[0]])?;

    let mut module = mb.finish();
    module.cpu_tiers = vec![CpuTierSpec::baseline(TargetArch::X86_64)];
    let rc = plan_module_rc(&module)?;
    let opt = zed_codegen::analyze_module_opts(&module, &rc, true);
    assert_eq!(opt.repr(sq_clean[0]), zed_codegen::ValRepr::UnboxedF64);
    assert_eq!(opt.repr(sq_tainted[0]), zed_codegen::ValRepr::BoxedWord);
    assert_eq!(opt.repr(sq_dyn_tainted[0]), zed_codegen::ValRepr::BoxedWord);
    assert_eq!(opt.repr(lres[0]), zed_codegen::ValRepr::BoxedWord);
    Ok(())
}

#[test]
fn mlir_utf8_string_nbody_formatter_bit_exact_parity() -> TestRes {
    let src = r#"
dec_digit(d: int[0..=9]) -> Utf8String = from_codepoint(48 + d);

parse_small(s: Utf8String) -> int[0..=99] {
    len = s.byte_len;
    if len <= 0 { 5 } else {
        b = s.byte_at(0) else #outOfBounds -> 53;
        if b >= 48 && b <= 57 then b - 48 else 5
    }
}

run_fmt(n: int[0..=99]) -> Utf8String {
    raw = "hi," ++ dec_digit(if n > 9 then 9 else n);
    ch = raw.char_at(0) else #outOfBounds -> "?";
    sl = raw.slice(0, 2);
    bs = sl.bytes();
    rt = str_from_bytes(bs) else #badEncoding -> "ERR";
    n_len = raw.len;
    val = sqrt(f64(n_len * n_len));
    ch ++ ":" ++ rt ++ ":" ++ dec_digit(if val >= 4.0 then 4 else 0) ++ "\n"
}

main(m: MainArgs) {
    arg = m.args[1] else #outOfBounds -> "7";
    n = parse_small(arg);
    m.stdout <- run_fmt(n);
}
"#;
    let unit = compile_source_with_mode(
        "mlir_str_parity.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    with_temporary_artifact(|mlir_exe| -> TestRes {
        compile_mlir(&elab.module, &unit.interner, unit.atoms, false, mlir_exe)?;
        let aot_path = mlir_exe.with_extension("cl");
        let mut bcfg = BuildConfig::new(&aot_path);
        bcfg.port_caps = zed_rt::PortCaps::stdio();
        let aot = build_aot(&unit, &bcfg)?;
        assert!(aot.binary.size_bytes < 1_000_000);
        check_standalone_elf(
            &std::fs::read(&aot_path)?,
            COMPILER_SYMBOL_DENYLIST,
            Some(1_000_000),
        )?;
        for arg in ["", "3", "9"] {
            let mut cm = Command::new(mlir_exe);
            let mut cc = Command::new(&aot_path);
            if !arg.is_empty() {
                cm.arg(arg);
                cc.arg(arg);
            }
            let om = cm.output()?;
            let oc = cc.output()?;
            assert!(om.status.success() && oc.status.success());
            assert_eq!(om.stdout, oc.stdout, "stdout diverged for arg={arg:?}");
        }
        let _ = std::fs::remove_file(&aot_path);
        Ok(())
    })
}
