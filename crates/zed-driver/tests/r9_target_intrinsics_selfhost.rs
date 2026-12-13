#![forbid(unsafe_code)]
//! Comprehensive end-to-end verification suite for `R9-04b/target-intrinsics-selfhost`
//! (`design/05-04 §5b.1–§5b.5`, closing `R9-04b`).
//!
//! Verifies all 11 pure-Zed self-hosted `@intrinsic` modules across:
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, `PortCaps = []`, AST-idempotent fmt),
//!    workspace & standalone `UNIFORM_BLOCKS` compilation, and `TraceOrderCert` `Proved`.
//! 2. Exhaustive `5 x 26 = 130`-cell Rust-vs-Zed differential matrix parity across
//!    `zed/compiler/intrinsics.zed`, `zed/bootstrap_full/compiler/intrinsics.zed`, and
//!    `zed/backend/mlir_llvm/intrinsics.zed` (all `1,040` lowering + `DIT_DOIT` states).
//! 3. `@intrinsic` decl validation, `@equivalent` query enforcement across all AST
//!    containers, and `O(T*(V+E))` multi-tier specialization + fallback tree-shaking.
//! 4. Live x86-64 hardware execution (`/usr/bin/cc`) + `/usr/bin/objdump -d -M intel`
//!    audit of all 9 real hardware encodings (`popcnt`, `lzcnt`, `tzcnt`, `bswap`,
//!    `rorx`, `sqrtsd`, `vfmadd213sd`, `aesenc`, `pclmulqdq`) + ISA tier dispatch.
//! 5. Exact AArch64 4-byte word decoding & simulation (`CNT/ADDV`, `CLZ`, `RBIT+CLZ`,
//!    `REV`, `FMADD`, `FSQRT`, `FABS`, `AESE`, `PMULL`, `MSR DIT`, soft-FP/NEON/Crypto).
//! 6. Live V8 (`/usr/bin/node`) validation & execution of Wasm32 scalar + live SIMD128
//!    `i8x16.swizzle` (`0xfd 0x0e`) binaries + tier dispatcher.
//! 7. MLIR/LLVM, GPU (`CUDA`/`ROCm`/`Metal`/`Vulkan`), and HDL/RTL lowering contracts.
//! 8. Full 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler syms,
//!    `live_objects() == 0`) across all 8 executable entrypoints.
//! 9. Fail-closed negative controls across compiler, bootstrap mirror, and all 6 backends.

#[path = "r9_target_intrinsics_selfhost/helpers.rs"]
mod helpers;

use std::error::Error;
use std::fs;
use std::process::Command;

use helpers::{
    COMPILER_TI_FILES, STANDALONE_TI_FILES, TempDirGuard, TestRes, assert_4way_and_elf_with_mode,
    bytes_to_js_array, call_jit_byte_vec, call_jit_i64, compile_checked_unit,
    compile_checked_unit_with_mode, compile_unit_jit, decode_and_run_arm64_ti,
    decode_wasm_func0_opcodes, detect_external_mode, link_intrinsics_src, read_rel, repo_root,
    run_jit_canonical, run_jit_canonical_with_mode, run_node_script,
    verify_exec_trace_order_proved_with_mode, verify_zed_file_hygiene,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_codegen::intrinsics::effective_intrinsic_lowering;
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, compile_workspace_file, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::Interner;
use zed_resolve::{parse_manifest, resolve_unit};
use zed_rt::{OwnedWord, RtContext, select_tier_index};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;
use zed_zir::{CpuTierSpec, IntrinsicId, TargetArch, cpu_feat, required_feature_mask};

fn arch_code(a: TargetArch) -> i64 {
    match a {
        TargetArch::X86_64 => 0,
        TargetArch::Aarch64 => 1,
        TargetArch::ArmSoftfp => 2,
        TargetArch::Wasm32 => 3,
        TargetArch::Riscv64 => 4,
    }
}

fn check_standalone_uniform(rel: &str) -> TestRes {
    let src = read_rel(rel)?;
    let mode = if rel.starts_with("zed/backend/") {
        SyntaxMode::DotAssign
    } else {
        detect_external_mode(&src)
    };
    let check_cfg = if mode == SyntaxMode::DotAssign {
        CheckConfig::DOT_ASSIGN
    } else {
        CheckConfig::UNIFORM_BLOCKS
    };
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, mode);
    assert!(parsed.errors.is_empty(), "{rel} parse err");
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "{rel} resolve err: {:?}",
        resolved.errors
    );
    let checked = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(&src),
        check_cfg,
    );
    assert!(
        checked.diags.is_empty(),
        "{rel} check err: {:?}",
        checked.diags
    );
    Ok(())
}

#[test]
fn t1_hygiene_fmt_portcaps_and_trace_order_all_11_modules() -> TestRes {
    for rel in COMPILER_TI_FILES.iter().chain(STANDALONE_TI_FILES.iter()) {
        verify_zed_file_hygiene(rel)?;
    }
    let entry = repo_root().join("zed/compiler/intrinsics.zed");
    let ws_mode = detect_external_mode(&fs::read_to_string(&entry)?);
    let pkg_cfg = PackageConfig {
        syntax_mode: ws_mode,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg_cfg)?;
    assert!(
        !ws.has_errors(),
        "ws err:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let manifest = parse_manifest(FileId(0), &read_rel("zed/compiler/zed.manifest")?)
        .map_err(|e| format!("manifest err: {e:?}"))?;
    assert!(manifest.grants.is_empty(), "expected PortCaps = []");
    assert!(ws.units.iter().any(|u| u.dotted == "libzed.src.core.ds"));
    for rel in COMPILER_TI_FILES {
        let cw = compile_workspace_file(&repo_root().join(rel), pkg_cfg)?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel} ws err:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }
    for rel in STANDALONE_TI_FILES {
        check_standalone_uniform(rel)?;
    }
    let linked = link_intrinsics_src()?;
    let linked_mode = detect_external_mode(&linked);
    let main_compiler = format!("{linked}\nmain() -> int = ti_self_check();\n");
    verify_exec_trace_order_proved_with_mode("compiler_intrinsics", &main_compiler, linked_mode)?;
    for (rel, call) in [
        (
            "zed/bootstrap_full/compiler/intrinsics.zed",
            "bs_ti_self_check()",
        ),
        (
            "zed/backend/x64/intrinsics.zed",
            "x64_intrinsics_self_check()",
        ),
        (
            "zed/backend/arm64/intrinsics.zed",
            "arm64_intrinsics_self_check()",
        ),
        (
            "zed/backend/wasm/intrinsics.zed",
            "wasm_intrinsics_self_check()",
        ),
        (
            "zed/backend/mlir_llvm/intrinsics.zed",
            "mlir_intrinsics_self_check()",
        ),
        (
            "zed/backend/gpu_verify/intrinsics.zed",
            "gpu_intrinsics_self_check()",
        ),
        (
            "zed/backend/hdl/intrinsics.zed",
            "hdl_intrinsics_self_check()",
        ),
    ] {
        let raw = read_rel(rel)?;
        let mode = if rel.starts_with("zed/backend/") {
            SyntaxMode::DotAssign
        } else {
            detect_external_mode(&raw)
        };
        let src = format!("{raw}\nmain() -> int = {call};\n");
        verify_exec_trace_order_proved_with_mode(rel, &src, mode)?;
    }
    Ok(())
}

fn verify_arch_id_matrix(
    ti: (&zed_driver::CompiledUnit, &zed_codegen::JitModule),
    bs: (&zed_driver::CompiledUnit, &zed_codegen::JitModule),
    mlir: (&zed_driver::CompiledUnit, &zed_codegen::JitModule),
    rt: &mut RtContext,
    arch: TargetArch,
) -> TestRes {
    let (ti_unit, ti_jit) = ti;
    let (bs_unit, bs_jit) = bs;
    let (mlir_unit, mlir_jit) = mlir;
    let ac = OwnedWord::int(arch_code(arch));
    for &id in IntrinsicId::ALL {
        let ic = OwnedWord::int(i64::from(id.to_u16()));
        let rust_req = required_feature_mask(arch, id);
        let exp_req = if rust_req == u64::MAX {
            -1
        } else {
            i64::try_from(rust_req)?
        };
        assert_eq!(
            call_jit_i64(ti_unit, ti_jit, rt, "ti_compile_req_mask", &[&ac, &ic])?,
            exp_req
        );
        assert_eq!(
            call_jit_i64(bs_unit, bs_jit, rt, "bs_ti_req_mask", &[&ac, &ic])?,
            exp_req
        );
        assert_eq!(
            call_jit_i64(mlir_unit, mlir_jit, rt, "mlir_ti_req_mask", &[&ac, &ic])?,
            exp_req
        );
        let full_mask = if rust_req == u64::MAX { 0 } else { rust_req };
        for &mask in &[0u64, full_mask] {
            let mw = OwnedWord::int(i64::try_from(mask)?);
            for &dit in &[false, true] {
                let dw = OwnedWord::int(i64::from(dit));
                for &cs in &[false, true] {
                    let cw = OwnedWord::int(i64::from(cs));
                    let mut tier = CpuTierSpec::baseline(arch);
                    tier.req_mask = mask;
                    tier.ct_dit_active = dit;
                    let exp =
                        i64::from(effective_intrinsic_lowering(arch, &tier, id, cs).is_native());
                    let got_ti = call_jit_i64(
                        ti_unit,
                        ti_jit,
                        rt,
                        "ti_eff_flag",
                        &[&ac, &mw, &dw, &ic, &cw],
                    )?;
                    assert_eq!(got_ti, exp, "ti_eff_flag mismatch for {arch:?}/{id:?}");
                    let got_bs = call_jit_i64(
                        bs_unit,
                        bs_jit,
                        rt,
                        "bs_eff_flag",
                        &[&ac, &mw, &dw, &ic, &cw],
                    )?;
                    assert_eq!(got_bs, exp, "bs_eff_flag mismatch for {arch:?}/{id:?}");
                    let got_m = call_jit_i64(
                        mlir_unit,
                        mlir_jit,
                        rt,
                        "mlir_eff_flag",
                        &[&ac, &mw, &dw, &ic, &cw],
                    )?;
                    assert_eq!(got_m, exp, "mlir_eff_flag mismatch for {arch:?}/{id:?}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn t2_exhaustive_5x26_rust_vs_zed_differential_matrix() -> TestRes {
    let linked = link_intrinsics_src()?;
    let bs = read_rel("zed/bootstrap_full/compiler/intrinsics.zed")?;
    let mlir = read_rel("zed/backend/mlir_llvm/intrinsics.zed")?;
    let ti_mode = detect_external_mode(&linked);
    let bs_mode = detect_external_mode(&bs);
    let ti_driver = r#"
ti_eff_flag(a: int, m: int, dit: int, id: int, cs: int) -> int =
    if ti_compile_effective_lowering(a, m, dit != 0, id, cs != 0).is_native { 1 } else { 0 };
ti_sel3(h: int, r0: int, r1: int, r2: int) -> int = ti_compile_select_tier(h, [r0, r1, r2]);
main() -> int = ti_self_check();
"#;
    let bs_driver = r#"
bs_eff_flag(a: int, m: int, dit: int, id: int, cs: int) -> int =
    if bs_ti_effective_native(a, m, dit != 0, id, cs != 0) { 1 } else { 0 };
bs_sel3(h: int, r0: int, r1: int, r2: int) -> int = bs_ti_select_tier(h, [r0, r1, r2]);
main() -> int = bs_ti_self_check();
"#;
    let mlir_driver = r#"
mlir_eff_flag(a: int, m: int, dit: int, id: int, cs: int) -> int =
    if mlir_ti_effective_lowering(a, m, dit != 0, id, cs != 0).is_native then 1 else 0;
main() -> int = mlir_intrinsics_self_check();
"#;
    let ti_unit = compile_checked_unit_with_mode(
        "r9_ti_matrix_ti",
        &format!("{linked}\n\n{ti_driver}"),
        ti_mode,
    )?;
    let ti_jit = compile_unit_jit(&ti_unit)?;
    let bs_unit = compile_checked_unit_with_mode(
        "r9_ti_matrix_bs",
        &format!("{bs}\n\n{bs_driver}"),
        bs_mode,
    )?;
    let bs_jit = compile_unit_jit(&bs_unit)?;
    let mlir_unit = compile_checked_unit("r9_ti_matrix_mlir", &format!("{mlir}\n\n{mlir_driver}"))?;
    let mlir_jit = compile_unit_jit(&mlir_unit)?;
    let mut rt = RtContext::default();
    for arch in [
        TargetArch::X86_64,
        TargetArch::Aarch64,
        TargetArch::ArmSoftfp,
        TargetArch::Wasm32,
        TargetArch::Riscv64,
    ] {
        verify_arch_id_matrix(
            (&ti_unit, &ti_jit),
            (&bs_unit, &bs_jit),
            (&mlir_unit, &mlir_jit),
            &mut rt,
            arch,
        )?;
    }
    let tier_reqs = [cpu_feat::SSE2, cpu_feat::X86_V3, cpu_feat::X86_V4];
    for &h in &[0u64, cpu_feat::SSE2, cpu_feat::X86_V3, cpu_feat::X86_V4] {
        let exp = select_tier_index(h, &tier_reqs) as i64;
        let args = [
            OwnedWord::int(h as i64),
            OwnedWord::int(tier_reqs[0] as i64),
            OwnedWord::int(tier_reqs[1] as i64),
            OwnedWord::int(tier_reqs[2] as i64),
        ];
        let refs = [&args[0], &args[1], &args[2], &args[3]];
        assert_eq!(
            call_jit_i64(&ti_unit, &ti_jit, &mut rt, "ti_sel3", &refs)?,
            exp
        );
        assert_eq!(
            call_jit_i64(&bs_unit, &bs_jit, &mut rt, "bs_sel3", &refs)?,
            exp
        );
    }
    Ok(())
}

const T3_QUERY_AND_STAGE_PROBE: &str = r#"
main() -> (int, int, int, int, int, int, int, int, int) = {
    local n_ok = [
        ti_mk_expr(1, 1, -1, -1, 0, 0, -1),
        ti_mk_expr(9, 2, 6, 6, 0, 0, -1),
        ti_mk_expr(7, 3, 4, -1, 0, 0, -1),
        ti_mk_expr(3, -1, -1, -1, 0, 0, 0),
        ti_mk_expr(5, 5, -1, -1, 0, 0, -1),
        ti_mk_expr(3, -1, -1, -1, 0, 0, 1),
        ti_mk_expr(0, -1, -1, -1, 0, 0, -1),
    ];
    local d_ok = ti_mk_decl(true, true, true, 0, 1, 0, -1, -1, 0, 0);
    local r_ok = ti_compile_check_decl(d_ok, n_ok, []);
    local n_all = [
        ti_mk_expr(12, 1, -1, -1, 0, 0, -1),
        ti_mk_expr(13, 2, 3, -1, 0, 0, -1),
        ti_mk_expr(3, -1, -1, -1, 0, 0, 0),
        ti_mk_expr(14, 4, -1, -1, 0, 2, -1),
        ti_mk_expr(4, -1, -1, -1, 0, 0, 0),
        ti_mk_expr(17, 6, -1, -1, 2, 1, -1),
        ti_mk_expr(18, 7, 8, -1, 0, 0, -1),
        ti_mk_expr(19, 8, -1, -1, 3, 1, -1),
        ti_mk_expr(3, -1, -1, -1, 0, 0, 8),
        ti_mk_expr(15, -1, -1, -1, 4, 1, -1),
        ti_mk_expr(16, -1, -1, -1, 5, 1, -1),
    ];
    local extras = [5, 9, 10, 8, 8, 8];
    local r_all = ti_compile_check_decl(
        ti_mk_decl(false, false, true, -1, 0, -1, -1, -1, 0, 0),
        n_all, extras,
    );
    local n_arm = [
        ti_mk_expr(1, 1, -1, -1, 0, 0, -1),
        ti_mk_expr(9, 2, 3, 2, 0, 0, -1),
        ti_mk_expr(0, -1, -1, -1, 0, 0, -1),
        ti_mk_expr(3, -1, -1, -1, 0, 0, 0),
    ];
    local r_arm = ti_compile_check_decl(
        ti_mk_decl(true, false, true, 0, 1, 0, -1, -1, 0, 0),
        n_arm, [],
    );
    local r_sig = ti_compile_check_decl(
        ti_mk_decl(true, true, true, 8, 2, 1, 1, -1, 1, -1),
        [], [],
    );
    local v3_nodit = ti_compile_tier_from_host(0, 1023);
    local m_cs = ti_mk_stage_mod(
        [
            ti_mk_stage_func(0, true, 0, false, false, true, 0, 0),
            ti_mk_stage_func(1, true, 1, false, false, true, 0, 0),
            ti_mk_stage_func(2, true, 5, false, false, true, 0, 0),
            ti_mk_stage_func(3, false, -1, true, true, true, 0, 1),
            ti_mk_stage_func(4, false, -1, false, false, true, 1, 2),
        ],
        [
            ti_mk_stage_node(3, 0, -1, -1),
            ti_mk_stage_node(3, 1, -1, -1),
            ti_mk_stage_node(5, 2, -1, -1),
        ],
        [v3_nodit],
    );
    local r_cs = ti_compile_stage(m_cs);
    local m_mix = ti_mk_stage_mod(
        [
            ti_mk_stage_func(0, true, 0, false, false, true, 0, 0),
            ti_mk_stage_func(1, true, 5, false, false, true, 0, 0),
            ti_mk_stage_func(2, false, -1, false, true, true, 0, 2),
            ti_mk_stage_func(3, false, -1, false, false, true, 2, 1),
        ],
        [
            ti_mk_stage_node(1, 0, -1, -1),
            ti_mk_stage_node(3, 0, -1, -1),
            ti_mk_stage_node(3, 1, -1, -1),
        ],
        [ti_compile_tier_baseline(0), ti_compile_tier_named(0, 1)],
    );
    local r_mix = ti_compile_stage(m_mix);
    (
        if r_ok.ok { 1 } else { 0 },
        r_all.equiv_guard_errs,
        r_arm.restricted_errs * 100 + r_sig.sig_mismatch_errs * 10 + r_arm.equiv_guard_errs,
        r_cs.fallbacks_pruned * 10 + r_cs.fallbacks_retained,
        r_mix.specialized_funcs,
        r_mix.tier_variants_created,
        r_mix.fallbacks_pruned,
        r_mix.fallbacks_retained,
    )
};
"#;

#[test]
fn t3_query_check_equivalent_and_multi_tier_staging() -> TestRes {
    let linked = link_intrinsics_src()?;
    let bs = read_rel("zed/bootstrap_full/compiler/intrinsics.zed")?;
    let ti_mode = detect_external_mode(&linked);
    let bs_mode = detect_external_mode(&bs);
    let probe = if ti_mode == SyntaxMode::DotAssign {
        T3_QUERY_AND_STAGE_PROBE
            .replace("    local ", "    ")
            .replace(
                "(int, int, int, int, int, int, int, int, int)",
                "(int, int, int, int, int, int, int, int)",
            )
    } else {
        T3_QUERY_AND_STAGE_PROBE.replace(
            "(int, int, int, int, int, int, int, int, int)",
            "(int, int, int, int, int, int, int, int)",
        )
    };
    let out = run_jit_canonical_with_mode(
        "r9_ti_query_and_stage",
        &format!("{linked}\n\n{probe}"),
        ti_mode,
    )?;
    assert_eq!(
        out,
        "tuple:(int:1,int:7,int:111,int:12,int:1,int:2,int:1,int:1)"
    );
    let bs_lp = if bs_mode == SyntaxMode::DotAssign {
        ""
    } else {
        "local "
    };
    let bs_probe = format!(
        "{bs}\n\n\
         main() -> int = {{\n\
             {bs_lp}bs_ok = bs_ti_check_query([1, 9, 3, 0], [1, 2, -1, -1], [-1, 3, -1, -1], [-1, -1, 0, -1], 0);\n\
             {bs_lp}bs_bad = bs_ti_check_query([1, 9, 0, 3], [1, 2, -1, -1], [-1, 3, -1, -1], [-1, -1, -1, 0], 0);\n\
             bs_ok * 10 + bs_bad\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical_with_mode("r9_ti_query_and_stage_bs", &bs_probe, bs_mode)?,
        "int:1"
    );
    Ok(())
}

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn emit_x64_obj_bytes() -> Result<[Vec<u8>; 3], Box<dyn Error>> {
    let x64 = read_rel("zed/backend/x64/intrinsics.zed")?;
    let elf = strip_main(&read_rel("zed/backend/x64/elf64.zed")?);
    let driver = r#"
cat_b(a: [int], b: [int]) -> [int] =
    loop i { while i < b.len; initial .v = a; v' = v.push(b[i] else #outOfBounds -> 0); }.v;
emit_obj_a() -> [int] = {
    c0 = x64_emit_ti_popcnt_fn();
    c1 = x64_emit_ti_lzcnt_fn();
    c2 = x64_emit_ti_tzcnt_fn();
    c3 = x64_emit_ti_bswap_fn();
    o1 = c0.len;
    o2 = o1 + c1.len;
    o3 = o2 + c2.len;
    all = cat_b(cat_b(cat_b(c0, c1), c2), c3);
    x64_emit_elf64(all, [0, o1, o2, o3], [c0.len, c1.len, c2.len, c3.len], [], false)
};
emit_obj_b() -> [int] = {
    c0 = x64_emit_ti_rorx_imm_fn(7);
    c1 = x64_emit_ti_sqrtsd_fn();
    c2 = x64_emit_ti_vfmadd213sd_fn();
    c3 = x64_emit_ti_tier_dispatch_fn(1023, 16383);
    o1 = c0.len;
    o2 = o1 + c1.len;
    o3 = o2 + c2.len;
    all = cat_b(cat_b(cat_b(c0, c1), c2), c3);
    x64_emit_elf64(all, [0, o1, o2, o3], [c0.len, c1.len, c2.len, c3.len], [], false)
};
emit_obj_c() -> [int] = {
    c0 = x64_emit_ti_aesenc_fn();
    c1 = x64_emit_ti_pclmulqdq_fn();
    x64_emit_elf64(cat_b(c0, c1), [0, c0.len], [c0.len, c1.len], [], false)
};
main() -> int = x64_intrinsics_self_check();
"#;
    let unit = compile_checked_unit("r9_ti_x64_objs", &format!("{elf}\n\n{x64}\n\n{driver}"))?;
    let jit = compile_unit_jit(&unit)?;
    let mut rt = RtContext::default();
    let oa = call_jit_byte_vec(&unit, &jit, &mut rt, "emit_obj_a")?;
    let ob = call_jit_byte_vec(&unit, &jit, &mut rt, "emit_obj_b")?;
    let oc = call_jit_byte_vec(&unit, &jit, &mut rt, "emit_obj_c")?;
    Ok([oa, ob, oc])
}

const X64_HARNESS_A_C: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern int64_t zed_fn0(int64_t);
extern int64_t zed_fn1(int64_t);
extern int64_t zed_fn2(int64_t);
extern uint64_t zed_fn3(uint64_t);
int main(int argc, char **argv) {
    uint64_t f = argc > 1 ? (uint64_t)strtoull(argv[1], NULL, 10) : 0;
    if (zed_fn3(0x0123456789ABCDEFULL) != 0xEFCDAB8967452301ULL) return 11;
    if ((f & 1) && zed_fn0(0x00FF00FF00FF00FFLL) != 32) return 14;
    if ((f & 2) && (zed_fn1(0) != 64 || zed_fn1(1LL << 52) != 11)) return 15;
    if ((f & 4) && (zed_fn2(0) != 64 || zed_fn2(0x1000) != 12)) return 16;
    printf("OK_A");
    return 0;
}
"#;

const X64_HARNESS_B_C: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
extern uint64_t zed_fn0(uint64_t);
extern double zed_fn1(double);
extern double zed_fn2(double, double, double);
extern int64_t zed_fn3(int64_t);
int main(int argc, char **argv) {
    uint64_t f = argc > 1 ? (uint64_t)strtoull(argv[1], NULL, 10) : 0;
    if (fabs(zed_fn1(144.0) - 12.0) > 1e-12) return 12;
    if (zed_fn3(1) != 0 || zed_fn3(1023) != 1 || zed_fn3(16383) != 2 || zed_fn3(1022) != 0) return 13;
    if ((f & 8) && zed_fn0(0x80ULL) != 1ULL) return 17;
    if ((f & 16) && fabs(zed_fn2(3.0, 4.0, 5.0) - 17.0) > 1e-12) return 18;
    printf("OK_B");
    return 0;
}
"#;

const X64_HARNESS_C_C: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <emmintrin.h>
extern __m128i zed_fn0(__m128i, __m128i);
extern __m128i zed_fn1(__m128i, __m128i);
int main(int argc, char **argv) {
    uint64_t f = argc > 1 ? (uint64_t)strtoull(argv[1], NULL, 10) : 0;
    if ((f & 32)) {
        __m128i r = zed_fn0(_mm_set1_epi8(1), _mm_set1_epi8(2));
        __m128i p = zed_fn1(_mm_set_epi64x(0, 0x57), _mm_set_epi64x(0, 0x83));
        if (_mm_cvtsi128_si64(p) != 0x2B79LL || _mm_cvtsi128_si64(r) == 0) return 19;
    }
    printf("OK_C");
    return 0;
}
"#;

fn run_c_x64_harness(
    tmp: &TempDirGuard,
    tag: &str,
    c_src: &str,
    obj: &std::path::Path,
    flags: u64,
    expected: &str,
) -> TestRes {
    let c_path = tmp.path().join(format!("{tag}.c"));
    let exe_path = tmp.path().join(format!("{tag}_bin"));
    fs::write(&c_path, c_src)?;
    let cc = Command::new("/usr/bin/cc")
        .args(["-O2", "-o"])
        .arg(&exe_path)
        .args([&c_path, obj])
        .arg("-lm")
        .output()?;
    assert!(
        cc.status.success(),
        "cc {tag}: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&exe_path).arg(flags.to_string()).output()?;
    assert!(
        run.status.success(),
        "x64 {tag} exit={:?}",
        run.status.code()
    );
    assert_eq!(String::from_utf8(run.stdout)?, expected);
    Ok(())
}

fn host_x86_flags() -> u64 {
    let mut f = 0u64;
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    {
        if std::is_x86_feature_detected!("popcnt") {
            f |= 1;
        }
        if std::is_x86_feature_detected!("abm") {
            f |= 2;
        }
        if std::is_x86_feature_detected!("bmi1") {
            f |= 4;
        }
        if std::is_x86_feature_detected!("bmi2") {
            f |= 8;
        }
        if std::is_x86_feature_detected!("fma") {
            f |= 16;
        }
        if std::is_x86_feature_detected!("aes") && std::is_x86_feature_detected!("pclmulqdq") {
            f |= 32;
        }
    }
    f
}

#[test]
fn t4_x64_live_hardware_execution_and_objdump_audit() -> TestRes {
    let [oa, ob, oc] = emit_x64_obj_bytes()?;
    let tmp = TempDirGuard::new("x64_ti")?;
    let (pa, pb, pc) = (
        tmp.path().join("a.o"),
        tmp.path().join("b.o"),
        tmp.path().join("c.o"),
    );
    fs::write(&pa, &oa)?;
    fs::write(&pb, &ob)?;
    fs::write(&pc, &oc)?;
    let mut all_dis = String::new();
    for p in [&pa, &pb, &pc] {
        let out = Command::new("/usr/bin/objdump")
            .args(["-d", "-M", "intel"])
            .arg(p)
            .output()?;
        assert!(out.status.success(), "objdump failed on {}", p.display());
        all_dis.push_str(&String::from_utf8(out.stdout)?);
    }
    for mn in [
        "popcnt",
        "lzcnt",
        "tzcnt",
        "bswap",
        "rorx",
        "sqrtsd",
        "vfmadd213sd",
        "aesenc",
        "pclmullqlqdq",
    ] {
        assert!(
            all_dis.contains(mn),
            "missing `{mn}` in objdump:\n{all_dis}"
        );
    }
    let flags = host_x86_flags();
    run_c_x64_harness(&tmp, "ha", X64_HARNESS_A_C, &pa, flags, "OK_A")?;
    run_c_x64_harness(&tmp, "hb", X64_HARNESS_B_C, &pb, flags, "OK_B")?;
    run_c_x64_harness(&tmp, "hc", X64_HARNESS_C_C, &pc, flags, "OK_C")?;
    Ok(())
}

fn verify_arm64_fp_crypto_and_dispatch(
    unit: &zed_driver::CompiledUnit,
    jit: &zed_codegen::JitModule,
    rt: &mut RtContext,
) -> TestRes {
    let (_, d_fma, s_fma) = decode_and_run_arm64_ti(
        &call_jit_byte_vec(unit, jit, rt, "e_fmadd")?,
        &[],
        &[3.0, 4.0, 5.0],
    )?;
    assert!((d_fma - 17.0).abs() < 1e-12 && s_fma.fmadd == 1);
    let (_, d_sq, s_sq) =
        decode_and_run_arm64_ti(&call_jit_byte_vec(unit, jit, rt, "e_fsqrt")?, &[], &[144.0])?;
    assert!((d_sq - 12.0).abs() < 1e-12 && s_sq.fsqrt == 1);
    let (_, d_ab, s_ab) =
        decode_and_run_arm64_ti(&call_jit_byte_vec(unit, jit, rt, "e_fabs")?, &[], &[-42.5])?;
    assert!((d_ab - 42.5).abs() < 1e-12 && s_ab.fabs == 1);
    let (r_ae, _, s_ae) = decode_and_run_arm64_ti(
        &call_jit_byte_vec(unit, jit, rt, "e_aese")?,
        &[0xAA55, 0x00FF],
        &[],
    )?;
    assert_eq!((r_ae, s_ae.aese, s_ae.dit), (0xAAAA, 1, 2));
    let (r_pm, _, s_pm) = decode_and_run_arm64_ti(
        &call_jit_byte_vec(unit, jit, rt, "e_pmull")?,
        &[0x57, 0x83],
        &[],
    )?;
    assert_eq!((r_pm, s_pm.pmull, s_pm.dit), (0x2B79, 1, 2));
    let disp = call_jit_byte_vec(unit, jit, rt, "e_disp")?;
    for &(mask, exp) in &[(0u64, 0u64), (16384, 1), (1032192, 2), (65536, 0)] {
        let (got, _, _) = decode_and_run_arm64_ti(&disp, &[mask], &[])?;
        assert_eq!(got, exp, "arm64 tier dispatch mismatch for mask {mask}");
    }
    Ok(())
}

#[test]
fn t5_arm64_exact_word_decode_dit_and_tier_dispatch() -> TestRes {
    let arm = read_rel("zed/backend/arm64/intrinsics.zed")?;
    let driver = r#"
e_pop_dit() -> [int] = arm64_emit_ti_popcnt_fn(true);
e_pop_raw() -> [int] = arm64_emit_ti_popcnt_fn(false);
e_clz() -> [int] = arm64_emit_ti_clz_fn(true);
e_ctz() -> [int] = arm64_emit_ti_ctz_fn(true);
e_rev() -> [int] = arm64_emit_ti_bswap_fn(true);
e_fmadd() -> [int] = arm64_emit_ti_fmadd_fn();
e_fsqrt() -> [int] = arm64_emit_ti_fsqrt_fn();
e_fabs() -> [int] = arm64_emit_ti_fabs_fn();
e_aese() -> [int] = arm64_emit_ti_aese_fn(true);
e_pmull() -> [int] = arm64_emit_ti_pmull_fn(true);
e_disp() -> [int] = arm64_emit_ti_tier_dispatch_fn(16384, 1032192);
main() -> int = arm64_intrinsics_self_check();
"#;
    let unit = compile_checked_unit("r9_ti_arm64", &format!("{arm}\n\n{driver}"))?;
    let jit = compile_unit_jit(&unit)?;
    let mut rt = RtContext::default();
    let (r_pd, _, s_pd) = decode_and_run_arm64_ti(
        &call_jit_byte_vec(&unit, &jit, &mut rt, "e_pop_dit")?,
        &[0xF0F0_00FF_1234_5678],
        &[],
    )?;
    assert_eq!((r_pd, s_pd.popcnt_seq, s_pd.dit), (29, 1, 2));
    let (r_pr, _, s_pr) = decode_and_run_arm64_ti(
        &call_jit_byte_vec(&unit, &jit, &mut rt, "e_pop_raw")?,
        &[0xFFFF_FFFF_FFFF_FFFF],
        &[],
    )?;
    assert_eq!((r_pr, s_pr.popcnt_seq, s_pr.dit), (64, 1, 0));
    let (r_clz, _, s_clz) = decode_and_run_arm64_ti(
        &call_jit_byte_vec(&unit, &jit, &mut rt, "e_clz")?,
        &[1u64 << 52],
        &[],
    )?;
    assert_eq!((r_clz, s_clz.clz, s_clz.dit), (11, 1, 2));
    let (r_ctz, _, s_ctz) = decode_and_run_arm64_ti(
        &call_jit_byte_vec(&unit, &jit, &mut rt, "e_ctz")?,
        &[0x1000],
        &[],
    )?;
    assert_eq!((r_ctz, s_ctz.rbit, s_ctz.clz, s_ctz.dit), (12, 1, 1, 2));
    let (r_rev, _, s_rev) = decode_and_run_arm64_ti(
        &call_jit_byte_vec(&unit, &jit, &mut rt, "e_rev")?,
        &[0x0123_4567_89AB_CDEF],
        &[],
    )?;
    assert_eq!((r_rev, s_rev.rev, s_rev.dit), (0xEFCD_AB89_6745_2301, 1, 2));
    verify_arm64_fp_crypto_and_dispatch(&unit, &jit, &mut rt)
}

#[test]
fn t6_wasm_live_v8_execution_and_simd128_swizzle() -> TestRes {
    let wasm = read_rel("zed/backend/wasm/intrinsics.zed")?;
    let driver = r#"
w_pop() -> [int] = wasm_emit_ti_i64_unary_module(123);
w_clz() -> [int] = wasm_emit_ti_i64_unary_module(121);
w_ctz() -> [int] = wasm_emit_ti_i64_unary_module(122);
w_rotl() -> [int] = wasm_emit_ti_i64_rot_module(137);
w_sqrt() -> [int] = wasm_emit_ti_f64_unary_module(159);
w_abs() -> [int] = wasm_emit_ti_f64_unary_module(153);
w_swiz() -> [int] = wasm_ti_emit_gated(24, 1048576, true, true);
w_disp() -> [int] = wasm_emit_ti_tier_dispatch_module(1048576);
main() -> int = wasm_intrinsics_self_check();
"#;
    let unit = compile_checked_unit("r9_ti_wasm_v8", &format!("{wasm}\n\n{driver}"))?;
    let jit = compile_unit_jit(&unit)?;
    let mut rt = RtContext::default();

    let b_pop = call_jit_byte_vec(&unit, &jit, &mut rt, "w_pop")?;
    let b_clz = call_jit_byte_vec(&unit, &jit, &mut rt, "w_clz")?;
    let b_ctz = call_jit_byte_vec(&unit, &jit, &mut rt, "w_ctz")?;
    let b_rotl = call_jit_byte_vec(&unit, &jit, &mut rt, "w_rotl")?;
    let b_sqrt = call_jit_byte_vec(&unit, &jit, &mut rt, "w_sqrt")?;
    let b_abs = call_jit_byte_vec(&unit, &jit, &mut rt, "w_abs")?;
    let b_swiz = call_jit_byte_vec(&unit, &jit, &mut rt, "w_swiz")?;
    let b_disp = call_jit_byte_vec(&unit, &jit, &mut rt, "w_disp")?;

    assert!(decode_wasm_func0_opcodes(&b_pop)?.contains(&0x007b));
    assert!(decode_wasm_func0_opcodes(&b_clz)?.contains(&0x0079));
    assert!(decode_wasm_func0_opcodes(&b_ctz)?.contains(&0x007a));
    assert!(decode_wasm_func0_opcodes(&b_rotl)?.contains(&0x0089));
    assert!(decode_wasm_func0_opcodes(&b_sqrt)?.contains(&0x009f));
    assert!(decode_wasm_func0_opcodes(&b_abs)?.contains(&0x0099));
    assert!(decode_wasm_func0_opcodes(&b_swiz)?.contains(&0xfd0e));

    let js = format!(
        r#"
const inst = (u) => new WebAssembly.Instance(new WebAssembly.Module(u)).exports.op;
const pop = inst({pop});
const clz = inst({clz});
const ctz = inst({ctz});
const rotl = inst({rotl});
const sq = inst({sq});
const ab = inst({ab});
const swiz = inst({swiz});
const disp = inst({disp});
if (pop(0x00FF00FF00FF00FFn) !== 32n) throw new Error("pop");
if (clz(1n << 52n) !== 11n) throw new Error("clz");
if (ctz(0x1000n) !== 12n) throw new Error("ctz");
if (rotl(1n, 5n) !== 32n) throw new Error("rotl");
if (Math.abs(sq(144.0) - 12.0) > 1e-12) throw new Error("sqrt");
if (Math.abs(ab(-42.5) - 42.5) > 1e-12) throw new Error("abs");
for (let i = 0; i < 16; i++) {{
    const exp = (16 - i) * 10;
    if (swiz(i) !== exp) throw new Error("swiz " + i + " got " + swiz(i));
}}
if (disp(0n) !== 0 || disp(1048576n) !== 1) throw new Error("disp");
console.log("WASM_V8_SIMD128_OK");
"#,
        pop = bytes_to_js_array(&b_pop),
        clz = bytes_to_js_array(&b_clz),
        ctz = bytes_to_js_array(&b_ctz),
        rotl = bytes_to_js_array(&b_rotl),
        sq = bytes_to_js_array(&b_sqrt),
        ab = bytes_to_js_array(&b_abs),
        swiz = bytes_to_js_array(&b_swiz),
        disp = bytes_to_js_array(&b_disp),
    );
    assert_eq!(run_node_script(&js)?, "WASM_V8_SIMD128_OK");
    Ok(())
}

#[test]
fn t7_extra_backends_mlir_gpu_and_hdl_contracts() -> TestRes {
    let mlir = read_rel("zed/backend/mlir_llvm/intrinsics.zed")?;
    let gpu = read_rel("zed/backend/gpu_verify/intrinsics.zed")?;
    let hdl = read_rel("zed/backend/hdl/intrinsics.zed")?;
    let probe = r#"
main() -> (int, int, int, int, int, int) = {
    m1 = mlir_emit_ti_func(0, 1023, true, 0, true);
    m2 = mlir_emit_ti_func(0, 1023, true, 7, true);
    g_cu = gpu_ti_audit_target(10, true, true, false);
    g_mt = gpu_ti_audit_target(12, true, true, false);
    h_bsw = hdl_ti_plan(0, true, 5, true);
    h_sq_cs = hdl_ti_plan(0, true, 7, true);
    (
        mlir_intrinsics_self_check() + gpu_intrinsics_self_check() + hdl_intrinsics_self_check(),
        if m1 != "" && m2 != "" && m1 != m2 then 1 else 0,
        g_cu[0] * 100 + g_cu[1],
        g_mt[0] * 100 + g_mt[1],
        h_bsw.est_luts + h_bsw.latency_cycles,
        if !h_sq_cs.is_hardware && h_sq_cs.isochronous then 1 else 0,
    )
};
"#;
    let out = run_jit_canonical(
        "r9_ti_extra_backends",
        &format!("{mlir}\n\n{gpu}\n\n{hdl}\n\n{probe}"),
    )?;
    assert_eq!(out, "tuple:(int:3,int:1,int:1907,int:917,int:0,int:1)");
    Ok(())
}

#[test]
fn t8_4way_differential_parity_and_stripped_aot_elf_all_8_entrypoints() -> TestRes {
    let linked = link_intrinsics_src()?;
    let ws_mode = detect_external_mode(&linked);
    assert_4way_and_elf_with_mode(
        "ti_compiler_4way",
        &format!("{linked}\nmain() -> int = ti_self_check();\n"),
        "int:1",
        ws_mode,
    )?;
    let entries = [
        (
            "ti_bs_4way",
            "zed/bootstrap_full/compiler/intrinsics.zed",
            "bs_ti_self_check()",
        ),
        (
            "ti_x64_4way",
            "zed/backend/x64/intrinsics.zed",
            "x64_intrinsics_self_check()",
        ),
        (
            "ti_arm64_4way",
            "zed/backend/arm64/intrinsics.zed",
            "arm64_intrinsics_self_check()",
        ),
        (
            "ti_wasm_4way",
            "zed/backend/wasm/intrinsics.zed",
            "wasm_intrinsics_self_check()",
        ),
        (
            "ti_mlir_4way",
            "zed/backend/mlir_llvm/intrinsics.zed",
            "mlir_intrinsics_self_check()",
        ),
        (
            "ti_gpu_4way",
            "zed/backend/gpu_verify/intrinsics.zed",
            "gpu_intrinsics_self_check()",
        ),
        (
            "ti_hdl_4way",
            "zed/backend/hdl/intrinsics.zed",
            "hdl_intrinsics_self_check()",
        ),
    ];
    for (tag, rel, call) in entries {
        let raw = read_rel(rel)?;
        let mode = if rel.starts_with("zed/backend/") {
            SyntaxMode::DotAssign
        } else {
            detect_external_mode(&raw)
        };
        let src = format!("{raw}\nmain() -> int = {call};\n");
        assert_4way_and_elf_with_mode(tag, &src, "int:1", mode)?;
    }
    Ok(())
}

#[test]
fn t9_fail_closed_negative_controls_all_layers() -> TestRes {
    let linked = link_intrinsics_src()?;
    let bs = read_rel("zed/bootstrap_full/compiler/intrinsics.zed")?;
    let ti_mode = detect_external_mode(&linked);
    let bs_mode = detect_external_mode(&bs);
    let x64 = read_rel("zed/backend/x64/intrinsics.zed")?;
    let arm = read_rel("zed/backend/arm64/intrinsics.zed")?;
    let wasm = read_rel("zed/backend/wasm/intrinsics.zed")?;
    let mlir = read_rel("zed/backend/mlir_llvm/intrinsics.zed")?;
    let gpu = read_rel("zed/backend/gpu_verify/intrinsics.zed")?;
    let hdl = read_rel("zed/backend/hdl/intrinsics.zed")?;
    let ti_probe = r#"
main() -> int =
    if ti_compile_req_mask(9, 0) == -1
        && ti_compile_req_mask(0, -1) == -1
        && ti_compile_req_mask(0, 26) == -1
        && !ti_compile_tier_named(0, 99).valid
        && !ti_compile_tier_from_host(0, -1).valid
        && !ti_compile_stage(ti_mk_stage_mod([], [], [])).ok
        && ti_compile_check_decl(
            ti_mk_decl(false, false, true, -1, 0, -1, -1, -1, 0, 0),
            [ti_mk_expr(11, 0, -1, -1, 0, 0, -1)], [],
        ).equiv_guard_errs == 1
        && ti_compile_check_decl(
            ti_mk_decl(false, false, true, -1, 0, -1, -1, -1, 0, 0),
            [
                ti_mk_expr(1, 1, -1, -1, 0, 0, -1),
                ti_mk_expr(9, 2, 3, 3, 0, 0, -1),
                ti_mk_expr(3, -1, -1, -1, 0, 0, 99),
                ti_mk_expr(0, -1, -1, -1, 0, 0, -1),
            ], [],
        ).sig_mismatch_errs == 1
    { 1 } else { 0 };
"#;
    let bs_probe = r#"
main() -> int =
    if bs_ti_check_query([11], [0], [-1], [-1], 0) == 1
        && bs_ti_req_mask(-1, 0) == -1
        && !bs_ti_effective_native(0, 16383, false, 0, true)
    { 1 } else { 0 };
"#;
    let be_probe = r#"
main() -> int = {
    ok = x64_emit_ti_rorx_imm_fn(-1).len == 0
        && x64_emit_ti_rorx_imm_fn(64).len == 0
        && x64_emit_ti_tier_dispatch_fn(-1, 16383).len == 0
        && x64_ti_emit_gated(99, 16383, true, false).len == 0
        && arm64_emit_ti_tier_dispatch_fn(-1, 1032192).len == 0
        && arm64_ti_emit_gated(7, 16384, true, true).len == 0
        && wasm_emit_ti_i64_unary_module(0).len == 0
        && wasm_emit_ti_i64_rot_module(0).len == 0
        && wasm_emit_ti_f64_unary_module(0).len == 0
        && wasm_emit_ti_simd128_swizzle_module([1, 2], [1, 2]).len == 0
        && wasm_emit_ti_simd128_swizzle_module(
            [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256],
            [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
        ).len == 0
        && wasm_emit_ti_tier_dispatch_module(-1).len == 0
        && !mlir_ti_effective_lowering(0, -1, true, 0, false).valid
        && mlir_emit_ti_func(9, 0, true, 0, false) == ""
        && !gpu_ti_effective_lowering(9, true, true, 0, false).valid
        && gpu_ti_audit_target(9, true, true, false)[0] == -1
        && !hdl_ti_plan(9, true, 0, false).valid
        && hdl_emit_ti_verilog(0, true, 99, false) == "";
    if ok then 1 else 0
};
"#;
    assert_eq!(
        run_jit_canonical_with_mode(
            "r9_ti_neg_ctrls_ti",
            &format!("{linked}\n\n{ti_probe}"),
            ti_mode
        )?,
        "int:1"
    );
    assert_eq!(
        run_jit_canonical_with_mode(
            "r9_ti_neg_ctrls_bs",
            &format!("{bs}\n\n{bs_probe}"),
            bs_mode
        )?,
        "int:1"
    );
    assert_eq!(
        run_jit_canonical(
            "r9_ti_neg_ctrls_be",
            &format!("{x64}\n\n{arm}\n\n{wasm}\n\n{mlir}\n\n{gpu}\n\n{hdl}\n\n{be_probe}"),
        )?,
        "int:1"
    );
    Ok(())
}

const T10_P0_REGRESSIONS_PROBE: &str = r#"
main() -> (int, int, int, int, int, int) = {
    // P0-1a: Single-tier `[x64_v3]` dead `else` (`clmul`) MUST prune BOTH fallbacks (`2/0`).
    local v3 = ti_compile_tier_named(0, 1);
    local r_s1 = ti_compile_stage(ti_mk_stage_mod(
        [
            ti_mk_stage_func(0, true, 0, false, false, true, 0, 0),
            ti_mk_stage_func(1, true, 21, false, false, true, 0, 0),
            ti_mk_stage_func(2, false, -1, false, true, true, 0, 4),
        ],
        [
            ti_mk_stage_node(1, 0, -1, -1),
            ti_mk_stage_node(2, 0, 2, 3),
            ti_mk_stage_node(3, 0, -1, -1),
            ti_mk_stage_node(3, 1, -1, -1),
        ],
        [v3],
    ));
    // P0-1b: Multi-tier `[baseline, v3]` tier-invariant dead `then` (`aes_enc`) MUST prune BOTH (`2/0`).
    local r_m1 = ti_compile_stage(ti_mk_stage_mod(
        [
            ti_mk_stage_func(0, true, 18, false, false, true, 0, 0),
            ti_mk_stage_func(1, true, 5, false, false, true, 0, 0),
            ti_mk_stage_func(2, false, -1, false, true, true, 0, 4),
        ],
        [
            ti_mk_stage_node(1, 18, -1, -1),
            ti_mk_stage_node(2, 0, 2, 3),
            ti_mk_stage_node(3, 0, -1, -1),
            ti_mk_stage_node(3, 1, -1, -1),
        ],
        [ti_compile_tier_baseline(0), v3],
    ));
    // P0-1c: `ConstBool(0)` dead `then` (`clmul`) MUST prune dead arm fallback (`1/0`).
    local r_cb = ti_compile_stage(ti_mk_stage_mod(
        [
            ti_mk_stage_func(0, true, 21, false, false, true, 0, 0),
            ti_mk_stage_func(1, false, -1, false, true, true, 0, 4),
        ],
        [
            ti_mk_stage_node(7, 0, -1, -1),
            ti_mk_stage_node(2, 0, 2, 3),
            ti_mk_stage_node(3, 0, -1, -1),
            ti_mk_stage_node(0, -1, -1, -1),
        ],
        [v3],
    ));
    // P0-2a: Stacked `@equivalent @inline { if target::has_intrinsic(0) ... }` -> OK in compiler + bs!
    local d_plain = ti_mk_decl(false, false, true, -1, 0, -1, -1, -1, 0, 0);
    local n_stack = [
        ti_mk_expr(1, 1, -1, -1, 0, 0, -1),
        ti_mk_expr(2, 2, -1, -1, 0, 0, -1),
        ti_mk_expr(11, 3, -1, -1, 0, 0, -1),
        ti_mk_expr(9, 4, 5, 5, 0, 0, -1),
        ti_mk_expr(3, -1, -1, -1, 0, 0, 0),
        ti_mk_expr(0, -1, -1, -1, 0, 0, -1),
    ];
    local ok_stack = if ti_compile_check_decl(d_plain, n_stack, []).ok
    { 1 } else { 0 };
    // P0-2b: `@equivalent match` arm guard OK, arm body REJECTED; unwrapped `match` arm guard REJECTED!
    local n_mg_ok = [
        ti_mk_expr(1, 1, -1, -1, 0, 0, -1),
        ti_mk_expr(10, 4, 2, -1, 0, 0, -1),
        ti_mk_expr(20, 3, 4, -1, 0, 0, -1),
        ti_mk_expr(3, -1, -1, -1, 0, 0, 0),
        ti_mk_expr(0, -1, -1, -1, 0, 0, -1),
    ];
    local n_mb_bad = [
        ti_mk_expr(1, 1, -1, -1, 0, 0, -1),
        ti_mk_expr(10, 4, 2, -1, 0, 0, -1),
        ti_mk_expr(20, -1, 3, -1, 0, 0, -1),
        ti_mk_expr(3, -1, -1, -1, 0, 0, 0),
        ti_mk_expr(0, -1, -1, -1, 0, 0, -1),
    ];
    local ok_match = if ti_compile_check_decl(d_plain, n_mg_ok, []).ok
        && ti_compile_check_decl(d_plain, n_mb_bad, []).equiv_guard_errs == 1
        && ti_compile_check_decl(ti_mk_decl(false, false, true, -1, 0, -1, -1, -1, 0, 1), n_mg_ok, []).equiv_guard_errs == 1
    { 1 } else { 0 };
    (
        r_s1.fallbacks_pruned * 10 + r_s1.fallbacks_retained,
        r_m1.fallbacks_pruned * 10 + r_m1.fallbacks_retained,
        r_cb.fallbacks_pruned * 10 + r_cb.fallbacks_retained,
        ok_stack,
        ok_match,
        r_s1.pruned_gammas + r_m1.pruned_gammas + r_cb.pruned_gammas,
    )
};
"#;

const T10_BE_REGRESSIONS_PROBE: &str = r#"
main() -> (int, int) = {
    v_pop = hdl_emit_ti_verilog(0, true, 0, true);
    v_clz = hdl_emit_ti_verilog(0, true, 1, true);
    v_ctz = hdl_emit_ti_verilog(0, true, 2, true);
    v_rot = hdl_emit_ti_verilog(0, true, 3, true);
    v_clm = hdl_emit_ti_verilog(0, true, 21, true);
    v_aes = hdl_emit_ti_verilog(0, true, 18, true);
    ok_hdl = if v_pop == "module zed_ti_popcnt64(input [63:0] x, output reg [6:0] y); integer k; always @* begin y = 7'd0; for (k = 0; k < 64; k = k + 1) y = y + {6'd0, x[k]}; end endmodule"
        && v_clz != "" && v_ctz != "" && v_rot != "" && v_clm != ""
        && v_aes == "module zed_ti_wrap(input [63:0] a, input [63:0] b, output [63:0] y); zed_ti_bb_aes_sbox_mixcol_round u0(.a(a), .b(b), .y(y)); endmodule"
    then 1 else 0;
    m_fma = mlir_emit_ti_func(0, 1023, true, 8, false);
    m_rot = mlir_emit_ti_func(0, 1023, true, 3, false);
    m_csq = mlir_emit_ti_func(0, 1023, true, 7, true);
    m_cop = mlir_emit_ti_func(0, 1023, true, 14, false);
    m_u8v = mlir_emit_ti_func(0, 1023, true, 23, false);
    ok_mlir = if m_fma == "func.func @zed_ti_call(%a: f64, %b: f64, %c: f64) -> f64 {\n  %r = math.fma %a, %b, %c : f64\n  func.return %r : f64\n}"
        && m_rot == "func.func @zed_ti_call(%a: i64, %b: i64) -> i64 {\n  %r = \"llvm.intr.fshl\"(%a, %a, %b) : (i64, i64, i64) -> i64\n  func.return %r : i64\n}"
        && m_csq == "func.func @zed_ti_call(%a: f64) -> f64 {\n  %r = func.call @zed_fallback(%a) : (f64) -> f64\n  func.return %r : f64\n}"
        && m_cop == "func.func @zed_ti_call(%a: f64, %b: f64) -> f64 {\n  %r = math.copysign %a, %b : f64\n  func.return %r : f64\n}"
        && m_u8v == "func.func @zed_ti_call(%a: vector<16xi8>) -> i1 {\n  %r = func.call @zed_simd_utf8_validate(%a) : (vector<16xi8>) -> i1\n  func.return %r : i1\n}"
    then 1 else 0;
    (ok_hdl, ok_mlir)
};
"#;

#[test]
fn t10_p0_regressions_dead_arms_equiv_unwrap_and_ir_accuracy() -> TestRes {
    let linked = link_intrinsics_src()?;
    let bs = read_rel("zed/bootstrap_full/compiler/intrinsics.zed")?;
    let ti_mode = detect_external_mode(&linked);
    let bs_mode = detect_external_mode(&bs);
    let mlir = read_rel("zed/backend/mlir_llvm/intrinsics.zed")?;
    let hdl = read_rel("zed/backend/hdl/intrinsics.zed")?;
    let ti_probe = if ti_mode == SyntaxMode::DotAssign {
        T10_P0_REGRESSIONS_PROBE.replace("    local ", "    ")
    } else {
        T10_P0_REGRESSIONS_PROBE.to_owned()
    };
    let ti_src = format!("{linked}\n\n{ti_probe}");
    assert_eq!(
        run_jit_canonical_with_mode("r9_ti_p0_ti", &ti_src, ti_mode)?,
        "tuple:(int:20,int:20,int:10,int:1,int:1,int:3)"
    );
    let bs_probe = r#"
main() -> int =
    if bs_ti_check_query([1, 2, 11, 9, 3, 0], [1, 2, 3, 4, -1, -1], [-1, -1, -1, 5, -1, -1], [-1, -1, -1, -1, 0, -1], 0) == 0
        && bs_ti_check_query([1, 9, 2, 3, 0], [1, 2, 3, -1, -1], [-1, 4, -1, -1, -1], [-1, -1, -1, 0, -1], 0) == 0
        && bs_ti_check_query([1, 10, 20, 3, 0], [1, 4, 3, -1, -1], [-1, 2, 4, -1, -1], [-1, -1, -1, 0, -1], 0) == 0
        && bs_ti_check_query([1, 10, 20, 3, 0], [1, 4, -1, -1, -1], [-1, 2, 3, -1, -1], [-1, -1, -1, 0, -1], 0) == 1
    { 1 } else { 0 };
"#;
    assert_eq!(
        run_jit_canonical_with_mode("r9_ti_p0_bs", &format!("{bs}\n\n{bs_probe}"), bs_mode)?,
        "int:1"
    );
    let be_src = format!("{mlir}\n\n{hdl}\n\n{T10_BE_REGRESSIONS_PROBE}");
    assert_eq!(
        run_jit_canonical("r9_ti_p0_be", &be_src)?,
        "tuple:(int:1,int:1)"
    );
    Ok(())
}
