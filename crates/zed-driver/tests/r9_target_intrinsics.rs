//! End-to-end verification suite for `R9-04b/target-intrinsics-rust`
//! (`design/05-04 §5b.1–§5b.5 & §6.3` + `design/04-06 §6.2`).
//!
//! Covers:
//! 1. Exhaustive 26x5 target lowering manifest, `@cryptosafe` DOIT/DIT/`Zkt` gating,
//!    ZIR binary/text codec round-trip, content hashing, and tree-shake remapping.
//! 2. All 7 bitwise `@intrinsic` helpers (`popcount`, `clz`, `ctz`, `rotl`, `rotr`,
//!    `bswap`, `bitreverse`) with 4-way differential parity and `vcode` / fallback pruning.
//! 3. All 10 IEEE-754 math `@intrinsic` helpers (`fabs`, `floor_f64`, `ceil_f64`,
//!    `trunc_f64`, `round_even`, `copysign`, `min_ieee`, `max_ieee`, `sqrt`, `fma`)
//!    with 4-way differential parity and `vcode` / fallback pruning.
//! 4. Multi-target `--cpu-tiers` (`baseline,v3`, `baseline,v3,crypto`, `baseline,v3,v4`)
//!    `@equivalent` specialization, top-of-function dispatch, tier-invariant single
//!    emission, per-tier `zed-opt` vectorization plans, and cross-tier JIT + stripped
//!    AOT ELF parity via `CpuFeatureOverride`.
//! 5. Fail-closed diagnostics (`E_INTRINSIC_RESTRICTED`, `E_INTRINSIC_SIGNATURE_MISMATCH`,
//!    `E_TARGET_QUERY_REQUIRES_EQUIVALENT` with structured `@equivalent` repair) and
//!    `@cryptosafe` rejection of variable-latency `math.sqrt` (`sqrtsd`/`fsqrt`).
//! 6. CLI `--cpu-tiers` parsing, file inspection, and AOT building.

#![forbid(unsafe_code)]

#[path = "r9_target_intrinsics/extra.rs"]
mod extra;
#[path = "r9_target_intrinsics/p0_regressions.rs"]
mod p0_regressions;

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_check::{
    E_INTRINSIC_RESTRICTED, E_INTRINSIC_SIGNATURE_MISMATCH, E_TARGET_QUERY_REQUIRES_EQUIVALENT,
    IntrinsicCheckConfig,
};
use zed_codegen::intrinsics::{
    TargetIntrinsicLowering, effective_intrinsic_lowering, host_active_tier, isa_for_tiers,
    target_intrinsic_lowering,
};
use zed_codegen::{EmitKind, InspectConfig, OptLevel};
use zed_driver::{
    AotOutputMode, BuildConfig, CompileConfig, OracleConfig, build_aot_with_cpu_tiers,
    compile_source, compile_source_with_cpu_tiers, inspect_file_with_cpu_tiers,
    inspect_source_with_cpu_tiers, parse_cpu_tiers_flag, verify_differential,
    verify_multi_tier_differential,
};
use zed_intern::Interner;
use zed_opt::{
    SimdElemKind, plan_multi_tier_vectorization, plan_tier_vectorization, simd_target_for_tier,
};
use zed_rt::cpu_feat as rt_feat;
use zed_rt::{CpuFeatureOverride, active_cpu_feature_mask, host_cpu_feature_mask};
use zed_span::{FileId, Span};
use zed_stage::{
    StageLimits, compile_unit_interleaved_with_intrinsics, stage_intrinsics_multi_tier,
    stage_intrinsics_single_target, tier_lowers_intrinsic_natively,
};
use zed_zir::{
    CpuTierSpec, EdgeFact, IntrinsicCategory, IntrinsicId, IntrinsicTag, ModuleBuilder, PrimOp,
    TargetArch, TierVariantEntry, TreeShakeRoots, ZirType, alpha_hash_module, cpu_feat,
    decode_binary, encode_binary, format_module, parse_module as parse_zir_module,
    required_feature_mask, tree_shake_module, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed-r9-target-intrinsics-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn check_with_intrinsic_cfg(
    src: &str,
    cfg: IntrinsicCheckConfig,
) -> Result<Vec<zed_diag::DiagDoc>, Box<dyn Error>> {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved_with_intrinsics(
        FileId(0),
        src,
        cfg,
        &mut interner,
        StageLimits::default(),
    )?;
    let bag = zed_driver::collect_unit_diagnostics(&staged, &interner);
    Ok(bag.as_slice().to_vec())
}

#[test]
fn t1_zir_manifest_lowering_codec_hash_and_shake() -> TestRes {
    assert_eq!(IntrinsicId::ALL.len(), 26);
    assert_eq!(IntrinsicId::from_canonical("unknown.op"), None);
    assert_eq!(IntrinsicId::from_u16(999), None);

    let arches = [
        TargetArch::X86_64,
        TargetArch::Aarch64,
        TargetArch::ArmSoftfp,
        TargetArch::Wasm32,
        TargetArch::Riscv64,
    ];
    for &id in IntrinsicId::ALL {
        assert_eq!(IntrinsicId::from_canonical(id.canonical_name()), Some(id));
        assert_eq!(IntrinsicId::from_u16(id.to_u16()), Some(id));
        let _cat: IntrinsicCategory = id.category();
        let sig = id.signature();
        assert!(!sig.params.is_empty());
        for arch in arches {
            let req = required_feature_mask(arch, id);
            let full_mask = if req == u64::MAX { 0 } else { req };
            let low = target_intrinsic_lowering(arch, full_mask, id);
            assert_eq!(low.is_native(), req != u64::MAX);
            let no_feat = target_intrinsic_lowering(arch, 0, id);
            assert_eq!(no_feat.is_native(), req == 0);
            let mut tier = CpuTierSpec::baseline(arch);
            tier.req_mask = full_mask;
            tier.ct_dit_active = true;
            let cs_dit = effective_intrinsic_lowering(arch, &tier, id, true);
            if id == IntrinsicId::MathSqrt {
                assert_eq!(cs_dit, TargetIntrinsicLowering::FallbackToZedBody);
            }
            tier.ct_dit_active = false;
            let cs_no_dit = effective_intrinsic_lowering(arch, &tier, id, true);
            if let TargetIntrinsicLowering::NativeInst { dit_required, .. } = low
                && dit_required
            {
                assert_eq!(cs_no_dit, TargetIntrinsicLowering::FallbackToZedBody);
            }
        }
    }

    // Tier parsing across all 5 architectures + unknown rejection + full vectorization matrix.
    let empty_mod = ModuleBuilder::new().finish();
    let _ = plan_multi_tier_vectorization(&empty_mod, None, SimdElemKind::I64, false)?;
    for arch in arches {
        let multi = CpuTierSpec::parse_tier_list("multi", arch)?;
        assert!(multi.len() >= 2);
        assert_eq!(multi[0], CpuTierSpec::baseline(arch));
        for t in &multi {
            let _ = simd_target_for_tier(t);
            let _ = plan_tier_vectorization(&empty_mod, t, None, SimdElemKind::I64, false)?;
        }
        assert!(CpuTierSpec::from_name("nonexistent_tier", arch).is_err());
    }
    let crypto_t = CpuTierSpec::from_name("crypto", TargetArch::X86_64)?;
    let _ = plan_tier_vectorization(&empty_mod, &crypto_t, None, SimdElemKind::I64, true)?;
    let _ = CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::X86_V4);
    let _ = CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::SSE2);
    let _ = CpuTierSpec::from_host_mask(TargetArch::ArmSoftfp, cpu_feat::ARM_VFPV4_NEON);
    let _ = CpuTierSpec::from_host_mask(TargetArch::ArmSoftfp, 0);
    let _ = CpuTierSpec::from_host_mask(TargetArch::Riscv64, 0);
    let _ = CpuTierSpec::from_host_mask(TargetArch::Wasm32, 0);
    let _ = host_active_tier();
    let _ = isa_for_tiers(OptLevel::Speed, false, &[], false)?;
    let _ = isa_for_tiers(
        OptLevel::Fast,
        true,
        &[CpuTierSpec::baseline(TargetArch::X86_64)],
        true,
    )?;
    Ok(())
}

#[test]
fn t1b_zir_target_query_codec_hash_validate_and_shake() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (main_f, main_r, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, qv) = b.emit_prim(
        main_r,
        PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
        &[],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(main_r, &[qv])?;
    b.set_entry(main_f);
    let (dead_f, dead_r, _) = b.begin_function(interner.intern("dead_fn"), &[], false, sp)?;
    let (_, dv) = b.emit_const(
        dead_r,
        zed_zir::ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(dead_r, &[dv])?;
    let mut m = b.finish();

    // Binary + text codec round-trip of `PrimOp::TargetHasIntrinsic`.
    validate_module(&m)?;
    let bin = encode_binary(&m, &interner)?;
    let mut bin_int = Interner::new();
    let dec_bin = decode_binary(&bin, &mut bin_int)?;
    assert_eq!(
        alpha_hash_module(&m, &interner)?,
        alpha_hash_module(&dec_bin, &bin_int)?
    );
    let txt = format_module(&m, &interner)?;
    assert!(txt.contains("target-has-intrinsic"));
    let dec_txt = parse_zir_module(&txt, &mut interner)?;
    assert_eq!(
        alpha_hash_module(&m, &interner)?,
        alpha_hash_module(&dec_txt, &interner)?
    );

    // Side-table digest sensitivity & tree-shake remapping (keeping tier variant live).
    let base_digest = alpha_hash_module(&m, &interner)?;
    m.intrinsics.push(IntrinsicTag {
        func: main_f,
        id: IntrinsicId::BitPopcount,
    });
    m.cryptosafe_funcs.push(main_f);
    m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::X86_64));
    m.tier_variants.push(TierVariantEntry {
        base_func: main_f,
        tier_idx: 0,
        variant_func: dead_f,
    });
    assert_ne!(alpha_hash_module(&m, &interner)?, base_digest);
    validate_module(&m)?;
    let (shaken, stats) = tree_shake_module(&m, &TreeShakeRoots::EntryAndExported)?;
    assert_eq!(stats.funcs_after, 2);
    assert_eq!(shaken.tier_variants.len(), 1);
    assert_eq!(shaken.intrinsic_of(main_f), Some(IntrinsicId::BitPopcount));
    assert!(shaken.is_cryptosafe_func(main_f));

    // Invalid FuncId in side-tables fails validation.
    let mut bad = m;
    bad.intrinsics.push(IntrinsicTag {
        func: zed_zir::FuncId(99),
        id: IntrinsicId::MathSqrt,
    });
    assert!(validate_module(&bad).is_err());
    Ok(())
}

#[test]
fn t2_bitwise_intrinsics_4way_parity_and_vcode_pruning() -> TestRes {
    let src = r#"
check_pop(x: i64) -> int = popcount(x);
check_clz(x: i64) -> int = clz(x);
check_ctz(x: i64) -> int = ctz(x);
check_bswap(x: i64) -> int = bswap(x);
check_bitrev(x: i64) -> int = bitreverse(x);
check_rotl(x: i64, n: i64) -> int = rotl(x, n);
check_rotr(x: i64, n: i64) -> int = rotr(x, n);

main() -> (int, int, int, int, int, int, int, int, int) = (
    check_pop(0) + check_pop(255) + check_pop(-1) + check_pop(-9223372036854775808),
    check_clz(0) + check_clz(1) + check_clz(256) + check_clz(-1),
    check_ctz(0) + check_ctz(1) + check_ctz(256) + check_ctz(-9223372036854775808),
    check_bswap(81985529216486895),
    check_bitrev(1),
    check_rotl(1, 3) + check_rotl(1, -1) + check_rotl(1, 67),
    check_rotr(8, 3) + check_rotr(1, 1) + check_rotr(1, -3),
    popcount(123456789) + clz(123456789) + ctz(123456789),
    bswap(-1) + bitreverse(-1)
);
"#;
    let rep = verify_differential("r9_ti_bitwise_4way", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < zed_driver::MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    // Inspect vcode on v3: native instructions emitted AND fallback bodies pruned!
    let v3 = vec![CpuTierSpec::from_name("v3", TargetArch::X86_64)?];
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::VCode,
    };
    let v3_items = inspect_source_with_cpu_tiers("bit_v3.zed", src, &v3, None, &icfg)?;
    let pop_fn = v3_items
        .iter()
        .find(|f| f.name == "check_pop")
        .ok_or("missing check_pop in v3 inspect")?;
    let pop_vcode = pop_fn.vcode.as_deref().unwrap_or("");
    assert!(
        pop_vcode.contains("popcnt"),
        "expected native popcnt in v3 check_pop vcode:\n{pop_vcode}"
    );
    assert!(
        !v3_items
            .iter()
            .any(|f| f.name == "popcount" || f.name.contains("bit_pop32")),
        "expected popcount pure-Zed fallback to be pruned on v3; got {:?}",
        v3_items.iter().map(|f| &f.name).collect::<Vec<_>>()
    );

    // Inspect on baseline: `popcount` fallback MUST be retained because baseline lacks POPCNT!
    let base = vec![CpuTierSpec::baseline(TargetArch::X86_64)];
    let base_items = inspect_source_with_cpu_tiers("bit_base.zed", src, &base, None, &icfg)?;
    assert!(
        base_items.iter().any(|f| f.name == "popcount"),
        "expected popcount fallback retained on baseline; got {:?}",
        base_items.iter().map(|f| &f.name).collect::<Vec<_>>()
    );
    // Boxed-word fast/fallback guard path under `enable_proof_opts: false`:
    let fast_cfg = zed_driver::RunConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        use_residual: true,
        ..zed_driver::RunConfig::default()
    };
    let fast_unit =
        compile_source_with_cpu_tiers("bit_fast.zed", src, &v3, CompileConfig::default())?;
    let fast_out = zed_driver::run_jit(&fast_unit.unit, &fast_cfg, None)?;
    assert_eq!(fast_out.canonical, rep.kernel_canonical);
    Ok(())
}

#[test]
fn t3_math_intrinsics_4way_parity_and_vcode_pruning() -> TestRes {
    let src = r#"
use_sqrt(x: f64) -> f64 = sqrt(x);
use_fma(a: f64, b: f64, c: f64) -> f64 = fma(a, b, c);
use_round(x: f64) -> f64 = round_even(x);

main() -> (f64, f64, f64, f64, f64, f64, f64, f64, f64, f64, f64, f64, bool) = (
    fabs(-3.5) + fabs(-0.0) + fabs(2.25),
    floor_f64(2.7) + floor_f64(-2.3) + floor_f64(-0.5),
    ceil_f64(2.1) + ceil_f64(-2.9) + ceil_f64(-0.5),
    trunc_f64(2.9) + trunc_f64(-2.9) + trunc_f64(-0.5),
    use_round(0.5) + use_round(1.5) + use_round(2.5) + use_round(-2.5),
    copysign(3.25, -1.0) + copysign(-3.25, 1.0) + copysign(5.0, -0.0),
    min_ieee(-0.0, 0.0) + min_ieee(4.0, -2.0),
    max_ieee(-0.0, 0.0) + max_ieee(4.0, -2.0),
    use_sqrt(0.0) + use_sqrt(1.0) + use_sqrt(2.0) + use_sqrt(3.0) + use_sqrt(9.0) + use_sqrt(0.25),
    use_sqrt(1.0e10) + use_sqrt(1.0e-10),
    use_fma(100000001.0, 99999999.0, -10000000000000000.0),
    use_fma(1.5, 2.5, 0.25),
    (use_sqrt(-1.0) != use_sqrt(-1.0)) && (min_ieee(0.0 / 0.0, 1.0) != min_ieee(0.0 / 0.0, 1.0))
);
"#;
    let rep = verify_differential("r9_ti_math_4way", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < zed_driver::MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let v3 = vec![CpuTierSpec::from_name("v3", TargetArch::X86_64)?];
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::VCode,
    };
    let items = inspect_source_with_cpu_tiers("math_v3.zed", src, &v3, None, &icfg)?;
    for (fname, inst) in [
        ("use_sqrt", "sqrtsd"),
        ("use_fma", "fmadd"),
        ("use_round", "roundsd"),
    ] {
        let vc = items
            .iter()
            .find(|f| f.name == fname)
            .and_then(|f| f.vcode.as_deref())
            .unwrap_or("");
        assert!(vc.contains(inst), "expected {inst} in {fname}:\n{vc}");
    }
    assert!(
        !items
            .iter()
            .any(|f| f.name == "sqrt" || f.name == "fma" || f.name == "round_even"),
        "expected native-only math fallbacks pruned on v3; got {:?}",
        items.iter().map(|f| &f.name).collect::<Vec<_>>()
    );
    // Exercise boxed `SsaVal::Word` float path under `enable_proof_opts: false`:
    let fast_cfg = zed_driver::RunConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        use_residual: true,
        ..zed_driver::RunConfig::default()
    };
    let fast_unit =
        compile_source_with_cpu_tiers("math_fast.zed", src, &v3, CompileConfig::default())?;
    let fast_out = zed_driver::run_jit(&fast_unit.unit, &fast_cfg, None)?;
    assert_eq!(fast_out.canonical, rep.kernel_canonical);
    Ok(())
}

fn assert_multi_tier_vcode(src: &str, tiers: &[CpuTierSpec]) -> TestRes {
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::VCode,
    };
    let items = inspect_source_with_cpu_tiers("multi_tier.zed", src, tiers, None, &icfg)?;
    let inv_count = items
        .iter()
        .filter(|f| f.name.starts_with("tier_invariant_add"))
        .count();
    assert_eq!(inv_count, 1, "tier-invariant fn must be emitted once");
    let base_disp = items
        .iter()
        .find(|f| f.name == "fast_pop_equiv")
        .ok_or("missing base dispatcher")?;
    assert!(
        base_disp.clif.contains("zed_rt_cpu_features_mask")
            || base_disp.vcode.as_deref().unwrap_or("").contains("call"),
        "expected top-of-function runtime dispatch in fast_pop_equiv:\n{}",
        base_disp.clif
    );
    let tier1 = items
        .iter()
        .find(|f| f.name == "fast_pop_equiv__tier1")
        .ok_or("missing fast_pop_equiv__tier1")?;
    assert!(
        !tier1.clif.contains("zed_rt_cpu_features_mask"),
        "hot tier variant must not probe CPU features inside body:\n{}",
        tier1.clif
    );
    assert!(
        tier1.vcode.as_deref().unwrap_or("").contains("popcnt"),
        "v3 tier variant must emit native popcnt:\n{}",
        tier1.vcode.as_deref().unwrap_or("")
    );
    Ok(())
}

#[test]
fn t4_multi_tier_equivalent_dispatch_and_cross_tier_parity() -> TestRes {
    let src = r#"
tier_invariant_add(a: int, b: int) -> int = a + b + 10;

fast_pop_equiv(x: i64, label: Utf8String) -> (int, int) = @equivalent if target::has_intrinsic("bit.popcount") {
    (popcount(x), len(label))
} else {
    (popcount(x), len(label))
};

fast_fma_equiv(a: f64, b: f64, c: f64) -> f64 = @equivalent if target::has_intrinsic("math.fma") {
    fma(a, b, c)
} else {
    fma(a, b, c)
};

main() -> (int, int, f64, int) = {
    local r0, r1 = fast_pop_equiv(65535, "hello_tier");
    local f = fast_fma_equiv(100000001.0, 99999999.0, -10000000000000000.0);
    (r0, r1, f, tier_invariant_add(3, 4))
};
"#;
    let dir = temp_dir("multi_tier")?;
    let tiers = parse_cpu_tiers_flag("baseline,v3,crypto,v4")?;
    assert_eq!(tiers.len(), 4);

    let report = verify_multi_tier_differential("multi_tier.zed", src, &tiers, &dir)?;
    assert_eq!(report.kernel_canonical, report.pre_pe_jit_canonical);
    assert_eq!(report.kernel_canonical, report.post_pe_jit_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);
    assert!(report.aot_elf_bytes < zed_driver::MAX_STANDALONE_AOT_BYTES);
    assert!(report.stage_report.specialized_funcs >= 2);
    assert!(report.stage_report.tier_variants_created >= 8);
    assert!(report.stage_report.pruned_queries >= 8);
    assert!(report.stage_report.pruned_gammas >= 8);
    assert!(report.tier_results.len() >= 2);
    for tr in &report.tier_results {
        assert_eq!(tr.jit_canonical, report.kernel_canonical);
        assert_eq!(tr.aot_canonical, report.kernel_canonical);
        assert_eq!(tr.jit_live_objects, 0);
    }
    let widths: Vec<u16> = report
        .vector_plans
        .iter()
        .map(|p| p.target_spec.vector_bits)
        .collect();
    let tiles: Vec<u16> = report.vector_plans.iter().map(|p| p.tile_bytes).collect();
    assert!(widths.contains(&128) && widths.contains(&256) && widths.contains(&512));
    assert!(tiles.contains(&16) && tiles.contains(&32) && tiles.contains(&64));
    assert_multi_tier_vcode(src, &tiers)?;
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn t5a_fail_closed_security_signature_and_equivalent_guard() -> TestRes {
    let user_intr =
        "@intrinsic(\"bit.popcount\")\nmy_pop(x: int) -> int = 0;\nmain() -> int = my_pop(7);\n";
    let u = compile_source("user_intr.zed", user_intr, CompileConfig::default())?;
    assert!(
        u.diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_INTRINSIC_RESTRICTED)
    );

    let trusted_cfg = IntrinsicCheckConfig {
        allow_intrinsic_decls: true,
        trusted_prelude_start: None,
    };
    for bad_src in [
        "@intrinsic(\"bogus.op\")\nbad1(x: int) -> int = x;\n",
        "@intrinsic(42)\nbad2(x: int) -> int = x;\n",
        "@intrinsic(\"bit.popcount\")\nbad3(x: f64) -> f64 = x;\n",
        "@intrinsic(\"math.fma\")\nbad4(a: f64, b: f64) -> f64 = a + b;\n",
    ] {
        let diags = check_with_intrinsic_cfg(bad_src, trusted_cfg)?;
        assert!(
            diags
                .iter()
                .any(|d| d.code.as_str() == E_INTRINSIC_SIGNATURE_MISMATCH)
        );
    }

    let u_if = compile_source(
        "unguarded_if.zed",
        "main() -> int = if target::has_intrinsic(\"bit.popcount\") { 1 } else { 0 };\n",
        CompileConfig::default(),
    )?;
    let eq_diag = u_if
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == E_TARGET_QUERY_REQUIRES_EQUIVALENT)
        .ok_or("expected E_TARGET_QUERY_REQUIRES_EQUIVALENT")?;
    assert!(
        eq_diag
            .repairs
            .iter()
            .any(|r| r.description.contains("@equivalent"))
    );

    for bad_q in [
        "main() -> int = if !target::has_intrinsic(\"math.fma\") { 1 } else { 0 };\n",
        "main() -> int = { local s = target::intrinsics; 0 };\n",
    ] {
        let uq = compile_source("unguarded.zed", bad_q, CompileConfig::default())?;
        assert!(
            uq.diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == E_TARGET_QUERY_REQUIRES_EQUIVALENT)
        );
    }
    let u_badq = compile_source(
        "bad_query.zed",
        "main() -> int = @equivalent if target::has_intrinsic(\"no.such.intrinsic\") { 1 } else { 1 };\n",
        CompileConfig::default(),
    )?;
    assert!(
        u_badq
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_INTRINSIC_SIGNATURE_MISMATCH)
    );
    Ok(())
}

#[test]
fn t5b_cryptosafe_intrinsic_gating_rejects_var_latency_and_allows_ct() -> TestRes {
    let cs_src = r#"
@cryptosafe
cs_root(x: f64) -> f64 = sqrt(x);

@cryptosafe
cs_pop(x: i64) -> int = popcount(x);

main() -> (f64, int) = (cs_root(9.0), cs_pop(255));
"#;
    let cs_rep = verify_differential("r9_ti_cryptosafe", cs_src, &OracleConfig::default())?;
    assert_eq!(cs_rep.kernel_canonical, cs_rep.aot_canonical);

    let v3 = vec![CpuTierSpec::from_name("v3", TargetArch::X86_64)?];
    let compiled = compile_source_with_cpu_tiers("cs.zed", cs_src, &v3, CompileConfig::default())?;
    assert!(compiled.stage_report.fallbacks_retained >= 1);
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::VCode,
    };
    let cs_items = inspect_source_with_cpu_tiers("cs.zed", cs_src, &v3, None, &icfg)?;
    let cs_root_vc = cs_items
        .iter()
        .find(|f| f.name == "cs_root")
        .and_then(|f| f.vcode.as_deref())
        .unwrap_or("");
    assert!(
        !cs_root_vc.contains("sqrtsd"),
        "@cryptosafe cs_root MUST NOT emit variable-latency sqrtsd:\n{cs_root_vc}"
    );
    let cs_pop_vc = cs_items
        .iter()
        .find(|f| f.name == "cs_pop")
        .and_then(|f| f.vcode.as_deref())
        .unwrap_or("");
    assert!(
        cs_pop_vc.contains("popcnt"),
        "@cryptosafe cs_pop should emit constant-time popcnt under DIT:\n{cs_pop_vc}"
    );
    Ok(())
}

#[test]
fn t6_cli_cpu_tiers_file_inspect_build_and_stage_helpers() -> TestRes {
    let dir = temp_dir("cli_tiers")?;
    let src_path = dir.join("app.zed");
    let bin_path = dir.join("app_bin");
    let src = r#"
compute(x: i64) -> int = @equivalent if target::has_intrinsic("bit.popcount") {
    popcount(x)
} else {
    popcount(x)
};
main() -> int = compute(1023);
"#;
    fs::write(&src_path, src)?;

    assert!(parse_cpu_tiers_flag("invalid_tier_xyz").is_err());
    let tiers = parse_cpu_tiers_flag("baseline,v3")?;
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::VCode,
    };
    let items = inspect_file_with_cpu_tiers(&src_path, &tiers, Some("compute__tier1"), &icfg)?;
    assert_eq!(items.len(), 1);
    assert_eq!(items[0].name, "compute__tier1");

    let mut bcfg = BuildConfig::new(&bin_path);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.output_mode = AotOutputMode::PrintResult;
    let (built, compiled) = build_aot_with_cpu_tiers("app.zed", src, &tiers, &bcfg)?;
    assert!(built.binary.size_bytes < zed_driver::MAX_STANDALONE_AOT_BYTES);
    assert!(!compiled.vector_plans.is_empty());

    // Exercise direct staging + override APIs cleanly.
    let base = CpuTierSpec::baseline(TargetArch::X86_64);
    let v3 = CpuTierSpec::from_name("v3", TargetArch::X86_64)?;
    assert!(!tier_lowers_intrinsic_natively(
        &base,
        IntrinsicId::BitPopcount,
        false
    ));
    assert!(tier_lowers_intrinsic_natively(
        &v3,
        IntrinsicId::BitPopcount,
        false
    ));
    assert!(!tier_lowers_intrinsic_natively(
        &v3,
        IntrinsicId::MathSqrt,
        true
    ));
    let elab = compiled.unit.elaborated().ok_or("missing elaborated")?;
    let (single_m, _, single_rep) = stage_intrinsics_single_target(elab.module.clone(), &v3)?;
    assert!(single_rep.pruned_queries >= 1);
    let _ = plan_multi_tier_vectorization(&single_m, None, SimdElemKind::I64, false)?;
    let mut interner = compiled.unit.interner.clone();
    let (_, _, multi_single) = stage_intrinsics_multi_tier(
        elab.module.clone(),
        std::slice::from_ref(&base),
        &mut interner,
    )?;
    assert!(multi_single.pruned_queries >= 1);

    let host = host_cpu_feature_mask();
    {
        let _g = CpuFeatureOverride::scoped(rt_feat::SSE2);
        assert_eq!(active_cpu_feature_mask(), rt_feat::SSE2);
    }
    assert_eq!(active_cpu_feature_mask(), host);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
