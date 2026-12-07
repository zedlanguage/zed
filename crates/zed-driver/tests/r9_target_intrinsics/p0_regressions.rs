//! Regression suite covering target-aware intrinsic lowering, fallback
//! retention, per-tier ISA isolation, fail-closed target queries, cryptosafe
//! dispatch gating, software `fma` accuracy, and tier-cloner side-tables.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::E_TARGET_QUERY_REQUIRES_EQUIVALENT;
use zed_codegen::{
    AtomTable, EmitKind, FuelLimits, FuelSccPlan, InspectConfig, JitConfig, JitModule, OptLevel,
    inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, RunConfig, compile_source,
    compile_source_with_cpu_tiers, emit_aot_object, inspect_elf64, inspect_source_with_cpu_tiers,
    parse_cpu_tiers_flag, run_jit, verify_differential, verify_multi_tier_differential,
};
use zed_intern::Interner;
use zed_rt::{CpuFeatureOverride, DEFAULT_STACK_LIMIT, RtContext, Word};
use zed_span::Span;
use zed_stage::{stage_intrinsics_multi_tier, stage_intrinsics_single_target};
use zed_zir::{
    ConstVal, CpuTierSpec, EdgeFact, IntrinsicId, ModuleBuilder, PrimOp, TargetArch,
    TierVariantEntry, ZirType, cpu_feat, plan_module_rc, validate_module,
};

use super::temp_dir;

type TestRes = Result<(), Box<dyn Error>>;

/// Boxed `SsaVal::Word` (`BigInt` + `@fuel` atom bubbling) must guard
/// `wt == tag::INT` / `tag::F64` and branch to pure-Zed fallback with 4-way
/// parity and zero RC leaks (`live_objects() == 0`).
#[test]
fn p0_1_bigint_popcount_and_fuel_atom_bubbling_4way_parity() -> TestRes {
    let bigint_src = r#"
big_pop(n: int) -> int = popcount(n);
main() -> (int, int) = (big_pop(18446744073709551616), big_pop(255));
"#;
    let rep = verify_differential("p0_1_bigint", bigint_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, "tuple:(int:0,int:8)");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let v3 = vec![CpuTierSpec::from_name("v3", TargetArch::X86_64)?];
    let dir = temp_dir("p0_1_bigint_v3")?;
    let mrep = verify_multi_tier_differential("p0_1_v3.zed", bigint_src, &v3, &dir)?;
    assert_eq!(mrep.kernel_canonical, "tuple:(int:0,int:8)");
    assert_eq!(mrep.post_pe_jit_canonical, "tuple:(int:0,int:8)");
    assert_eq!(mrep.aot_canonical, "tuple:(int:0,int:8)");

    let fuel_src = r#"
@fuel(2)
spin(n: int) -> int | #fuelExhausted = if n <= 0 { 1 } else { spin(n - 1) };
use_pop(n: int) -> int | #fuelExhausted = popcount(spin(n));
use_fma(n: int) -> f64 | #fuelExhausted = fma(
    if spin(n) > 0 { 1.0 } else { 2.0 },
    if spin(n) > 0 { 2.0 } else { 3.0 },
    3.0,
);
main() -> (int | #fuelExhausted, f64 | #fuelExhausted, f64 | #fuelExhausted) = (
    use_pop(10),
    use_fma(10),
    use_fma(1),
);
"#;
    let frep = verify_differential("p0_1_fuel", fuel_src, &OracleConfig::default())?;
    assert_eq!(frep.kernel_canonical, frep.jit_pre_pe_canonical);
    assert_eq!(frep.kernel_canonical, frep.jit_post_pe_canonical);
    assert_eq!(frep.kernel_canonical, frep.aot_canonical);
    assert!(
        frep.kernel_canonical.starts_with("tuple:(atom:")
            && frep.kernel_canonical.contains(",atom:"),
        "expected bubbled #fuelExhausted atoms, got {}",
        frep.kernel_canonical
    );

    let compiled =
        compile_source_with_cpu_tiers("p0_1_f.zed", fuel_src, &v3, CompileConfig::default())?;
    let fast_cfg = RunConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        use_residual: true,
        ..RunConfig::default()
    };
    let fast_out = run_jit(&compiled.unit, &fast_cfg, None)?;
    assert_eq!(fast_out.canonical, frep.kernel_canonical);
    Ok(())
}

/// First-class `@intrinsic` values (`local f = popcount; f(255)` and
/// `[1, 3, 7].map(popcount)`) and non-host-supported ISA downgrades retain
/// intact pure-Zed fallback bodies (never returning silent `0`/`0.0`).
#[test]
fn p0_2_first_class_intrinsic_values_and_isa_downgrade_fallback() -> TestRes {
    let fc_src = r#"
apply_pop(x: int) -> int = {
    local f = popcount;
    f(x)
};
map_pop() = [1, 3, 7].map(popcount);
main() = (apply_pop(255), map_pop());
"#;
    let rep = verify_differential("p0_2_fc", fc_src, &OracleConfig::default())?;
    assert!(rep.kernel_canonical.starts_with("tuple:(int:8,"));
    assert!(rep.kernel_canonical.contains("int:1"));
    assert!(rep.kernel_canonical.contains("int:2"));
    assert!(rep.kernel_canonical.contains("int:3"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let v3 = vec![CpuTierSpec::from_name("v3", TargetArch::X86_64)?];
    let dir = temp_dir("p0_2_fc_v3")?;
    let mrep = verify_multi_tier_differential("p0_2_fc.zed", fc_src, &v3, &dir)?;
    assert_eq!(mrep.post_pe_jit_canonical, rep.kernel_canonical);
    assert_eq!(mrep.aot_canonical, rep.kernel_canonical);

    // Non-host-supported tier downgrade simulation: stage for `v3`, then
    // compile under baseline-only `SSE2` (lacking POPCNT & FMA) -> pure-Zed
    // fallback MUST stay intact and return exact `(8, 10)` instead of `0`/`0.0`.
    let down_src = r#"
call_pop(x: i64) -> int = popcount(x);
call_fma(a: f64, b: f64, c: f64) -> f64 = fma(a, b, c);
main() -> (int, f64) = (call_pop(255), call_fma(2.0, 3.0, 4.0));
"#;
    let mut staged_v3 =
        compile_source_with_cpu_tiers("p0_2_down.zed", down_src, &v3, CompileConfig::default())?;
    let base = CpuTierSpec::baseline(TargetArch::X86_64);
    let res_mut = staged_v3
        .unit
        .staged
        .residual
        .as_mut()
        .ok_or("missing residual")?;
    res_mut.residual_module.cpu_tiers = vec![base];
    let down_out = run_jit(&staged_v3.unit, &RunConfig::default(), None)?;
    assert_eq!(
        down_out.canonical,
        format!("tuple:(int:8,f64:0x{:016x})", 10.0_f64.to_bits())
    );
    Ok(())
}

/// Library module with no entry and no exports retains omittable intrinsics safely.
#[test]
fn p0_2b_empty_root_omittable_intrinsic_library_module() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (f_sq, r_sq, ps) = mb.begin_function(
        interner.intern("priv_sqrt"),
        &[zed_zir::ParamSpec::new(EdgeFact::typed(ZirType::F64))],
        false,
        sp,
    )?;
    mb.set_region_results(r_sq, &[ps[0]])?;
    mb.record_intrinsic(f_sq, IntrinsicId::MathSqrt);
    let mut lib_mod = mb.finish();
    lib_mod.cpu_tiers = vec![CpuTierSpec::baseline(TargetArch::X86_64)];
    let lib_rc = plan_module_rc(&lib_mod)?;
    let lib_atoms = AtomTable::from_interner(&mut interner);
    let inspected = inspect_module_codegen(
        &lib_mod,
        &lib_rc,
        lib_atoms,
        Some(&interner),
        InspectConfig::default(),
    )?;
    assert_eq!(inspected.len(), 1);
    Ok(())
}

/// Multi-target `--cpu-tiers baseline,v3` compiles `fn__tier0`,
/// dispatchers, `main`, and tier-invariant functions strictly with baseline
/// `tiers[0]` ISA (ZERO AVX/FMA/POPCNT/BMI/SSE4.1 instructions), while
/// `fn__tier1` compiles with `v3` ISA (`popcnt` / `vfmadd*`).
#[test]
fn p0_3_multi_tier_baseline_v3_vcode_isa_isolation() -> TestRes {
    let src = r#"
tier_inv_mul(a: f64, b: f64, c: f64) -> f64 = a * b + c;
tier_inv_sqrt(x: f64) -> f64 = sqrt(x);
dispatch_pop(x: i64) -> int = popcount(x);
dispatch_fma(a: f64, b: f64, c: f64) -> f64 = fma(a, b, c);
main() -> (int, f64, f64, f64) = {
    local inc = (z: int) -> z + 1;
    (inc(dispatch_pop(255)), dispatch_fma(2.0, 3.0, 4.0), tier_inv_mul(2.0, 3.0, 4.0), tier_inv_sqrt(9.0))
};
"#;
    let tiers = parse_cpu_tiers_flag("baseline,v3")?;
    let icfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::VCode,
    };
    let items = inspect_source_with_cpu_tiers("p0_3_iso.zed", src, &tiers, None, &icfg)?;
    let forbidden = [
        "popcnt", "vfmadd", "fmadd", "vaddsd", "vmulsd", "vmov", "lzcnt", "tzcnt", "andn",
        "roundsd", "shlx", "shrx",
    ];
    for base_name in [
        "dispatch_pop__tier0",
        "dispatch_pop",
        "dispatch_fma__tier0",
        "dispatch_fma",
        "tier_inv_mul",
        "tier_inv_sqrt",
        "main",
    ] {
        let vc = items
            .iter()
            .find(|f| f.name == base_name)
            .and_then(|f| f.vcode.as_deref())
            .ok_or_else(|| format!("missing vcode for `{base_name}`"))?;
        for bad in forbidden {
            assert!(
                !vc.contains(bad),
                "baseline/shared fn `{base_name}` emitted non-baseline `{bad}`:\n{vc}"
            );
        }
    }
    let pop1 = items
        .iter()
        .find(|f| f.name == "dispatch_pop__tier1")
        .and_then(|f| f.vcode.as_deref())
        .ok_or("missing dispatch_pop__tier1 vcode")?;
    assert!(pop1.contains("popcnt"), "missing popcnt in tier1:\n{pop1}");
    let fma1 = items
        .iter()
        .find(|f| f.name == "dispatch_fma__tier1")
        .and_then(|f| f.vcode.as_deref())
        .ok_or("missing dispatch_fma__tier1 vcode")?;
    assert!(fma1.contains("fmadd"), "missing fmadd in tier1:\n{fma1}");
    Ok(())
}

/// Fail-closed `E_TARGET_QUERY_REQUIRES_EQUIVALENT` across ALL AST
/// containers (`loop`, `for`, `Map` display, `with`, `StringInterp`, `Range`,
/// `Struct` default) and non-boolean call-arg leak (`@equivalent if helper(...)`),
/// plus positive stacked `@equivalent @pure` unwrapping.
#[test]
fn p0_4_fail_closed_target_query_all_containers_and_helper_call() -> TestRes {
    let bad_cases = [
        (
            "loop_body",
            "main() -> int = loop { initial x = if target::has_intrinsic(\"bit.popcount\") { 1 } else { 0 }; while false; x' = x; return x; };\n",
        ),
        (
            "for_body",
            "main() = for x in [1, 2] { target::has_intrinsic(\"bit.popcount\") };\n",
        ),
        (
            "map_display",
            "main() = { 1 -> target::has_intrinsic(\"bit.popcount\") };\n",
        ),
        (
            "struct_with",
            "struct Flag { on: bool }\nmain() -> Flag = Flag(on: false) with { on = target::has_intrinsic(\"bit.popcount\") };\n",
        ),
        (
            "helper_call_leak",
            "id_b(b: bool) -> bool = b;\nmain() -> int = @equivalent if id_b(target::has_intrinsic(\"bit.popcount\")) { 1 } else { 1 };\n",
        ),
        (
            "string_interp",
            "main() -> Utf8String = \"q=${target::has_intrinsic(\"bit.popcount\")}\";\n",
        ),
        (
            "range_bound",
            "main() = for i in 0..<(if target::has_intrinsic(\"bit.popcount\") { 1 } else { 2 }) { i };\n",
        ),
        (
            "struct_default",
            "struct S { flag: bool = target::has_intrinsic(\"bit.popcount\") }\nmain() -> int = 0;\n",
        ),
        (
            "set_display",
            "main() = { target::has_intrinsic(\"bit.popcount\") };\n",
        ),
        (
            "indexed_def_decl",
            "a[i in 0..<2] = if target::has_intrinsic(\"bit.popcount\") { i } else { 0 };\nmain() -> int = 0;\n",
        ),
        (
            "index_in_equiv_cond",
            "main() -> int = @equivalent if [true][if target::has_intrinsic(\"bit.popcount\") { 0 } else { 0 }] { 1 } else { 1 };\n",
        ),
        (
            "param_default_and_method",
            "f(b: bool = target::has_intrinsic(\"bit.popcount\")) -> bool = b;\nmain() -> int = 0;\n",
        ),
    ];
    for (tag, src) in bad_cases {
        let u = compile_source(tag, src, CompileConfig::default())?;
        assert!(
            u.diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == E_TARGET_QUERY_REQUIRES_EQUIVALENT),
            "[{tag}] expected E_TARGET_QUERY_REQUIRES_EQUIVALENT, got: {:?}",
            u.diagnostics.as_slice()
        );
    }
    let stacked = "main() -> int = @equivalent @pure if target::has_intrinsic(\"bit.popcount\") { 1 } else { 1 };\n";
    let ok = compile_source("stacked_equiv.zed", stacked, CompileConfig::default())?;
    assert!(
        !ok.has_errors(),
        "stacked @equivalent @pure should pass: {}",
        ok.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    Ok(())
}

fn emit_const_int_fn(
    mb: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    val: i64,
    exported: bool,
) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let (fid, reg, _) = mb.begin_function(interner.intern(name), &[], exported, sp)?;
    let (_, c) = mb.emit_const(
        reg,
        ConstVal::Int(val.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mb.set_region_results(reg, &[c])?;
    Ok(fid)
}

/// `@cryptosafe` multi-tier dispatch requires runtime `cpu_feat::DIT_DOIT`
/// to select accelerated tiers and falls back to baseline `tier0` without it.
#[test]
fn p0_5_cryptosafe_multitier_dispatch_requires_runtime_dit_doit() -> TestRes {
    assert!(!CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::X86_V3).ct_dit_active);
    assert!(
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::X86_V3 | cpu_feat::DIT_DOIT)
            .ct_dit_active
    );

    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let base = emit_const_int_fn(&mut mb, &mut interner, "cs_probe", 0, true)?;
    let t0 = emit_const_int_fn(&mut mb, &mut interner, "cs_probe__tier0", 100, false)?;
    let t1 = emit_const_int_fn(&mut mb, &mut interner, "cs_probe__tier1", 200, false)?;
    mb.set_entry(base);
    mb.record_cryptosafe(base);
    let mut module = mb.finish();
    module.cpu_tiers = vec![
        CpuTierSpec::baseline(TargetArch::X86_64),
        CpuTierSpec::from_name("v3", TargetArch::X86_64)?,
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::X86_V3),
    ];
    module.tier_variants = vec![
        TierVariantEntry {
            base_func: base,
            tier_idx: 0,
            variant_func: t0,
        },
        TierVariantEntry {
            base_func: base,
            tier_idx: 1,
            variant_func: t1,
        },
        TierVariantEntry {
            base_func: base,
            tier_idx: 2,
            variant_func: t1,
        },
    ];
    let rc = plan_module_rc(&module)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    {
        let _g = CpuFeatureOverride::scoped(cpu_feat::X86_V3);
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        assert_eq!(jit.call_entry(&mut rt)?, Word::int(100));
    }
    {
        let _g = CpuFeatureOverride::scoped(cpu_feat::X86_V3 | cpu_feat::DIT_DOIT);
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        assert_eq!(jit.call_entry(&mut rt)?, Word::int(200));
    }
    Ok(())
}

/// Pure-Zed `fma` matches hardware `vfmadd213sd` (`f64::mul_add`)
/// bit-for-bit across extreme exponents (`1e305`, `1e-305`), subnormals,
/// exact cancellation, and exact half-ULP ties (4-way differential parity).
#[test]
fn p0_6_fma_extreme_exponents_subnormal_and_half_ulp_tie_4way_parity() -> TestRes {
    let e1 = 1.0e305_f64.mul_add(1.0e-100, 1.0);
    let e2 = 1.0e-305_f64.mul_add(1.0e100, 1.0);
    let t_a = 1.0_f64 + f64::from_bits(0x3cb0_0000_0000_0000); // 1 + 2^-52
    let t_b = f64::from_bits(0x3ca0_0000_0000_0000); // 2^-53
    let e3 = t_a.mul_add(t_b, 1.0); // 1 + 2^-53 + 2^-105 -> strictly > half-ULP tie -> 1 + 2^-52
    let e4 = 1.0e-200_f64.mul_add(1.0e-115, 1.0e-315); // subnormal result
    let e5 = 3.0_f64.mul_add(4.0, -12.0); // exact cancellation -> +0.0

    let src = format!(
        r#"
main() -> (f64, f64, f64, f64, f64) = (
    fma(1.0e305, 1.0e-100, 1.0),
    fma(1.0e-305, 1.0e100, 1.0),
    fma({t_a:?}, {t_b:?}, 1.0),
    fma(1.0e-200, 1.0e-115, 1.0e-315),
    fma(3.0, 4.0, -12.0),
);
"#
    );
    let rep = verify_differential("p0_6_fma", &src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let dir = temp_dir("p0_6_fma_tiers")?;
    let tiers = parse_cpu_tiers_flag("baseline,v3")?;
    let mrep = verify_multi_tier_differential("p0_6_fma.zed", &src, &tiers, &dir)?;
    assert_eq!(mrep.kernel_canonical, rep.kernel_canonical);
    assert_eq!(mrep.post_pe_jit_canonical, rep.kernel_canonical);
    assert_eq!(mrep.aot_canonical, rep.kernel_canonical);
    for tr in &mrep.tier_results {
        assert_eq!(tr.jit_canonical, rep.kernel_canonical);
        assert_eq!(tr.aot_canonical, rep.kernel_canonical);
    }

    let expected = format!(
        "tuple:(f64:0x{:016x},f64:0x{:016x},f64:0x{:016x},f64:0x{:016x},f64:0x{:016x})",
        e1.to_bits(),
        e2.to_bits(),
        e3.to_bits(),
        e4.to_bits(),
        e5.to_bits()
    );
    assert_eq!(rep.kernel_canonical, expected);
    assert_ne!(e3.to_bits(), 1.0_f64.to_bits());
    Ok(())
}

/// Tier cloner preserves `NodeRemapInfo` side-tables for tier-sensitive
/// wrappers using `.map`/`.where` across `--cpu-tiers`, and refuses to fold
/// `And`/`Or` when the unknown operand is not statically `ZirType::Bool`.
#[test]
fn p0_7_tier_cloner_preserves_remaps_and_sound_bool_folding() -> TestRes {
    let src = r#"
tier_map_where(xs: Map(int, int), y: i64) -> Map(int, int) = @equivalent if target::has_intrinsic("bit.popcount") {
    xs.where(v -> v > 0).map(v -> v + popcount(y))
} else {
    xs.where(v -> v > 0).map(v -> v + popcount(y))
};
main() -> Map(int, int) = tier_map_where(Map((1, -2), (2, 1), (3, 3), (4, 5)), 15);
"#;
    let tiers = parse_cpu_tiers_flag("baseline,v3")?;
    let compiled =
        compile_source_with_cpu_tiers("p0_7_rm.zed", src, &tiers, CompileConfig::default())?;
    assert!(
        !compiled.unit.has_errors(),
        "{}",
        compiled
            .unit
            .render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res_mod = &compiled
        .unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing residual")?
        .residual_module;
    validate_module(res_mod)?;
    assert!(
        res_mod.remaps.len() >= 2,
        "expected cloned NodeRemapInfo entries across tier variants, got {}",
        res_mod.remaps.len()
    );
    let dir = temp_dir("p0_7_rm")?;
    let mrep = verify_multi_tier_differential("p0_7_rm.zed", src, &tiers, &dir)?;
    assert_eq!(mrep.kernel_canonical, mrep.post_pe_jit_canonical);
    assert_eq!(mrep.kernel_canonical, mrep.aot_canonical);
    assert!(mrep.kernel_canonical.contains("int:5"));
    assert!(mrep.kernel_canonical.contains("int:7"));
    assert!(mrep.kernel_canonical.contains("int:9"));

    // Soundness check: `false && unknown_edge` MUST NOT fold to `false` when
    // the unknown operand has `ZirType::Unknown` (could be a failure atom).
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (f0, r0, params) = mb.begin_function(
        interner.intern("keep_and"),
        &[zed_zir::ParamSpec::new(EdgeFact::unknown())],
        true,
        sp,
    )?;
    let (_, qv) = mb.emit_prim(
        r0,
        PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
        &[],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, av) = mb.emit_prim(r0, PrimOp::And, &[qv, params[0]], EdgeFact::unknown(), sp)?;
    mb.set_region_results(r0, &[av])?;
    mb.set_entry(f0);
    let (shaken, _, _) =
        stage_intrinsics_single_target(mb.finish(), &CpuTierSpec::baseline(TargetArch::X86_64))?;
    let has_and = shaken
        .nodes
        .iter_enumerated()
        .any(|(_, n)| n.kind == zed_zir::NodeKind::Prim(PrimOp::And));
    assert!(has_and, "And with Unknown operand MUST NOT be folded away");
    let _ = stage_intrinsics_multi_tier(shaken, &tiers, &mut interner)?;
    Ok(())
}

/// Composing `res.tree_shake_stats` across intrinsic staging keeps `@fuel(n)`
/// and `@export("c")` mapped to the exact shifted `FuncId`s when a dead-arm
/// `local` helper defined before them is pruned.
#[test]
fn r2_p0_1_dead_branch_helper_before_fuel_and_export_c_4way_parity() -> TestRes {
    let src = r#"
local slow(x: i64) -> int = if x == 255 { 8 } else { 0 };
@fuel(2)
spin(n: int) -> int | #fuelExhausted = if n <= 0 { 1 } else { spin(n - 1) };
@export("c")
keep_api(x: i64) -> i64 = x;
main() -> (int, int | #fuelExhausted) = (
    @equivalent if target::has_intrinsic("bit.popcount") { popcount(255) } else { slow(255) },
    spin(10),
);
"#;
    let rep = verify_differential("r2_p0_1_fuel_exp", src, &OracleConfig::default())?;
    assert!(
        rep.kernel_canonical.starts_with("tuple:(int:8,atom:"),
        "expected spin(10) to exhaust fuel, got {}",
        rep.kernel_canonical
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let unit = compile_source("r2_p0_1_exp.zed", src, CompileConfig::default())?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let keep_fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("keep_api"))
        .map(|(fid, _)| fid)
        .ok_or("keep_api pruned from residual")?;
    let obj = emit_aot_object(&unit, &BuildConfig::new("/tmp/r2_p0_1_obj"))?;
    let elf = inspect_elf64(&obj.bytes)?;
    let want_entry = format!("zed_entry_{}", keep_fid.0);
    assert!(
        elf.defined.iter().any(|s| s.name == want_entry),
        "expected @export(\"c\") symbol `{want_entry}` in AOT object"
    );

    let dir = temp_dir("r2_p0_1_mt")?;
    let tiers = parse_cpu_tiers_flag("baseline,v3")?;
    let mrep = verify_multi_tier_differential("r2_p0_1_mt.zed", src, &tiers, &dir)?;
    assert_eq!(mrep.kernel_canonical, rep.kernel_canonical);
    assert_eq!(mrep.post_pe_jit_canonical, rep.kernel_canonical);
    assert_eq!(mrep.aot_canonical, rep.kernel_canonical);
    for tr in &mrep.tier_results {
        assert_eq!(tr.jit_canonical, rep.kernel_canonical);
        assert_eq!(tr.aot_canonical, rep.kernel_canonical);
        assert_eq!(tr.jit_live_objects, 0);
    }
    Ok(())
}

/// `@fuel(n)` on tier-sensitive recursive `popcount`/`fma` functions under
/// `--cpu-tiers baseline,v3` shares the SCC fuel counter through the fueled
/// tier dispatcher, compiles `fn__tier1` workers with `v3` ISA, and passes
/// 4-way differential parity with `live_objects() == 0`.
#[test]
fn r2_p0_2_fueled_tier_sensitive_recursive_popcount_and_fma_multitier_4way() -> TestRes {
    let src = r#"
@fuel(2)
spin_pop(n: i64) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { popcount(n) + spin_pop(n - 1) };
@fuel(2)
spin_fma(n: i64, x: f64) -> f64 | #fuelExhausted =
    if n <= 0 { x } else { spin_fma(n - 1, fma(x, 2.0, 1.0)) };
main() -> (int | #fuelExhausted, int | #fuelExhausted, f64 | #fuelExhausted, f64 | #fuelExhausted) = (
    spin_pop(10),
    spin_pop(1),
    spin_fma(10, 1.0),
    spin_fma(1, 1.0),
);
"#;
    let dir = temp_dir("r2_p0_2_fuel_mt")?;
    let tiers = parse_cpu_tiers_flag("baseline,v3")?;
    let mrep = verify_multi_tier_differential("r2_p0_2_mt.zed", src, &tiers, &dir)?;
    assert_eq!(mrep.kernel_canonical, mrep.pre_pe_jit_canonical);
    assert_eq!(mrep.kernel_canonical, mrep.post_pe_jit_canonical);
    assert_eq!(mrep.kernel_canonical, mrep.aot_canonical);
    assert!(
        mrep.kernel_canonical.starts_with("tuple:(atom:")
            && mrep.kernel_canonical.contains(",int:1,atom:")
            && mrep
                .kernel_canonical
                .contains(&format!("f64:0x{:016x}", 3.0_f64.to_bits())),
        "unexpected fueled multi-tier result: {}",
        mrep.kernel_canonical
    );
    for tr in &mrep.tier_results {
        assert_eq!(tr.jit_canonical, mrep.kernel_canonical);
        assert_eq!(tr.aot_canonical, mrep.kernel_canonical);
        assert_eq!(tr.jit_live_objects, 0);
    }

    // Exercise `FuelSccPlan::build` (non-override path) directly with `tier_variants`.
    let compiled =
        compile_source_with_cpu_tiers("r2_p0_2_scc.zed", src, &tiers, CompileConfig::default())?;
    let res_mod = &compiled.unit.residual().ok_or("res")?.residual_module;
    let base_fid = res_mod
        .tier_variants
        .first()
        .ok_or("missing tier_variants")?
        .base_func;
    let plan = FuelSccPlan::build(res_mod, &FuelLimits::new().with_limit(base_fid, 2));
    for tv in &res_mod.tier_variants {
        if tv.base_func == base_fid {
            assert_eq!(plan.effective_limit(tv.variant_func), Some(2));
            assert_eq!(plan.scc_id_of(tv.variant_func), plan.scc_id_of(base_fid));
        }
    }
    Ok(())
}

/// Restituted multi-tier functions (`§2.4.1`) retain fallback `@intrinsic`
/// callees in `mctx.funcs`, set `active_func_id`, compile restituted workers
/// with per-tier ISA, and pass 4-way differential parity with `live_objects() == 0`.
#[test]
fn r2_p0_3_restituted_multitier_function_with_omittable_intrinsic_4way() -> TestRes {
    let src = r#"
pop_or_empty(xs: [int], k: i64) -> int | #empty = @equivalent if target::has_intrinsic("bit.popcount") {
    if xs.len() == 0 { #empty } else { popcount(k) + (xs[0] else #outOfBounds -> 0) }
} else {
    if xs.len() == 0 { #empty } else { (if k == 255 { 8 } else { 0 }) + (xs[0] else #outOfBounds -> 0) }
};
@fuel(4)
fueled_pop_or_empty(xs: [int], k: i64) -> int | #empty | #fuelExhausted =
    @equivalent if target::has_intrinsic("bit.popcount") {
        if xs.len() == 0 { #empty } else { popcount(k) + (xs[0] else #outOfBounds -> 0) }
    } else {
        if xs.len() == 0 { #empty } else { (if k == 255 { 8 } else { 0 }) + (xs[0] else #outOfBounds -> 0) }
    };
main() -> (int, int, int, int) = {
    local xs = [10, 20];
    local empty: [int] = [];
    local a = pop_or_empty(xs, 255) else #empty -> xs.len();
    local b = pop_or_empty(empty, 255) else #empty -> empty.len();
    local c = fueled_pop_or_empty(xs, 255) else #empty -> xs.len() else #fuelExhausted -> -1;
    local d = fueled_pop_or_empty(empty, 255) else #empty -> empty.len() else #fuelExhausted -> -1;
    (a, b, c, d)
};
"#;
    let dir = temp_dir("r2_p0_3_rest_mt")?;
    let tiers = parse_cpu_tiers_flag("baseline,v3")?;
    let mrep = verify_multi_tier_differential("r2_p0_3_rest.zed", src, &tiers, &dir)?;
    assert_eq!(mrep.kernel_canonical, "tuple:(int:18,int:0,int:18,int:0)");
    assert_eq!(mrep.pre_pe_jit_canonical, mrep.kernel_canonical);
    assert_eq!(mrep.post_pe_jit_canonical, mrep.kernel_canonical);
    assert_eq!(mrep.aot_canonical, mrep.kernel_canonical);
    for tr in &mrep.tier_results {
        assert_eq!(tr.jit_canonical, mrep.kernel_canonical);
        assert_eq!(tr.aot_canonical, mrep.kernel_canonical);
        assert_eq!(tr.jit_live_objects, 0);
    }
    Ok(())
}
