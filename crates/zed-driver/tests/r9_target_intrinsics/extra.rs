//! Additional compound tier cloning, AST query-walk edge paths, and synthetic
//! boxed-word / RC-forwarding dispatcher tests for `R9-04b/target-intrinsics-rust`.

#![forbid(unsafe_code)]

use std::fs;

use zed_check::IntrinsicCheckConfig;
use zed_codegen::{AotConfig, JitConfig, JitModule, OptLevel, emit_module_object};
use zed_driver::{
    BuildConfig, CompileConfig, build_aot_with_cpu_tiers, compile_source_with_cpu_tiers,
    parse_cpu_tiers_flag, verify_multi_tier_differential,
};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_stage::{StageLimits, stage_intrinsics_multi_tier, stage_intrinsics_single_target};
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, EdgeFact, IntrinsicId, ModuleBuilder, ParamSpec,
    TargetArch, TierVariantEntry, ZirType, plan_module_rc,
};

use super::{TestRes, check_with_intrinsic_cfg, temp_dir};

#[test]
fn t7_compound_tier_cloning_and_cryptosafe_multitier() -> TestRes {
    let src = r#"
fallible_inc(n: int) -> int | #neg = if n < 0 { #neg } else { n + 1 };

@cryptosafe
cs_tier_pop(x: i64) -> int = @equivalent if target::has_intrinsic("bit.popcount") && target::has_intrinsic("bit.rotl") {
    popcount(x)
} else {
    popcount(x)
};

compound_tier(x: i64, n: int) -> int = @equivalent if (!target::has_intrinsic("crypto.aes_enc_round") && target::has_intrinsic("bit.popcount")) || target::has_intrinsic("math.fma") {
    local inc = (v: int) -> v + 1;
    local base = if n > 0 { inc(popcount(x)) } else { 0 };
    local st = loop {
        initial acc = base;
        initial i = 0;
        while i < 3;
        acc' = acc + 1;
        i' = i + 1;
    };
    local a = st.acc;
    fallible_inc(a) else #neg -> 0 else _ -> 1
} else {
    local inc = (v: int) -> v + 1;
    local base = if n > 0 { inc(popcount(x)) } else { 0 };
    local st = loop {
        initial acc = base;
        initial i = 0;
        while i < 3;
        acc' = acc + 1;
        i' = i + 1;
    };
    local a = st.acc;
    fallible_inc(a) else #neg -> 0 else _ -> 1
};

main() -> (int, int) = (cs_tier_pop(15), compound_tier(255, 2));
"#;
    let dir = temp_dir("compound_tier")?;
    let tiers = parse_cpu_tiers_flag("baseline,v3,crypto")?;
    let rep = verify_multi_tier_differential("compound.zed", src, &tiers, &dir)?;
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.stage_report.tier_variants_created >= 6);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn t7b_direct_interleaved_empty_tiers_and_rootless_stage() -> TestRes {
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module(FileId(0), "main() -> int = 1;\n", &mut interner);
    let prel = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
    let staged = zed_stage::compile_parsed_unit_interleaved(
        parsed,
        resolved,
        None,
        &mut interner,
        StageLimits::default(),
    )?;
    let elab_mod = staged.elaborated.ok_or("missing elab")?.module;
    let (_, _, empty_rep) = stage_intrinsics_multi_tier(elab_mod, &[], &mut interner)?;
    assert_eq!(empty_rep.tier_variants_created, 0);
    let empty_tiers_out = compile_source_with_cpu_tiers(
        "empty.zed",
        "main() -> int = 7;\n",
        &[],
        CompileConfig::default(),
    )?;
    assert_eq!(empty_tiers_out.tiers.len(), 1);
    let mut rmb = ModuleBuilder::new();
    let (_, rr, _) =
        rmb.begin_function(interner.intern("priv_only"), &[], false, Span::synthetic())?;
    let (_, rv) = rmb.emit_const(
        rr,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    rmb.set_region_results(rr, &[rv])?;
    let _ =
        stage_intrinsics_single_target(rmb.finish(), &CpuTierSpec::baseline(TargetArch::X86_64))?;
    Ok(())
}

#[test]
fn t8_query_walk_forms_direct_checks_and_cost_equiv() -> TestRes {
    let rich_src = r#"
@cost(#required);
type Pair = { a: int, b: int };
@cost(O(1))
@equivalent
wrap_eq(x: int) -> int {
    if (target::has_intrinsic("bit.popcount") && !target::has_intrinsic("math.fma")) || false { x } else { x }
}
@cost(O(1))
@equivalent
wrap_set(x: int) -> int = if target::intrinsics { x } else { x };
@cost(O(1))
@equivalent
wrap_size(x: int) -> int = if x < 10 { x } else { x };
@intrinsic("bit.popcount")
trusted_pop(x: i64) -> int = 0;
main() -> int = {
    local p = { a: 1, b: 2 };
    local m1 = @equivalent match target::has_intrinsic("bit.popcount") {
        true where target::has_intrinsic("math.fma") -> p.a,
        _ -> p.b
    };
    local m2 = @equivalent if target::has_intrinsic("bit.popcount") { 1 } else { 1 };
    local m3 = @equivalent match target::intrinsics { _ -> 1 };
    local m4 = @pure (m1 + m2 + m3);
    local m5 = match m4 { 1 where m4 > 0 -> p.a, _ -> p.b };
    local arr = [1, 2];
    local tup = (m5, arr.len());
    @equivalent
    local eq_d = if target::has_intrinsic("bit.popcount") { 1 } else { 1 };
    local r = (tup[0] + eq_d) else _ -> 0;
    return r;
};
"#;
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module(FileId(0), rich_src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse errs: {:?}", parsed.errors);
    let prel = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
    let typed = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(rich_src),
    );
    let cfg = IntrinsicCheckConfig {
        allow_intrinsic_decls: true,
        trusted_prelude_start: None,
    };
    let diags = zed_check::check_unit_intrinsics(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        cfg,
    );
    assert!(diags.is_empty(), "expected clean check, got {diags:?}");
    let _ = zed_check::cost_check::check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        zed_check::cost_check::CostCheckConfig::default(),
    );
    Ok(())
}

#[test]
fn t8b_malformed_intrinsics_direct_elab_and_driver_errors() -> TestRes {
    let trusted = IntrinsicCheckConfig {
        allow_intrinsic_decls: true,
        trusted_prelude_start: None,
    };
    for bad in [
        "@intrinsic()\nb0(x: int) -> int = x;\n",
        "@intrinsic(\"bit.popcount\")\ntype NotFn = int;\n",
        "main() -> int = @equivalent if target::has_intrinsic() { 1 } else { 1 };\n",
        "main() -> int = @equivalent if target::has_intrinsic(42) { 1 } else { 1 };\n",
        "main() -> int = if target::has_intrinsic(42) { 1 } else { 1 };\n",
    ] {
        let diags = check_with_intrinsic_cfg(bad, trusted)?;
        assert!(!diags.is_empty(), "expected error diagnostic for `{bad}`");
    }
    let bad_q = "main() -> int = @equivalent if target::has_intrinsic(42) { 1 } else { 1 };\n";
    let mut bi = Interner::new();
    let bp = zed_syntax::parse_module(FileId(0), bad_q, &mut bi);
    let bprel = zed_check::standard_prelude_with_collections(&mut bi);
    let br = zed_resolve::resolve_unit(&bp.arena, &bp.top_decls, &bi, &bprel);
    let bt = zed_check::check_unit(&bp.arena, &bp.top_decls, &br, &mut bi, Some(bad_q));
    assert!(zed_check::elab::lower_unit_to_zir(&bp.arena, &bp.top_decls, &br, &bt, &bi).is_err());
    assert!(
        zed_check::elab::lower_unit_to_kernel(&bp.arena, &bp.top_decls, &br, &bt, &bi).is_err()
    );
    let bad_src = "main() -> int = if target::has_intrinsic(\"bit.popcount\") { 1 } else { 0 };\n";
    let dir = temp_dir("err_paths")?;
    let tiers = parse_cpu_tiers_flag("baseline,v3")?;
    let comp_err =
        compile_source_with_cpu_tiers("err.zed", bad_src, &tiers, CompileConfig::default())?;
    assert!(comp_err.unit.has_errors() && comp_err.vector_plans.is_empty());
    assert!(
        build_aot_with_cpu_tiers("err.zed", bad_src, &tiers, &BuildConfig::new(dir.join("e")))
            .is_err()
    );
    assert!(verify_multi_tier_differential("err.zed", bad_src, &tiers, &dir).is_err());
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn t9a_dispatcher_dit_gate_and_rc_ownership_forwarding() -> TestRes {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let sp = Span::synthetic();
    let ps = [
        ParamSpec {
            name: None,
            fact: EdgeFact::typed(ZirType::Bytes),
        },
        ParamSpec {
            name: None,
            fact: EdgeFact::typed(ZirType::Bytes),
        },
        ParamSpec {
            name: None,
            fact: EdgeFact::typed(ZirType::Int),
        },
    ];
    let (base_f, base_r, bp) = mb.begin_function(interner.intern("f"), &ps, true, sp)?;
    mb.set_region_results(base_r, &[bp[1]])?;
    let (t0_f, t0_r, t0p) = mb.begin_function(interner.intern("f__t0"), &ps, false, sp)?;
    mb.set_region_results(t0_r, &[t0p[0]])?;
    let (t1_f, t1_r, t1p) = mb.begin_function(interner.intern("f__t1"), &ps, false, sp)?;
    mb.set_region_results(t1_r, &[t1p[0]])?;
    mb.set_entry(base_f);
    mb.record_cryptosafe(base_f);
    let mut dz = mb.finish();
    let mut t1 = CpuTierSpec::from_name("v3", TargetArch::X86_64)?;
    t1.ct_dit_active = false;
    dz.cpu_tiers = vec![
        CpuTierSpec::baseline(TargetArch::X86_64),
        t1,
        CpuTierSpec::from_name("v3", TargetArch::X86_64)?,
    ];
    dz.tier_variants = vec![
        TierVariantEntry {
            base_func: base_f,
            tier_idx: 0,
            variant_func: t0_f,
        },
        TierVariantEntry {
            base_func: base_f,
            tier_idx: 1,
            variant_func: t1_f,
        },
        TierVariantEntry {
            base_func: base_f,
            tier_idx: 2,
            variant_func: t1_f,
        },
        TierVariantEntry {
            base_func: base_f,
            tier_idx: 9,
            variant_func: t0_f,
        },
    ];
    let drc = plan_module_rc(&dz)?;
    let _ = JitModule::compile(
        &dz,
        &drc,
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let _ = emit_module_object(&dz, &drc, None, None, &AotConfig::default())?;
    Ok(())
}

#[test]
fn t9b_synthetic_boxed_word_bitwise_math_and_crypto_fallback() -> TestRes {
    let mut interner = Interner::new();
    let mut b2 = ModuleBuilder::new();
    let sp = Span::synthetic();
    let unk = [ParamSpec {
        name: None,
        fact: EdgeFact::unknown(),
    }];
    let (f_pop, r_pop, _) = b2.begin_function(interner.intern("pop"), &unk, false, sp)?;
    let (_, z0) = b2.emit_const(
        r_pop,
        ConstVal::Int(zed_num::Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b2.set_region_results(r_pop, &[z0])?;
    b2.record_intrinsic(f_pop, IntrinsicId::BitPopcount);
    let (f_abs, r_abs, _) = b2.begin_function(interner.intern("abs"), &unk, false, sp)?;
    let (_, z1) = b2.emit_const(
        r_abs,
        ConstVal::F64(zed_num::CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b2.set_region_results(r_abs, &[z1])?;
    b2.record_intrinsic(f_abs, IntrinsicId::MathAbs);
    let (f_aes, r_aes, _) = b2.begin_function(interner.intern("aes"), &unk, false, sp)?;
    let (_, z2) = b2.emit_const(
        r_aes,
        ConstVal::Bytes(Vec::new()),
        EdgeFact::typed(ZirType::Bytes),
        sp,
    )?;
    b2.set_region_results(r_aes, &[z2])?;
    b2.record_intrinsic(f_aes, IntrinsicId::CryptoAesEncRound);
    let (f_main, r_main, mp) = b2.begin_function(interner.intern("main"), &unk, true, sp)?;
    let _ = b2.emit_apply(
        r_main,
        ApplyTarget::Direct(f_pop),
        &[mp[0]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    let _ = b2.emit_apply(
        r_main,
        ApplyTarget::Direct(f_aes),
        &[mp[0]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    let (_, o2) = b2.emit_apply(
        r_main,
        ApplyTarget::Direct(f_abs),
        &[mp[0]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    b2.set_region_results(r_main, &[o2[0]])?;
    b2.set_entry(f_main);
    let mut bz = b2.finish();
    bz.cpu_tiers = vec![CpuTierSpec::from_name("v3", TargetArch::X86_64)?];
    let brc = plan_module_rc(&bz)?;
    let fast = JitConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        ..JitConfig::default()
    };
    let _ = JitModule::compile(&bz, &brc, fast)?;
    let aot = AotConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        ..AotConfig::default()
    };
    let _ = emit_module_object(&bz, &brc, None, None, &aot)?;
    Ok(())
}

/// T10: Public `intrinsics_driver` error and empty-tier fallback paths fail closed.
#[test]
fn t10_intrinsics_driver_error_and_fallback_paths() -> Result<(), Box<dyn std::error::Error>> {
    use std::path::Path;
    use zed_codegen::InspectConfig;
    use zed_driver::{
        BuildConfig, CompileConfig, build_aot_with_cpu_tiers, compile_source_with_cpu_tiers,
        inspect_file_with_cpu_tiers, verify_multi_tier_differential,
    };

    assert!(
        inspect_file_with_cpu_tiers(
            Path::new("/nonexistent/zed_missing_tier.zed"),
            &[],
            None,
            &InspectConfig::default(),
        )
        .is_err()
    );
    let err_out = compile_source_with_cpu_tiers(
        "err_empty_tiers.zed",
        "main() -> int = bogus;\n",
        &[],
        CompileConfig::default(),
    )?;
    assert!(err_out.unit.has_errors());
    assert!(err_out.vector_plans.is_empty());
    assert_eq!(err_out.tiers.len(), 1);

    let bad_cfg = BuildConfig::new("/dev/null/zed_no_dir/out");
    for (n, s) in [
        ("e1.zed", "main() -> int = bogus;\n"),
        ("e2.zed", "main() -> int = 1;\n"),
    ] {
        assert!(build_aot_with_cpu_tiers(n, s, &[], &bad_cfg).is_err());
    }
    for (n, s, p) in [
        ("e3.zed", "main() -> int = bogus;\n", "/tmp"),
        ("e4.zed", "foo() -> int = 1;\n", "/tmp"),
        (
            "e5.zed",
            "main() -> int = 1;\n",
            "/dev/null/zed_bad_work_dir",
        ),
    ] {
        assert!(verify_multi_tier_differential(n, s, &[], Path::new(p)).is_err());
    }
    let block_dir =
        std::env::temp_dir().join(format!("zed_r9_04b_block_{}_{}", std::process::id(), 42));
    std::fs::create_dir_all(block_dir.join("multi_tier_aot_bin"))?;
    let aot_block =
        verify_multi_tier_differential("e6.zed", "main() -> int = 1;\n", &[], &block_dir);
    let _ = std::fs::remove_dir_all(&block_dir);
    assert!(aot_block.is_err());

    let tiny = CompileConfig {
        stage_limits: zed_stage::StageLimits {
            work_limit: 1,
            mem_limit_bytes: 1,
        },
        use_prelude: false,
        ..CompileConfig::default()
    };
    assert!(
        compile_source_with_cpu_tiers(
            "e7.zed",
            "pick(m: int, x: int) -> int = if m > 0 { x + 1 } else { log <- Utf8String(x); x }; a(x: int) -> int = pick(1, x); main() -> int = a(9);\n",
            &[],
            tiny,
        )
        .is_err()
    );
    Ok(())
}

/// T11a: Direct C-ABI `zed_rt_cpu_features_mask`, `PrimOp::TargetHasIntrinsic` arity,
/// and binary/text ZIR codec roundtrips + fail-closed decode negative controls.
#[test]
fn t11a_abi_and_zir_codec_intrinsic_roundtrips() -> Result<(), Box<dyn std::error::Error>> {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        EdgeFact, IntrinsicId, ModuleBuilder, PrimArity, PrimOp, ZirType, decode_binary,
        decode_text, encode_binary, encode_text,
    };

    assert_eq!(
        zed_rt::abi::zed_rt_cpu_features_mask(),
        zed_rt::active_cpu_feature_mask()
    );
    assert_eq!(
        PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount).arity(),
        PrimArity::Exact(0)
    );

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (f0, r0, _) = mb.begin_function(interner.intern("q"), &[], true, sp)?;
    let (_, qv) = mb.emit_prim(
        r0,
        PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
        &[],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(r0, &[qv])?;
    mb.set_entry(f0);
    let m = mb.finish();

    let bin = encode_binary(&m, &interner)?;
    assert_eq!(
        decode_binary(&bin, &mut interner)?.nodes.len(),
        m.nodes.len()
    );
    let target = u32::from(IntrinsicId::BitPopcount.to_u16());
    let idx = (0..bin.len().saturating_sub(4))
        .find(|&i| {
            bin[i] == 90
                && u32::from_le_bytes([bin[i + 1], bin[i + 2], bin[i + 3], bin[i + 4]]) == target
        })
        .ok_or("missing tag 90 in encoded binary")?;
    assert!(decode_binary(&bin[..=idx], &mut interner).is_err());
    let mut bad_ovf = bin.clone();
    bad_ovf[idx + 1..idx + 5].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(decode_binary(&bad_ovf, &mut interner).is_err());
    let mut bad_unk = bin;
    bad_unk[idx + 1..idx + 5].copy_from_slice(&999u32.to_le_bytes());
    assert!(decode_binary(&bad_unk, &mut interner).is_err());

    let txt = encode_text(&m, &interner)?;
    assert!(txt.contains("target-has-intrinsic"));
    assert_eq!(decode_text(&txt, &mut interner)?.nodes.len(), m.nodes.len());
    let bad_txt = txt.replace("bit.popcount", "bogus.unknown");
    assert!(decode_text(&bad_txt, &mut interner).is_err());
    Ok(())
}

/// T11b: `tree_shake` OOB tier-variant fail-closed checks and `spec_dedup` / `residual`
/// metadata propagation for both `@intrinsic` and `@cryptosafe` functions.
#[test]
fn t11b_tree_shake_and_spec_dedup_intrinsic_edges() -> Result<(), Box<dyn std::error::Error>> {
    use zed_driver::{CompileConfig, DiagFormat, compile_source};
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, CpuTierSpec, EdgeFact, FuncId, ModuleBuilder, TargetArch, TierVariantEntry,
        TreeShakeRoots, ZirError, ZirType, tree_shake_module,
    };

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (f0, r0, _) = mb.begin_function(interner.intern("m"), &[], true, sp)?;
    let (_, c0) = mb.emit_const(r0, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    mb.set_region_results(r0, &[c0])?;
    mb.set_entry(f0);
    let mut m_bad_base = mb.finish();
    m_bad_base.cpu_tiers = vec![CpuTierSpec::baseline(TargetArch::X86_64)];
    let mut m_bad_var = m_bad_base.clone();
    m_bad_base.tier_variants.push(TierVariantEntry {
        base_func: FuncId(99),
        tier_idx: 0,
        variant_func: f0,
    });
    assert!(matches!(
        tree_shake_module(&m_bad_base, &TreeShakeRoots::EntryAndExported),
        Err(ZirError::FuncOutOfBounds {
            func: FuncId(99),
            ..
        })
    ));
    m_bad_var.tier_variants.push(TierVariantEntry {
        base_func: f0,
        tier_idx: 0,
        variant_func: FuncId(99),
    });
    assert!(matches!(
        tree_shake_module(&m_bad_var, &TreeShakeRoots::EntryAndExported),
        Err(ZirError::FuncOutOfBounds {
            func: FuncId(99),
            ..
        })
    ));

    let dedup_src = "\
@cryptosafe\n\
cs_pick(mode: int[0..=10], x: int[0..=100]) -> int[0..=100] =\n\
    if mode > 0 { x } else { 0 };\n\
pick(mode: int, x: int) -> int =\n\
    if mode > 0 { popcount(x) + 1 } else { log <- Utf8String(x); x * 10 };\n\
call_c1(x: int[0..=100]) -> int[0..=100] = cs_pick(1, x);\n\
call_c2(x: int[0..=100]) -> int[0..=100] = cs_pick(2, x);\n\
call_p1(x: int) -> int = pick(1, x);\n\
call_p2(x: int) -> int = pick(2, x);\n\
main() -> int = call_c1(7) + call_c2(7) + call_p1(7) + call_p2(7);\n";
    let compiled = compile_source("dedup_cs_intr.zed", dedup_src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let res_mod = &compiled
        .staged
        .residual
        .as_ref()
        .ok_or("missing residual")?
        .residual_module;
    assert!(!res_mod.intrinsics.is_empty());
    assert!(!res_mod.cryptosafe_funcs.is_empty());
    Ok(())
}
