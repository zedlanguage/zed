//! Wave O1-B integration tests and negative controls:
//! - Safe elimination of the whole-module `unsupported_table()` optimizer bypass
//!   for `ddg_ranks`, `dag_schedules`, `intrinsics`, `cpu_tiers`, `tier_variants`,
//!   and mixed `@cryptosafe` modules.
//! - Verifier compaction (`zed-verify`) 6-table preservation & remapping parity.
//! - Per-function `@cryptosafe` skip guards in `zed-opt` (`laws` + `fuse`).
//! - 4-way differential parity (`< 1 MB` stripped AOT ELF) and fail-closed
//!   negative controls rejecting tampered side-table hashes.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_driver::middle_end::{MiddleEndLevel, unsupported_table};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_cpu_tiers, compile_source_with_mode, parse_cpu_tiers_flag,
    verify_differential_with_mode, verify_multi_tier_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{PipelineOptConfig, optimize_module};
use zed_span::Span;
use zed_verify::{CombinedReplayContext, Grade, verify_combined_cert};
use zed_zir::{
    ConstVal, CpuTierSpec, DdgEdgeRank, EdgeFact, FuncId, IntrinsicId, IntrinsicTag, ModuleBuilder,
    NodeKind, ParamSpec, PrimOp, RegionKind, TargetArch, TierVariantEntry, ValueDdgRank,
    VersionRank, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("zed-r10-wave-o1-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn func_node_kinds(m: &ZirModule, fid: FuncId) -> Vec<NodeKind> {
    let Some(func) = m.funcs.get(fid) else {
        return Vec::new();
    };
    let Some(reg) = m.regions.get(func.body) else {
        return Vec::new();
    };
    reg.nodes
        .iter()
        .filter_map(|&nid| m.nodes.get(nid).map(|n| n.kind))
        .collect()
}

/// Builds a two-function ZIR module:
/// - `f0` (`secret_fn`): `@cryptosafe`, computes `((x + 0) * 1) + 0`
/// - `f1` (`pub_fn`): public, computes `((x + 0) * 1) + 0`
///
/// Also populates `intrinsics`, `cpu_tiers`, `tier_variants`, and `ddg_ranks`.
fn emit_const_gamma_body(
    b: &mut ModuleBuilder,
    region: zed_zir::RegionId,
    x: zed_zir::ValueId,
    sp: Span,
) -> Result<(), Box<dyn Error>> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, cond) = b.emit_const(region, ConstVal::Bool(true), bool_f, sp)?;
    let (r_else, p_else) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = b.emit_const(r_else, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)?;
    let (_, add1) = b.emit_prim(r_else, PrimOp::Add, &[p_else[0], c1], int_f.clone(), sp)?;
    b.set_region_results(r_else, &[add1])?;
    let (r_then, p_then) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, c2) = b.emit_const(r_then, ConstVal::Int(Int::from(2_i64)), int_f.clone(), sp)?;
    let (_, add2) = b.emit_prim(r_then, PrimOp::Add, &[p_then[0], c2], int_f.clone(), sp)?;
    b.set_region_results(r_then, &[add2])?;
    let (_, g_outs) = b.emit_gamma(region, cond, &[x], &[r_else, r_then], &[int_f], sp)?;
    b.set_region_results(region, &[g_outs[0]])?;
    Ok(())
}

fn build_mixed_side_table_module() -> Result<(ZirModule, Interner, FuncId, FuncId), Box<dyn Error>>
{
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    let (f_sec, r_sec, ps_sec) = b.begin_function(
        interner.intern("secret_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    emit_const_gamma_body(&mut b, r_sec, ps_sec[0], sp)?;

    let (f_pub, r_pub, ps_pub) = b.begin_function(
        interner.intern("pub_fn"),
        &[ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    b.set_entry(f_pub);
    emit_const_gamma_body(&mut b, r_pub, ps_pub[0], sp)?;

    b.record_cryptosafe(f_sec);
    let mut m = b.finish();
    m.intrinsics.push(IntrinsicTag {
        func: f_pub,
        id: IntrinsicId::BitPopcount,
    });
    m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::X86_64));
    m.tier_variants.push(TierVariantEntry {
        base_func: f_pub,
        tier_idx: 0,
        variant_func: f_pub,
    });
    m.ddg_ranks.push(ValueDdgRank::new(
        ps_pub[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    validate_module(&m)?;
    Ok((m, interner, f_sec, f_pub))
}

#[test]
fn wave_o1_intrinsics_ddg_ranks_and_cpu_tiers_run_full_opt_with_proved_audit_and_4way_parity()
-> TestRes {
    let src = r#"
hot_pop(x: i64) -> int = @equivalent if target::has_intrinsic("bit.popcount") {
    (popcount(x) + 0) * 1 + 2
} else {
    (popcount(x) + 0) * 1 + 2
};

main() -> (int, int) = (hot_pop(255), hot_pop(4095));
"#;
    let tiers = parse_cpu_tiers_flag("baseline,v3,v4")?;
    let compiled =
        compile_source_with_cpu_tiers("wave_o1_mt.zed", src, &tiers, CompileConfig::default())?;
    assert!(!compiled.unit.has_errors());
    let me = compiled
        .unit
        .middle_end
        .ok_or("missing middle_end report")?;
    assert!(
        me.applied,
        "middle-end must run on intrinsics/cpu_tiers module"
    );
    assert_eq!(me.skipped, None, "must not skip via unsupported_table");
    assert!(
        me.law_rewrites > 0,
        "expected algebraic law rewrites to fire"
    );
    assert!(me.cert_steps > 0, "expected verified cert steps");
    assert_eq!(me.tier_vector_plans, 3);

    let dir = temp_dir("mt_4way")?;
    let oracle = verify_multi_tier_differential("wave_o1_mt.zed", src, &tiers, &dir)?;
    assert_eq!(oracle.kernel_canonical, oracle.pre_pe_jit_canonical);
    assert_eq!(oracle.kernel_canonical, oracle.post_pe_jit_canonical);
    assert_eq!(oracle.kernel_canonical, oracle.aot_canonical);
    assert!(oracle.aot_elf_bytes < MAX_STANDALONE_AOT_BYTES);
    for tr in &oracle.tier_results {
        assert_eq!(tr.jit_canonical, oracle.kernel_canonical);
        assert_eq!(tr.aot_canonical, oracle.kernel_canonical);
        assert_eq!(tr.jit_live_objects, 0);
    }
    Ok(())
}

#[test]
fn wave_o1_mixed_cryptosafe_optimizes_public_and_leaves_secret_untouched() -> TestRes {
    let (m, interner, f_sec, f_pub) = build_mixed_side_table_module()?;
    // Mixed module (1 @cryptosafe, 1 public) is NOT bypassed.
    assert_eq!(unsupported_table(&m), None);

    // All-@cryptosafe module still takes the zero-alloc cryptosafe fast-path.
    let mut all_cs = m.clone();
    all_cs.cryptosafe_funcs.push(f_pub);
    assert_eq!(unsupported_table(&all_cs), Some("cryptosafe_funcs"));

    let sec_before = func_node_kinds(&m, f_sec);
    let pub_before = func_node_kinds(&m, f_pub);

    let out = optimize_module(&m, &interner, &PipelineOptConfig::release())?;
    validate_module(&out.module)?;
    let ctx = CombinedReplayContext::strict();
    let audit = verify_combined_cert(&m, &out.module, &out.cert, &interner, &ctx)?;
    assert_eq!(audit.grade, Grade::Proved);
    assert!(
        out.law_stats.rewrites_applied >= 1,
        "expected pub_fn algebraic identities to rewrite, got {}",
        out.law_stats.rewrites_applied
    );

    // Side tables survived compaction identically.
    assert_eq!(out.module.intrinsics, m.intrinsics);
    assert_eq!(out.module.cryptosafe_funcs, m.cryptosafe_funcs);
    assert_eq!(out.module.cpu_tiers, m.cpu_tiers);
    assert_eq!(out.module.tier_variants, m.tier_variants);
    assert_eq!(out.module.ddg_ranks.len(), m.ddg_ranks.len());

    // Public function was shrunk; @cryptosafe function is bit-for-bit untouched.
    let sec_after = func_node_kinds(&out.module, f_sec);
    let pub_after = func_node_kinds(&out.module, f_pub);
    assert_eq!(
        sec_after, sec_before,
        "@cryptosafe function must not be rewritten"
    );
    assert!(
        pub_after != pub_before,
        "public sibling must be optimized ({} -> {})",
        pub_before.len(),
        pub_after.len()
    );

    // End-to-end mixed @cryptosafe + public Zed source with 4-way < 1 MB ELF parity.
    let src = r#"
@cryptosafe
secret_fn(x: int) -> int = if true then x + 7 else x + 9;

pub_fn(x: int) -> int = if true then x + 7 else x + 9;

main() -> (int, int) = (secret_fn(10), pub_fn(10));
"#;
    let unit = compile_source_with_mode(
        "mixed_cs.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let rep = unit.middle_end.ok_or("missing middle_end report")?;
    assert!(rep.applied && rep.skipped.is_none());
    assert!(rep.law_rewrites > 0);

    let diff = verify_differential_with_mode(
        "mixed_cs.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(diff.kernel_canonical, "tuple:(int:17,int:17)");
    assert_eq!(diff.aot_canonical, "tuple:(int:17,int:17)");
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn wave_o1_negative_control_verify_rejects_tampered_side_table_hashes() -> TestRes {
    let (m, interner, _f_sec, f_pub) = build_mixed_side_table_module()?;
    let out = optimize_module(&m, &interner, &PipelineOptConfig::release())?;
    let ctx = CombinedReplayContext::strict();
    let ok = verify_combined_cert(&m, &out.module, &out.cert, &interner, &ctx)?;
    assert_eq!(ok.grade, Grade::Proved);

    // 1. Tamper `intrinsics`
    let mut t_intr = out.module.clone();
    t_intr.intrinsics.clear();
    assert!(verify_combined_cert(&m, &t_intr, &out.cert, &interner, &ctx).is_err());

    // 2. Tamper `cryptosafe_funcs`
    let mut t_cs = out.module.clone();
    t_cs.cryptosafe_funcs.push(f_pub);
    assert!(verify_combined_cert(&m, &t_cs, &out.cert, &interner, &ctx).is_err());

    // 3. Tamper `cpu_tiers`
    let mut t_tier = out.module.clone();
    t_tier.cpu_tiers.clear();
    assert!(verify_combined_cert(&m, &t_tier, &out.cert, &interner, &ctx).is_err());

    // 4. Tamper `tier_variants`
    let mut t_tv = out.module.clone();
    t_tv.tier_variants.clear();
    assert!(verify_combined_cert(&m, &t_tv, &out.cert, &interner, &ctx).is_err());

    // 5. Tamper `ddg_ranks`
    let mut t_ddg = out.module.clone();
    t_ddg.ddg_ranks.clear();
    assert!(verify_combined_cert(&m, &t_ddg, &out.cert, &interner, &ctx).is_err());

    Ok(())
}
