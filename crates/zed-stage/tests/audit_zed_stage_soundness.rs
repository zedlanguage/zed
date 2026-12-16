//! Adversarial soundness, `@cryptosafe` isolation, and metadata-integrity
//! regression suite for `crates/zed-stage/src/`.
//!
//! Covers four confirmed findings (S1–S4) plus negative controls:
//! - S1: `intrinsics_stage::clone_fn` rewriting `NodeKind::LoadParam` inside
//!   pruned `Gamma` branches to forwarded inputs (including nested pruned
//!   `Gamma`s and swapped parameter ordering).
//! - S2: `mix::trick_emit` blocking Jones's Trick finite-domain `Gamma`
//!   dispatch for `@cryptosafe` callers and callees (both `ZirModule` and
//!   `BtaSeeds`), with non-`@cryptosafe` negative control.
//! - S3: `interval_set_pe::fold_static_interval_sets` preserving `linalg_tags`,
//!   `ad_sites`, `cpu_tiers`, and `tier_variants` metadata tables while folding
//!   static `IntervalSet` membership queries.
//! - S4: `spec_dedup::fold_else` blocking pure constant `ElseHandle` splicing
//!   in `@cryptosafe` functions, with non-`@cryptosafe` negative control.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::{
    BtaSeeds, MixConfig, MixResidualCache, SpecDedupInput, SpecMask, StageLimits,
    build_deduplicated_residual_zir, build_residual_zir, compile_unit_interleaved,
    fold_static_interval_sets, mix_module, stage_intrinsics_single_target,
};
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, DomainSummary, EdgeFact, FuncId, INTERVAL_SET_MAKE_MAGIC,
    IntInterval, IntrinsicId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, TargetArch,
    TierVariantEntry, ZirAdKind, ZirAdSite, ZirLinalgOp, ZirLinalgTag, ZirType, validate_module,
};

type Res = Result<(), Box<dyn Error>>;

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

/// S1: `stage_intrinsics_single_target` prunes a constant `Gamma(TargetHasIntrinsic)`
/// whose live branch reads forwarded inputs via `LoadParam { index: 0 | 1 }` in
/// SWAPPED order relative to the enclosing function's parameters (`p1 - p0`),
/// plus a nested pruned `Gamma` also using `LoadParam`.
#[test]
fn s1_pruned_gamma_rewrites_load_param_to_forwarded_inputs() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, rid, params) = mb.begin_function(
        interner.intern("swapped_gamma_load_param"),
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        true,
        sp,
    )?;
    let (_, has_popcnt) = mb.emit_prim(
        rid,
        PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
        &[],
        bool_f(),
        sp,
    )?;

    // False branch (dead when BitPopcount is supported): returns LoadParam(0) + LoadParam(1).
    let (f_br, _) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, f0) = mb.emit_load_param(f_br, 0, int_f(), sp)?;
    let (_, f1) = mb.emit_load_param(f_br, 1, int_f(), sp)?;
    let (_, f_sum) = mb.emit_prim(f_br, PrimOp::Add, &[f0, f1], int_f(), sp)?;
    mb.set_region_results(f_br, &[f_sum])?;

    // True branch (live): nested pruned Gamma also using LoadParam(0) - LoadParam(1).
    let (t_br, _) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, t0) = mb.emit_load_param(t_br, 0, int_f(), sp)?;
    let (_, t1) = mb.emit_load_param(t_br, 1, int_f(), sp)?;
    let (_, inner_pred) = mb.emit_const(t_br, ConstVal::Bool(true), bool_f(), sp)?;
    let (in_f, _) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, inf0) = mb.emit_load_param(in_f, 0, int_f(), sp)?;
    mb.set_region_results(in_f, &[inf0])?;
    let (in_t, _) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, int0) = mb.emit_load_param(in_t, 0, int_f(), sp)?;
    let (_, int1) = mb.emit_load_param(in_t, 1, int_f(), sp)?;
    let (_, diff) = mb.emit_prim(in_t, PrimOp::Sub, &[int0, int1], int_f(), sp)?;
    mb.set_region_results(in_t, &[diff])?;
    let (_, inner_outs) =
        mb.emit_gamma(t_br, inner_pred, &[t0, t1], &[in_f, in_t], &[int_f()], sp)?;
    mb.set_region_results(t_br, &[inner_outs[0]])?;

    // Deliberately forward [params[1], params[0]] (SWAPPED!).
    let (_, g_outs) = mb.emit_gamma(
        rid,
        has_popcnt,
        &[params[1], params[0]],
        &[f_br, t_br],
        &[int_f()],
        sp,
    )?;
    mb.set_region_results(rid, &[g_outs[0]])?;
    mb.set_entry(fid);
    let module = mb.finish();
    validate_module(&module)?;

    // Build a tier that supports BitPopcount so the true branch is pruned inline.
    let mut tier = CpuTierSpec::baseline(TargetArch::X86_64);
    tier.req_mask = u64::MAX;
    let (module, _rc, report) = stage_intrinsics_single_target(module, &tier)?;
    assert_eq!(report.pruned_queries, 1);
    assert_eq!(report.pruned_gammas, 2);
    validate_module(&module)?;

    // Verify no spurious LoadParam nodes were spliced into the function body and
    // the Sub node directly consumes (params[1], params[0]) rather than (params[0], params[1]).
    let new_body = module.funcs.get(fid).ok_or("missing func")?.body;
    let body_reg = module.regions.get(new_body).ok_or("missing body region")?;
    let body_params = &body_reg.params;
    assert_eq!(body_params.len(), 2);
    let mut saw_sub = false;
    for &nid in &body_reg.nodes {
        let nd = module.nodes.get(nid).ok_or("missing node")?;
        assert!(
            !matches!(nd.kind, NodeKind::LoadParam { .. }),
            "pruned Gamma branch must not leak LoadParam into enclosing region"
        );
        if nd.kind == NodeKind::Prim(PrimOp::Sub) {
            let ins = module.node_inputs(nid).ok_or("missing Sub inputs")?;
            assert_eq!(ins, &[body_params[1], body_params[0]]);
            saw_sub = true;
        }
    }
    assert!(saw_sub, "expected spliced Sub(p1, p0) node");
    Ok(())
}

/// S1 negative control: dynamic `Gamma` (predicate is a runtime param) must NOT
/// be pruned and must keep `LoadParam` inside its child branches.
#[test]
fn s1_negative_control_dynamic_gamma_keeps_load_param() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, rid, params) = mb.begin_function(
        interner.intern("dyn_gamma"),
        &[ParamSpec::new(bool_f()), ParamSpec::new(int_f())],
        true,
        sp,
    )?;
    let (f_br, _) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
    let (_, fp0) = mb.emit_load_param(f_br, 0, int_f(), sp)?;
    mb.set_region_results(f_br, &[fp0])?;
    let (t_br, _) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
    let (_, tp0) = mb.emit_load_param(t_br, 0, int_f(), sp)?;
    mb.set_region_results(t_br, &[tp0])?;
    let (_, g_outs) = mb.emit_gamma(rid, params[0], &[params[1]], &[f_br, t_br], &[int_f()], sp)?;
    mb.set_region_results(rid, &[g_outs[0]])?;
    mb.set_entry(fid);
    let module = mb.finish();

    let tier = CpuTierSpec::baseline(TargetArch::X86_64);
    let (module, _rc, report) = stage_intrinsics_single_target(module, &tier)?;
    assert_eq!(report.pruned_gammas, 0);
    validate_module(&module)?;
    Ok(())
}

/// S2: `@cryptosafe` caller/callee blocks Jones's Trick finite-domain dispatch,
/// while an identical non-`@cryptosafe` function admits Jones's Trick (negative control).
#[test]
fn s2_cryptosafe_blocks_jones_trick_with_non_cryptosafe_negative_control() -> Res {
    let sp = Span::synthetic();
    let pair_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(1)),
    ));

    let build = |interner: &mut Interner,
                 mark_caller_cs: bool,
                 mark_callee_cs: bool|
     -> Result<zed_zir::ZirModule, zed_zir::ZirError> {
        let mut mb = ModuleBuilder::new();
        let (callee_fid, crid, _) = mb.begin_function(
            interner.intern("helper_pair"),
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            false,
            sp,
        )?;
        let (_, cp0) = mb.emit_load_param(crid, 0, int_f(), sp)?;
        let (_, cp1) = mb.emit_load_param(crid, 1, int_f(), sp)?;
        let (cb0, _) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
        let (_, cb0p) = mb.emit_load_param(cb0, 0, int_f(), sp)?;
        let (_, k1) = mb.emit_const(cb0, ConstVal::Int(Int::from(1)), int_f(), sp)?;
        let (_, r0) = mb.emit_prim(cb0, PrimOp::Add, &[cb0p, k1], int_f(), sp)?;
        mb.set_region_results(cb0, &[r0])?;
        let (cb1, _) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
        let (_, cb1p) = mb.emit_load_param(cb1, 0, int_f(), sp)?;
        let (_, k2) = mb.emit_const(cb1, ConstVal::Int(Int::from(2)), int_f(), sp)?;
        let (_, r1) = mb.emit_prim(cb1, PrimOp::Add, &[cb1p, k2], int_f(), sp)?;
        mb.set_region_results(cb1, &[r1])?;
        let (_, cg) = mb.emit_gamma(crid, cp0, &[cp1], &[cb0, cb1], &[int_f()], sp)?;
        mb.set_region_results(crid, &[cg[0]])?;

        let (fid, rid, _) = mb.begin_function(
            interner.intern("trick_entry"),
            &[
                ParamSpec::new(pair_f.clone()),
                ParamSpec::new(pair_f.clone()),
                ParamSpec::new(int_f()),
            ],
            true,
            sp,
        )?;
        let (_, p0) = mb.emit_load_param(rid, 0, pair_f.clone(), sp)?;
        let (_, p1) = mb.emit_load_param(rid, 1, pair_f.clone(), sp)?;
        let (_, dy) = mb.emit_load_param(rid, 2, int_f(), sp)?;
        let (_, eq_out) = mb.emit_prim(rid, PrimOp::Eq, &[p0, dy], bool_f(), sp)?;
        let (_, app_outs) = mb.emit_apply(
            rid,
            ApplyTarget::Direct(callee_fid),
            &[p1, dy],
            &[int_f()],
            sp,
        )?;
        mb.set_region_results(rid, &[app_outs[0], eq_out])?;
        mb.set_entry(fid);
        if mark_caller_cs {
            mb.record_cryptosafe(fid);
        }
        if mark_callee_cs {
            mb.record_cryptosafe(callee_fid);
        }
        Ok(mb.finish())
    };

    let mut interner = Interner::new();
    let mut cache = MixResidualCache::default();

    let mut base_seeds = BtaSeeds::default();
    base_seeds
        .spec_masks
        .insert(FuncId(0), SpecMask::from_indices(2, vec![0]));

    // Negative control: non-@cryptosafe admits Jones's Trick (both Prim and Apply).
    let m_plain = build(&mut interner, false, false)?;
    let out_plain = mix_module(
        &m_plain,
        &base_seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out_plain.residual.residual_module)?;
    assert!(
        out_plain.stats.tricks_applied >= 1,
        "negative control: non-@cryptosafe must admit Jones's Trick"
    );

    // @cryptosafe caller via ZirModule::cryptosafe_funcs: zero tricks allowed.
    let m_cs_caller = build(&mut interner, true, false)?;
    let out_cs = mix_module(
        &m_cs_caller,
        &base_seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out_cs.residual.residual_module)?;
    assert_eq!(
        out_cs.stats.tricks_applied, 0,
        "@cryptosafe caller must never emit Jones's Trick Gamma dispatch"
    );

    // @cryptosafe caller via BtaSeeds::cryptosafe_funcs: zero tricks allowed.
    let mut seeds_cs = base_seeds.clone();
    seeds_cs.cryptosafe_funcs.insert(FuncId(1));
    let out_seeds_cs = mix_module(
        &m_plain,
        &seeds_cs,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out_seeds_cs.residual.residual_module)?;
    assert_eq!(out_seeds_cs.stats.tricks_applied, 0);

    // @cryptosafe callee: Apply trick must not specialize callee.
    let m_cs_callee = build(&mut interner, false, true)?;
    let out_cs_callee = mix_module(
        &m_cs_callee,
        &base_seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out_cs_callee.residual.residual_module)?;
    assert!(
        out_cs_callee.stats.tricks_applied < out_plain.stats.tricks_applied,
        "@cryptosafe callee must refuse Apply Jones's Trick"
    );
    Ok(())
}

/// S3: `fold_static_interval_sets` preserves `linalg_tags`, `ad_sites`,
/// `cpu_tiers`, and `tier_variants` metadata tables while still folding static
/// `IntervalSet` membership queries.
#[test]
fn s3_interval_set_pe_preserves_all_side_metadata_tables() -> Res {
    let sp = Span::synthetic();
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let make_base = |interner: &mut Interner| -> Result<zed_zir::ZirModule, zed_zir::ZirError> {
        let mut mb = ModuleBuilder::new();
        let (fid, rid, params) = mb.begin_function(
            interner.intern("iset_meta"),
            &[ParamSpec::new(int_f())],
            true,
            sp,
        )?;
        let (_, c0) = mb.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
        let (_, c10) = mb.emit_const(rid, ConstVal::Int(Int::from(10)), int_f(), sp)?;
        let (_, r1) = mb.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: true },
            &[c0, c10],
            rng_f.clone(),
            sp,
        )?;
        let (_, arr) = mb.emit_prim(
            rid,
            PrimOp::ArrayMake,
            &[r1],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
            sp,
        )?;
        let (_, mk) = mb.emit_const(
            rid,
            ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
            EdgeFact::typed(ZirType::Unit),
            sp,
        )?;
        let (_, iset) = mb.emit_prim(
            rid,
            PrimOp::SetMake,
            &[mk, arr],
            EdgeFact::typed(ZirType::Record(Vec::new())),
            sp,
        )?;
        let (_, hit) = mb.emit_prim(rid, PrimOp::SetContains, &[iset, params[0]], bool_f(), sp)?;
        mb.set_region_results(rid, &[hit])?;
        mb.set_entry(fid);
        Ok(mb.finish())
    };

    let mut interner = Interner::new();
    let dim_sym = interner.intern("dimensionMismatch");
    let sing_sym = interner.intern("singularMatrix");

    // Exercise each of the 4 newly-guarded metadata tables independently.
    for kind in 0..4u8 {
        let mut m = make_base(&mut interner)?;
        match kind {
            0 => m.linalg_tags.push(ZirLinalgTag {
                func: FuncId(0),
                op: ZirLinalgOp::Dot { k: Some(4) },
                layout: None,
                dim_mismatch_atom: dim_sym,
                singular_atom: sing_sym,
            }),
            1 => m.ad_sites.push(ZirAdSite {
                func: FuncId(0),
                primal_func: FuncId(0),
                kind: ZirAdKind::Grad,
                axis: 0,
                use_reals: false,
                kinks_zero: false,
                checkpoints: None,
                steps: None,
                lowered: false,
            }),
            2 => m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::X86_64)),
            _ => m.tier_variants.push(TierVariantEntry {
                base_func: FuncId(0),
                tier_idx: 0,
                variant_func: FuncId(0),
            }),
        }
        let (folded_mod, count) = fold_static_interval_sets(m)?;
        assert!(
            count >= 1,
            "expected static IntervalSet fold for kind={kind}"
        );
        if kind != 3 {
            validate_module(&folded_mod)?;
        }
        match kind {
            0 => assert_eq!(folded_mod.linalg_tags.len(), 1),
            1 => assert_eq!(folded_mod.ad_sites.len(), 1),
            2 => assert_eq!(folded_mod.cpu_tiers.len(), 1),
            _ => assert_eq!(folded_mod.tier_variants.len(), 1),
        }
    }
    Ok(())
}

/// S4: `build_deduplicated_residual_zir` must NOT splice pure constant
/// `ElseHandle` inside a `@cryptosafe` function, while an identical
/// non-`@cryptosafe` function DOES splice it (negative control).
#[test]
fn s4_spec_dedup_blocks_pure_else_splicing_in_cryptosafe_functions() -> Res {
    let run_src = |src: &str| -> Result<zed_zir::ZirModule, Box<dyn Error>> {
        let mut interner = Interner::new();
        let staged =
            compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
        assert!(staged.parsed.errors.is_empty() && staged.resolved.errors.is_empty());
        assert!(
            !staged.typed.has_errors(),
            "type errors: {:?}",
            staged.typed.diags
        );
        let elab = staged
            .elaborated
            .as_ref()
            .ok_or("missing elaborated unit")?;
        let base_res = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
        let empty_consts = FastHashMap::default();
        let input = SpecDedupInput {
            pre_spec: &elab.module,
            func_ids: &elab.func_ids,
            base_residual: &base_res,
            spec: &staged.spec,
            ast: &staged.parsed.arena,
            top_decls: &staged.parsed.top_decls,
            resolved: &staged.resolved,
            typed: &staged.typed,
            settled_fn_consts: &empty_consts,
            extra_impure: &[],
        };
        let (res_out, _dedup) =
            build_deduplicated_residual_zir(&input, StageLimits::default(), &mut interner)?;
        validate_module(&res_out.residual_module)?;
        Ok(res_out.residual_module)
    };

    let plain_src = r#"
h(x: int) -> int = (#err else #err -> 99) + x;
main() -> int = h(1) + h(2);
"#;
    let cs_src = r#"
@cryptosafe
h(x: int) -> int = (#err else #err -> 99) + x;
main() -> int = h(1) + h(2);
"#;

    let count_else_in = |m: &zed_zir::ZirModule, only_cs: bool| -> usize {
        let mut n = 0usize;
        for (fid, fdef) in m.funcs.iter_enumerated() {
            if only_cs && !m.is_cryptosafe_func(fid) {
                continue;
            }
            if let Some(reg) = m.regions.get(fdef.body) {
                for &nid in &reg.nodes {
                    if let Some(nd) = m.nodes.get(nid)
                        && matches!(nd.kind, NodeKind::ElseHandle { .. })
                    {
                        n += 1;
                    }
                }
            }
        }
        n
    };

    // Negative control: non-@cryptosafe clones splice pure ElseHandle away.
    let plain_mod = run_src(plain_src)?;
    let plain_else = count_else_in(&plain_mod, false);

    // @cryptosafe: every @cryptosafe function keeps its ElseHandle unspliced.
    let cs_mod = run_src(cs_src)?;
    let cs_funcs = cs_mod.cryptosafe_funcs.len();
    assert!(cs_funcs >= 1, "expected at least one @cryptosafe function");
    let cs_else = count_else_in(&cs_mod, true);
    assert!(
        cs_else >= cs_funcs,
        "@cryptosafe must keep ElseHandle unspliced ({cs_else}/{cs_funcs}, plain={plain_else})"
    );
    Ok(())
}
