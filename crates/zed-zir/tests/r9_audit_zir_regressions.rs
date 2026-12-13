//! Adversarial audit regression tests for `zed-zir` covering every confirmed
//! soundness, α-invariance, metadata-preservation, and complexity defect:
//! - Z1: α-invariant BLAKE3 digests across `intrinsics`, `cryptosafe_funcs`,
//!   `memoized_funcs`, `cpu_tiers` (including `TargetArch`), `tier_variants`,
//!   `foreign_imports` (interning-order independent atoms), `c_exports`, and
//!   non-colliding domain tags (`0xA7`/`0xA8`/`0xA9`/`0xAA`), plus fail-closed
//!   out-of-bounds `ad_sites` in `tree_shake_module`.
//! - Z2: `contify_module` zero duplicate `memoized_funcs` and `lower_trmc_module`
//!   complete metadata preservation (`intrinsics`, `cryptosafe`, `memoized`,
//!   `cpu_tiers`, `tier_variants`, `foreign_imports`, `c_exports`, `linalg_tags`,
//!   `ad_sites`).
//! - Z3: `eval_theta_plan_ref` ring-buffer `VecDeque` & indexed break triggers,
//!   `detect_trmc_candidates` cryptosafe mask, and `tangent_zir_type` deep
//!   nested union flattening/dedup.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, EdgeFact, FuncId, IntrinsicId, IntrinsicTag, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, TargetArch, ThetaBreakTrigger, ThetaCheckpointSlot,
    ThetaEvalInput, ThetaExitReason, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopKind,
    ThetaStopSpec, TierVariantEntry, TreeShakeRoots, ZirAdKind, ZirAdSite, ZirCExport, ZirFfiPrim,
    ZirForeignImport, ZirLinalgOp, ZirLinalgTag, ZirType, alpha_hash_module, contify_module,
    detect_trmc_candidates, eval_theta_plan_ref, lower_trmc_module, tangent_zir_type,
    tree_shake_module, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_const_func(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    val: i64,
    exported: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, body, _) = b.begin_function(interner.intern(name), &[], exported, sp)?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(val)), int_f, sp)?;
    b.set_region_results(body, &[c])?;
    Ok(fid)
}

#[test]
fn z1_alpha_hash_invariance_across_func_order_tree_shake_arch_and_ffi_atoms() -> TestRes {
    let sp = Span::synthetic();
    let mut i1 = Interner::new();
    let lost1 = i1.intern("lost");
    let sig1 = i1.intern("signal");
    let exit1 = i1.intern("exit");
    let none1 = i1.intern("none");

    // Module A: f0 = const(10), f1 = const(20), all metadata attached to f1.
    let mut ba = ModuleBuilder::new();
    let a0 = build_const_func(&mut ba, &mut i1, "alpha_a", 10, true)?;
    let a1 = build_const_func(&mut ba, &mut i1, "alpha_b", 20, true)?;
    ba.set_entry(a1);
    ba.record_intrinsic(a1, IntrinsicId::BitPopcount);
    ba.record_cryptosafe(a1);
    ba.record_memoized(a1);
    ba.record_foreign_import(ZirForeignImport {
        func: a1,
        library: "m".to_owned(),
        symbol: "sin".to_owned(),
        isolated: false,
        commutes_all: true,
        params: vec![ZirFfiPrim::F64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::F64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: lost1.0,
        signal_atom: sig1.0,
        exit_atom: exit1.0,
        none_atom: none1.0,
        ret_refinement: None,
    });
    ba.record_c_export(ZirCExport {
        func: a1,
        c_symbol: "c_fn".to_owned(),
        zed_name: "zed_fn".to_owned(),
        arena_mode: false,
    });
    let mut mod_a = ba.finish();
    mod_a
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::X86_64));
    mod_a.tier_variants.push(TierVariantEntry {
        base_func: a1,
        tier_idx: 0,
        variant_func: a0,
    });
    validate_module(&mod_a)?;

    // Module B: swapped FuncId allocation order (b0 = const(20), b1 = const(10))
    // AND completely different SymId interning order for FFI atoms!
    let mut i2 = Interner::new();
    let _pad1 = i2.intern("dummy_sym_a");
    let _pad2 = i2.intern("dummy_sym_b");
    let none2 = i2.intern("none");
    let exit2 = i2.intern("exit");
    let sig2 = i2.intern("signal");
    let lost2 = i2.intern("lost");
    assert_ne!(lost1, lost2);

    let mut bb = ModuleBuilder::new();
    let b0 = build_const_func(&mut bb, &mut i2, "renamed_b", 20, true)?;
    let b1 = build_const_func(&mut bb, &mut i2, "renamed_a", 10, true)?;
    bb.set_entry(b0);
    bb.record_intrinsic(b0, IntrinsicId::BitPopcount);
    bb.record_cryptosafe(b0);
    bb.record_memoized(b0);
    bb.record_foreign_import(ZirForeignImport {
        func: b0,
        library: "m".to_owned(),
        symbol: "sin".to_owned(),
        isolated: false,
        commutes_all: true,
        params: vec![ZirFfiPrim::F64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::F64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: lost2.0,
        signal_atom: sig2.0,
        exit_atom: exit2.0,
        none_atom: none2.0,
        ret_refinement: None,
    });
    bb.record_c_export(ZirCExport {
        func: b0,
        c_symbol: "c_fn".to_owned(),
        zed_name: "zed_fn".to_owned(),
        arena_mode: false,
    });
    let mut mod_b = bb.finish();
    mod_b
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::X86_64));
    mod_b.tier_variants.push(TierVariantEntry {
        base_func: b0,
        tier_idx: 0,
        variant_func: b1,
    });
    validate_module(&mod_b)?;

    // Swapped FuncIds and shifted FFI atom SymIds MUST produce identical alpha_hash_module!
    assert_eq!(
        alpha_hash_module(&mod_a, &i1)?,
        alpha_hash_module(&mod_b, &i2)?
    );

    // Tree-shaking a dead unexported f0 that shifts live f1 -> f0 must match a minimal module!
    let mut bd = ModuleBuilder::new();
    let _dead = build_const_func(&mut bd, &mut i1, "dead_fn", 999, false)?;
    let live = build_const_func(&mut bd, &mut i1, "live_fn", 42, true)?;
    bd.set_entry(live);
    bd.record_memoized(live);
    bd.record_cryptosafe(live);
    bd.record_intrinsic(live, IntrinsicId::BitClz);
    let mod_with_dead = bd.finish();
    let (shaken, stats) = tree_shake_module(&mod_with_dead, &TreeShakeRoots::EntryAndExported)?;
    assert_eq!(stats.funcs_removed, 1);

    let mut bm = ModuleBuilder::new();
    let only_live = build_const_func(&mut bm, &mut i1, "only_live", 42, true)?;
    bm.set_entry(only_live);
    bm.record_memoized(only_live);
    bm.record_cryptosafe(only_live);
    bm.record_intrinsic(only_live, IntrinsicId::BitClz);
    let mod_minimal = bm.finish();
    assert_eq!(
        alpha_hash_module(&shaken, &i1)?,
        alpha_hash_module(&mod_minimal, &i1)?
    );

    // Distinct `TargetArch` on CpuTierSpec with identical name/mask/width MUST change digest!
    let mut mod_x86 = mod_minimal.clone();
    mod_x86.cpu_tiers.push(CpuTierSpec {
        name: "custom".to_owned(),
        arch: TargetArch::X86_64,
        req_mask: 0,
        vector_width_bits: 128,
        ct_dit_active: true,
    });
    let mut mod_arm = mod_minimal.clone();
    mod_arm.cpu_tiers.push(CpuTierSpec {
        name: "custom".to_owned(),
        arch: TargetArch::Aarch64,
        req_mask: 0,
        vector_width_bits: 128,
        ct_dit_active: true,
    });
    assert_ne!(
        alpha_hash_module(&mod_x86, &i1)?,
        alpha_hash_module(&mod_arm, &i1)?
    );

    // Tree-shaking rejects out-of-bounds pending `ad_sites` fail-closed.
    let mut bad_ad = mod_minimal;
    bad_ad.ad_sites.push(ZirAdSite {
        func: FuncId(99),
        primal_func: FuncId(0),
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
    assert!(tree_shake_module(&bad_ad, &TreeShakeRoots::EntryAndExported).is_err());

    let mut bp = ModuleBuilder::new();
    let p0 = build_const_func(&mut bp, &mut i1, "p0", 1, true)?;
    bp.set_entry(p0);
    let _ = sp;
    let mut bad_ad_primal = bp.finish();
    bad_ad_primal.ad_sites.push(ZirAdSite {
        func: p0,
        primal_func: FuncId(77),
        kind: ZirAdKind::Vjp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
    assert!(tree_shake_module(&bad_ad_primal, &TreeShakeRoots::EntryAndExported).is_err());
    Ok(())
}

#[test]
fn z2_contify_does_not_duplicate_memoized_and_trmc_preserves_all_metadata() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));

    // 1. Contify a tail-called local lambda on a `@memoized` function: `memoized_funcs` MUST have len 1!
    let mut bc = ModuleBuilder::new();
    let (fid, body, ps) = bc.begin_function(
        interner.intern("memo_contify"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    bc.set_entry(fid);
    bc.record_memoized(fid);
    let (lam_body, lam_ps) =
        bc.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = bc.emit_const(lam_body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, sum) = bc.emit_prim(lam_body, PrimOp::Add, &[lam_ps[0], c1], int_f.clone(), sp)?;
    bc.set_region_results(lam_body, &[sum])?;
    let lam_fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, lam_val) = bc.emit_lambda(body, lam_body, 1, 1, &[], lam_fact, sp)?;
    let (_, call_outs) = bc.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lam_val, ps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bc.set_region_results(body, &call_outs)?;
    let mod_c = bc.finish();
    validate_module(&mod_c)?;

    let (contified, stats) = contify_module(&mod_c)?;
    assert!(stats.lambdas_contified >= 1);
    assert_eq!(
        contified.memoized_funcs,
        vec![fid],
        "contify_module must not duplicate memoized_funcs entries"
    );

    // 2. TRMC lowering preserves ALL side-table metadata (`intrinsics`, `cryptosafe`, `memoized`,
    //    `cpu_tiers`, `tier_variants`, `foreign_imports`, `c_exports`, `linalg_tags`, `ad_sites`).
    let mut bt = ModuleBuilder::new();
    let (f_trmc, r_trmc, p_trmc) = bt.begin_function(
        interner.intern("trmc_list"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, c0) = bt.emit_const(r_trmc, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, cond) = bt.emit_prim(r_trmc, PrimOp::Gt, &[p_trmc[0], c0], bool_f, sp)?;
    let (br0, _) = bt.create_region(RegionKind::GammaBranch, &[])?;
    let (_, b0_c) = bt.emit_const(br0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, base_tup) = bt.emit_prim(br0, PrimOp::TupleMake, &[b0_c, b0_c], tup_f.clone(), sp)?;
    bt.set_region_results(br0, &[base_tup])?;

    let (br1, _) = bt.create_region(RegionKind::GammaBranch, &[])?;
    let (_, one) = bt.emit_const(br1, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, dec) = bt.emit_prim(br1, PrimOp::Sub, &[p_trmc[0], one], int_f.clone(), sp)?;
    let (_, rec_out) = bt.emit_apply(
        br1,
        ApplyTarget::Direct(f_trmc),
        &[dec],
        std::slice::from_ref(&tup_f),
        sp,
    )?;
    let (_, cons) = bt.emit_prim(
        br1,
        PrimOp::TupleMake,
        &[p_trmc[0], rec_out[0]],
        tup_f.clone(),
        sp,
    )?;
    bt.set_region_results(br1, &[cons])?;
    let (_, g_outs) = bt.emit_gamma(
        r_trmc,
        cond,
        &[],
        &[br0, br1],
        std::slice::from_ref(&tup_f),
        sp,
    )?;
    bt.set_region_results(r_trmc, &g_outs)?;

    let f_aux = build_const_func(&mut bt, &mut interner, "aux_meta", 7, true)?;
    let f_var = build_const_func(&mut bt, &mut interner, "aux_tier", 7, false)?;
    bt.set_entry(f_trmc);
    bt.record_intrinsic(f_aux, IntrinsicId::BitPopcount);
    bt.record_cryptosafe(f_aux);
    bt.record_memoized(f_aux);
    bt.record_foreign_import(ZirForeignImport {
        func: f_aux,
        library: "m".to_owned(),
        symbol: "cos".to_owned(),
        isolated: false,
        commutes_all: true,
        params: vec![ZirFfiPrim::F64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::F64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    bt.record_c_export(ZirCExport {
        func: f_aux,
        c_symbol: "c_aux".to_owned(),
        zed_name: "aux_meta".to_owned(),
        arena_mode: false,
    });
    let dm = interner.intern("dimensionMismatch");
    let sg = interner.intern("singularMatrix");
    bt.record_linalg_tag(ZirLinalgTag {
        func: f_aux,
        op: ZirLinalgOp::Dot { k: Some(4) },
        layout: None,
        dim_mismatch_atom: dm,
        singular_atom: sg,
    });
    bt.record_ad_site(ZirAdSite {
        func: f_var,
        primal_func: f_aux,
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    let mut mod_t = bt.finish();
    mod_t
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::X86_64));
    mod_t.tier_variants.push(TierVariantEntry {
        base_func: f_aux,
        tier_idx: 0,
        variant_func: f_var,
    });
    validate_module(&mod_t)?;

    let cands = detect_trmc_candidates(&mod_t);
    assert_eq!(cands.len(), 1);
    assert_eq!(cands[0].func, f_trmc);

    let (lowered_mod, lowered_fns) = lower_trmc_module(&mod_t)?;
    assert_eq!(lowered_fns.len(), 1);
    assert_eq!(
        lowered_mod.intrinsics,
        vec![IntrinsicTag {
            func: f_aux,
            id: IntrinsicId::BitPopcount
        }]
    );
    assert_eq!(lowered_mod.cryptosafe_funcs, vec![f_aux]);
    assert_eq!(lowered_mod.memoized_funcs, vec![f_aux]);
    assert_eq!(lowered_mod.cpu_tiers.len(), 1);
    assert_eq!(lowered_mod.tier_variants.len(), 1);
    assert_eq!(lowered_mod.foreign_imports.len(), 1);
    assert_eq!(lowered_mod.c_exports.len(), 1);
    assert_eq!(lowered_mod.linalg_tags.len(), 1);
    assert_eq!(lowered_mod.ad_sites.len(), 1);
    Ok(())
}

#[test]
fn z3_theta_ring_eval_break_triggers_and_nested_union_tangent_collapse() -> TestRes {
    let interner = Interner::new();
    let plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 4,
            retention: ThetaRetentionSpec::FixedRing(4),
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        vec![ThetaStepLocalSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: Some(1),
            skippable: false,
            skipped_sentinel_atom: None,
            key_only: false,
            debug_name: None,
        }],
        vec![ThetaStopSpec {
            kind: ThetaStopKind::WhileBefore,
            is_presburger: true,
            can_bubble_atom: false,
            reads_primed: false,
        }],
        vec![ThetaCheckpointSlot {
            level: 1,
            break_count: 1,
            new_step_locals: vec![0],
            depends_on_levels: Vec::new(),
            reads_primed: false,
        }],
        ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        Some(4),
        ThetaKeyOnlySplit::default(),
        true,
        None,
        Span::synthetic(),
        &interner,
    );
    let mut input = ThetaEvalInput::for_plan(&plan, 20);
    input.break_triggers = vec![
        ThetaBreakTrigger { step: 50, level: 1 },
        ThetaBreakTrigger { step: 7, level: 1 },
    ];
    let res = eval_theta_plan_ref(&plan, &input)?;
    assert_eq!(res.exited_via, ThetaExitReason::BreakLevel(1));
    assert_eq!(res.steps_executed, 8);
    assert_eq!(res.retained_frames.len(), 4);
    assert_eq!(
        res.retained_frames
            .iter()
            .map(|f| f.step)
            .collect::<Vec<_>>(),
        vec![4, 5, 6, 7]
    );

    // Deeply nested union collapses iteratively and deduplicates cleanly.
    let nested = ZirType::Union(vec![
        ZirType::F64,
        ZirType::Union(vec![
            ZirType::F64,
            ZirType::Union(vec![ZirType::F32, ZirType::Int, ZirType::Int]),
        ]),
        ZirType::F32,
    ]);
    let tan = tangent_zir_type(&nested);
    assert_eq!(
        tan,
        ZirType::Union(vec![ZirType::F64, ZirType::F32, ZirType::Unit])
    );
    Ok(())
}
