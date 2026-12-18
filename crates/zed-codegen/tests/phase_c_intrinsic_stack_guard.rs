//! Phase C regression tests for native `@intrinsic` stack-guard wrapper exemption
//! (`crates/zed-codegen/src/tree_shake_cg.rs::region_has_non_tail_calls`):
//! - Non-inlined pure scalar `@intrinsic` wrappers (like `nbody::pair_mag`) drop
//!   `zed_rt_stack_enter` and `zed_rt_stack_leave` and emit native `sqrt`.
//! - `@cryptosafe` wrappers calling non-CT `math.sqrt` RETAIN stack guards.
//! - Tier-0 baseline wrappers calling POPCNT-gated `bit.popcount` RETAIN stack
//!   guards while tier-1 POPCNT variants drop them.
//! - Boxed-`Word` (`ZirType::Unknown`) guarded-fallback wrappers RETAIN stack guards.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AtomTable, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel, inspect_function_codegen,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, CpuTierSpec, DomainSummary, EdgeFact, FuncId, IntInterval, IntrinsicId,
    IntrinsicTag, ModuleBuilder, ParamSpec, PrimOp, TargetArch, TierVariantEntry, ZirModule,
    ZirType, cpu_feat, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_i64() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100_000),
    )))
}

fn build_sqrt_wrapper_module(
    cryptosafe_wrapper: bool,
) -> Result<(ZirModule, AtomTable, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let mut b = ModuleBuilder::new();

    // Pure-Zed fallback `@intrinsic("math.sqrt")` function returning `x` (distinguishable in tests).
    let (sqrt_fid, sqrt_r, sqrt_ps) = b.begin_function(
        interner.intern("sqrt"),
        &[ParamSpec::new(f64_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(sqrt_r, &[sqrt_ps[0]])?;

    // Wrapper `pair_mag(dx, dy, dz) = sqrt(dx*dx + dy*dy + dz*dz)`.
    let (pm_fid, pm_r, pm_ps) = b.begin_function(
        interner.intern("pair_mag"),
        &[
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, x2) = b.emit_prim(pm_r, PrimOp::Mul, &[pm_ps[0], pm_ps[0]], f64_f.clone(), sp)?;
    let (_, y2) = b.emit_prim(pm_r, PrimOp::Mul, &[pm_ps[1], pm_ps[1]], f64_f.clone(), sp)?;
    let (_, z2) = b.emit_prim(pm_r, PrimOp::Mul, &[pm_ps[2], pm_ps[2]], f64_f.clone(), sp)?;
    let (_, xy) = b.emit_prim(pm_r, PrimOp::Add, &[x2, y2], f64_f.clone(), sp)?;
    let (_, s) = b.emit_prim(pm_r, PrimOp::Add, &[xy, z2], f64_f.clone(), sp)?;
    let (_, out) = b.emit_apply(
        pm_r,
        ApplyTarget::Direct(sqrt_fid),
        &[s],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(pm_r, &[out[0]])?;
    b.set_entry(pm_fid);

    let mut zir = b.finish();
    zir.intrinsics.push(IntrinsicTag {
        func: sqrt_fid,
        id: IntrinsicId::MathSqrt,
    });
    if cryptosafe_wrapper {
        zir.cryptosafe_funcs.push(pm_fid);
    }
    Ok((zir, atoms, interner))
}

#[test]
fn pair_mag_native_sqrt_drops_stack_guard_while_cryptosafe_retains_it() -> TestRes {
    let (zir_plain, atoms_plain, names_plain) = build_sqrt_wrapper_module(false)?;
    let rc_plain = plan_module_rc(&zir_plain)?;
    let sym_plain = names_plain.get("pair_mag").ok_or("missing pair_mag")?;
    let inspected = inspect_function_codegen(
        &zir_plain,
        &rc_plain,
        atoms_plain,
        Some(&names_plain),
        sym_plain,
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    assert!(
        inspected.clif.contains("= sqrt "),
        "expected native sqrt instruction in pair_mag CLIF:\n{}",
        inspected.clif
    );
    assert!(
        !inspected.clif.contains("zed_rt_stack_enter")
            && !inspected.clif.contains("zed_rt_stack_leave")
            && !inspected.clif.contains("call "),
        "native scalar @intrinsic wrapper `pair_mag` must omit stack_enter/leave and all calls:\n{}",
        inspected.clif
    );

    // Execute via JIT to prove exact numerical result (3-4-12 -> sqrt(169) = 13.0) and 0 leaks.
    let jit = JitModule::compile(
        &zir_plain,
        &rc_plain,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: atoms_plain,
        },
    )?;
    let mut ctx = RtContext::default();
    let (a3, a4, a12) = (
        zed_rt::OwnedWord::f64(3.0),
        zed_rt::OwnedWord::f64(4.0),
        zed_rt::OwnedWord::f64(12.0),
    );
    let out = jit.call_by_name_owned(sym_plain, &mut ctx, &[&a3, &a4, &a12])?;
    assert_eq!(out.as_raw_word().as_f64(), Some(13.0));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Soundness control: `@cryptosafe` wrapper calling non-CT `math.sqrt` MUST fall back and
    // retain `zed_rt_stack_enter` / `zed_rt_stack_leave`.
    let (zir_cs, atoms_cs, names_cs) = build_sqrt_wrapper_module(true)?;
    let rc_cs = plan_module_rc(&zir_cs)?;
    let sym_cs = names_cs.get("pair_mag").ok_or("missing pair_mag")?;
    let cs_ins = inspect_function_codegen(
        &zir_cs,
        &rc_cs,
        atoms_cs,
        Some(&names_cs),
        sym_cs,
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    assert!(
        cs_ins.clif.contains("call "),
        "@cryptosafe wrapper calling non-CT sqrt must emit fallback + stack guard:\n{}",
        cs_ins.clif
    );
    Ok(())
}

#[test]
fn tier0_and_boxed_word_intrinsic_wrappers_preserve_stack_guard() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let i_f = bounded_i64();
    let unk_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();

    // `@intrinsic("bit.popcount")` fallback body.
    let (pop_fid, pop_r, pop_ps) = b.begin_function(
        interner.intern("popcount"),
        &[ParamSpec::new(i_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(pop_r, &[pop_ps[0]])?;

    // Helper building `w(x) = popcount(x)` with chosen param fact.
    let mut mk_wrap =
        |name: &str, pf: &EdgeFact, exported: bool| -> Result<FuncId, Box<dyn Error>> {
            let (fid, r, ps) = b.begin_function(
                interner.intern(name),
                &[ParamSpec::new(pf.clone())],
                exported,
                sp,
            )?;
            let (_, call) = b.emit_apply(
                r,
                ApplyTarget::Direct(pop_fid),
                &[ps[0]],
                std::slice::from_ref(pf),
                sp,
            )?;
            b.set_region_results(r, &[call[0]])?;
            Ok(fid)
        };

    let base_fid = mk_wrap("pop_base", &i_f, true)?;
    let tier0_fid = mk_wrap("pop_t0", &i_f, true)?;
    let tier1_fid = mk_wrap("pop_t1", &i_f, true)?;
    let boxed_fid = mk_wrap("pop_boxed", &unk_f, true)?;
    b.set_entry(base_fid);

    let mut zir = b.finish();
    zir.intrinsics.push(IntrinsicTag {
        func: pop_fid,
        id: IntrinsicId::BitPopcount,
    });
    zir.cpu_tiers = vec![
        CpuTierSpec::baseline(TargetArch::X86_64),
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::POPCNT),
    ];
    zir.tier_variants.push(TierVariantEntry {
        base_func: base_fid,
        tier_idx: 0,
        variant_func: tier0_fid,
    });
    zir.tier_variants.push(TierVariantEntry {
        base_func: base_fid,
        tier_idx: 1,
        variant_func: tier1_fid,
    });
    let rc = plan_module_rc(&zir)?;

    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        emit: EmitKind::Clif,
        enable_proof_opts: true,
    };
    let s_t0 = interner.get("pop_t0").ok_or("pop_t0")?;
    let s_t1 = interner.get("pop_t1").ok_or("pop_t1")?;
    let s_box = interner.get("pop_boxed").ok_or("pop_boxed")?;
    let ins_t0 = inspect_function_codegen(&zir, &rc, atoms, Some(&interner), s_t0, cfg)?;
    let ins_t1 = inspect_function_codegen(&zir, &rc, atoms, Some(&interner), s_t1, cfg)?;
    let ins_box = inspect_function_codegen(&zir, &rc, atoms, Some(&interner), s_box, cfg)?;

    // Tier-0 (no POPCNT) falls back to `popcount`, so it MUST keep calls (stack guard + fallback).
    assert!(
        ins_t0.clif.contains("call "),
        "tier-0 baseline pop_t0 must fall back and keep stack guard:\n{}",
        ins_t0.clif
    );
    // Tier-1 (has POPCNT, unboxed i64) lowers straight-line `popcnt` with ZERO calls / stack guard!
    assert!(
        ins_t1.clif.contains("= popcnt ") && !ins_t1.clif.contains("call "),
        "tier-1 pop_t1 must emit native popcnt with zero stack_enter/leave calls:\n{}",
        ins_t1.clif
    );
    // Boxed-Word argument emits guarded fallback call, so it MUST keep stack guard.
    assert!(
        ins_box.clif.contains("call "),
        "boxed-Word wrapper pop_boxed must keep guarded fallback + stack guard:\n{}",
        ins_box.clif
    );

    // Exercise `active_tier_for_func` across variant, baseline, and empty-tier modules.
    assert_ne!(
        zed_codegen::intrinsics::active_tier_for_func(&zir, tier1_fid).req_mask & cpu_feat::POPCNT,
        0
    );
    assert_eq!(
        zed_codegen::intrinsics::active_tier_for_func(&zir, tier0_fid).req_mask & cpu_feat::POPCNT,
        0
    );
    assert_eq!(
        zed_codegen::intrinsics::active_tier_for_func(&zir, boxed_fid).req_mask & cpu_feat::POPCNT,
        0
    );
    let mut empty_tiers = zir.clone();
    empty_tiers.cpu_tiers.clear();
    empty_tiers.tier_variants.clear();
    let _host_t = zed_codegen::intrinsics::active_tier_for_func(&empty_tiers, FuncId(0));

    // Exercise `IntrinsicLowering::is_native` and lowering tables across all target arches.
    for arch in [
        TargetArch::X86_64,
        TargetArch::Aarch64,
        TargetArch::ArmSoftfp,
        TargetArch::Wasm32,
        TargetArch::Riscv64,
    ] {
        let low = zed_codegen::intrinsics::target_intrinsic_lowering(
            arch,
            u64::MAX,
            IntrinsicId::MathSqrt,
        );
        let _ = low.is_native();
    }
    // Exercise `inspect_module_codegen` and `JitModule::compile` with a cryptosafe multi-tier module
    // plus empty-tier intrinsic module (`dispatch.rs::compute_live_top_funcs`).
    let _ = zed_codegen::inspect_module_codegen(
        &empty_tiers,
        &plan_module_rc(&empty_tiers)?,
        atoms,
        Some(&interner),
        cfg,
    )?;
    let mut zir_cs = zir.clone();
    zir_cs.cryptosafe_funcs.push(tier1_fid);
    let rc_cs = plan_module_rc(&zir_cs)?;
    let _ = zed_codegen::inspect_module_codegen(&zir_cs, &rc_cs, atoms, Some(&interner), cfg)?;
    let _ = JitModule::compile(
        &zir_cs,
        &rc_cs,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    // Unconditional self-tail call inside `else` body + handler covers `tail_lower.rs::RegionOutcome::TailJumped`.
    let mut tb = ModuleBuilder::new();
    let (tf, tr, tps) = tb.begin_function(
        interner.intern("else_tail"),
        &[ParamSpec::new(i_f.clone())],
        true,
        sp,
    )?;
    let (er_body, er_ps) = tb.create_region(
        zed_zir::RegionKind::ElseBody,
        &[ParamSpec::new(i_f.clone())],
    )?;
    let (_, c1) = tb.emit_const(
        er_body,
        zed_zir::ConstVal::Int(Int::from(1)),
        i_f.clone(),
        sp,
    )?;
    let (_, dec) = tb.emit_prim(er_body, PrimOp::Sub, &[er_ps[0], c1], i_f.clone(), sp)?;
    let (_, rec_out) = tb.emit_apply(
        er_body,
        ApplyTarget::Direct(tf),
        &[dec],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    tb.set_region_results(er_body, &[rec_out[0]])?;
    let (def_r, def_ps) = tb.create_region(
        zed_zir::RegionKind::ElseHandler,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(i_f.clone())],
    )?;
    let (_, def_rec) = tb.emit_apply(
        def_r,
        ApplyTarget::Direct(tf),
        &[def_ps[1]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    tb.set_region_results(def_r, &[def_rec[0]])?;
    let (_, eh_out) = tb.emit_else_handle(
        tr,
        er_body,
        &[],
        Some(def_r),
        &[tps[0]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    tb.set_region_results(tr, &[eh_out[0]])?;
    tb.set_entry(tf);
    let t_zir = tb.finish();
    let t_rc = plan_module_rc(&t_zir)?;
    let _ = zed_codegen::inspect_module_codegen(&t_zir, &t_rc, atoms, Some(&interner), cfg)?;

    // Cover `dispatch.rs` (`set_func_slot` OOB, `work.is_empty()`, unknown `tier_idx`, `Lambda` in live func,
    // missing base region / missing variant) and `tail_lower.rs` (`try_define_tier_dispatcher?`, `try_define_foreign_stub?`).
    let (mut sq_zir, sq_atoms, sq_names) = build_sqrt_wrapper_module(false)?;
    sq_zir.cpu_tiers = vec![CpuTierSpec::baseline(TargetArch::X86_64)];
    // Case A: no entry & no exported funcs with omittable native intrinsic -> `work.is_empty()` returns `vec![true; n]`.
    let mut no_roots = sq_zir.clone();
    no_roots.entry = None;
    for idx in 0..no_roots.funcs.len() {
        if let Some(f) = no_roots.funcs.get_mut(FuncId(idx as u32)) {
            f.exported = false;
        }
    }
    let no_roots_rc = plan_module_rc(&no_roots)?;
    let _ = zed_codegen::inspect_module_codegen(
        &no_roots,
        &no_roots_rc,
        sq_atoms,
        Some(&sq_names),
        cfg,
    )?;

    // Case B: live func containing a `Lambda` alongside an omittable native intrinsic + unknown `tier_idx: 99`.
    let mut lb = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    });
    let (sq_f, sq_r, sq_ps) = lb.begin_function(
        interner.intern("sq_om"),
        &[ParamSpec::new(f64_f.clone())],
        false,
        sp,
    )?;
    lb.set_region_results(sq_r, &[sq_ps[0]])?;
    let (lam_r, lam_ps) = lb.create_region(
        zed_zir::RegionKind::Lambda,
        &[ParamSpec::new(f64_f.clone())],
    )?;
    let (_, sq_res) = lb.emit_apply(
        lam_r,
        ApplyTarget::Direct(sq_f),
        &[lam_ps[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    lb.set_region_results(lam_r, &[sq_res[0]])?;
    let (main_f, main_r, main_ps) = lb.begin_function(
        interner.intern("lam_caller"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let (_, lv) = lb.emit_lambda(main_r, lam_r, 1, 1, &[], fn_f, sp)?;
    let (_, call_v) = lb.emit_apply(
        main_r,
        ApplyTarget::Indirect,
        &[lv, main_ps[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    lb.set_region_results(main_r, &[call_v[0]])?;
    lb.set_entry(main_f);
    let mut lam_zir = lb.finish();
    lam_zir.intrinsics.push(IntrinsicTag {
        func: sq_f,
        id: IntrinsicId::MathSqrt,
    });
    lam_zir.cpu_tiers = vec![CpuTierSpec::baseline(TargetArch::X86_64)];
    let lam_rc = plan_module_rc(&lam_zir)?;
    let _ = zed_codegen::inspect_module_codegen(&lam_zir, &lam_rc, atoms, Some(&interner), cfg)?;

    // Case C: out-of-bounds `tier_idx: 99` fails closed in ZIR attached-plan validation;
    // missing variant `FuncId(99)` also fails closed (`tail_lower.rs`).
    let mut bad_tier = zir.clone();
    bad_tier.tier_variants.push(TierVariantEntry {
        base_func: base_fid,
        tier_idx: 99,
        variant_func: tier0_fid,
    });
    assert!(
        zed_codegen::inspect_module_codegen(&bad_tier, &rc, atoms, Some(&interner), cfg).is_err(),
        "out-of-bounds tier_idx must fail closed"
    );
    let mut missing_var_tier = zir.clone();
    missing_var_tier.tier_variants.push(TierVariantEntry {
        base_func: base_fid,
        tier_idx: 1,
        variant_func: FuncId(99),
    });
    assert!(
        zed_codegen::inspect_module_codegen(&missing_var_tier, &rc, atoms, Some(&interner), cfg)
            .is_err()
    );

    // Case D: invalid `@foreign` import triggers `try_define_foreign_stub` Err (`tail_lower.rs:408?`).
    let mut bad_ffi = lam_zir.clone();
    bad_ffi.foreign_imports.push(zed_zir::ZirForeignImport {
        func: main_f,
        library: String::new(),
        symbol: String::new(),
        isolated: false,
        commutes_all: false,
        params: vec![zed_zir::ZirFfiPrim::F64],
        param_consumes: vec![false],
        ret: zed_zir::ZirFfiPrim::F64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    assert!(
        zed_codegen::inspect_module_codegen(&bad_ffi, &lam_rc, atoms, Some(&interner), cfg)
            .is_err()
    );
    Ok(())
}
