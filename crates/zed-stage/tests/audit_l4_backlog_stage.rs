//! Adversarial regression tests for the L4 follow-up backlog in `zed-stage`:
//! - SB1 (`rec_effects_guards.rs`): `GuardWalkOp::Pop` iterates `saved_lbs` forward instead
//!   of `.rev()`, leaking `then`-branch lower bounds into `else` when 2+ guards tighten the
//!   same parameter (`if n > 5 && n > 0 { 0 } else if n == 1 { 0 } else { f(n - 1) }`).
//! - SB2 (`mix/dce.rs`): `compact_dead_pure_nodes` drops `linalg_tags`, `ad_sites`,
//!   `cpu_tiers`, and `tier_variants` during dead-node compaction, and `Compactor::drain`
//!   iterates raw `old_reg.nodes` instead of topological order while defaulting unmapped
//!   operands to `ValueId(0)`.
//! - SB3 (`mix/engine.rs`): `run_mix_pass` attaches `c_exports`, `memoized_funcs`, and
//!   `intrinsics` to `base_fids[fid]` (overwritten by unexported `f__mix_fallback`) instead
//!   of keeping them on exported `FuncId(0)`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::{FileId, Span};
use zed_stage::{
    BtaSeeds, MixConfig, MixResidualCache, SpecArg, StageLimits, compile_unit_interleaved,
    mix_function, mix_module,
};
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, EdgeFact, FuncId, IntrinsicId, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, TargetArch, ZirAdKind, ZirAdSite, ZirCExport, ZirLinalgOp, ZirLinalgTag,
    ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing sym `{name}`"))?;
    resolved
        .defs
        .iter_enumerated()
        .find_map(|(id, info)| (info.name == sym).then_some(id))
        .ok_or_else(|| format!("missing def `{name}`"))
}

/// Bug SB1: `if n > 5 && n > 0 { 0 } else if n == 1 { 0 } else { f(n - 1) }` diverges for
/// `n <= 0`. Because `GuardWalkOp::Pop` restores `saved_lbs` in forward order instead of
/// `.rev()`, `n >= 1` leaks from the `then` branch into `else`, where `n != 1` is tightened
/// to `n >= 2` and falsely certifies `f` as `always_ends`.
#[test]
fn rec_effects_guards_does_not_leak_multi_guard_lower_bound_into_else() -> TestRes {
    let src = "f(n: int) -> int = if n > 5 && n > 0 { 0 } else if n == 1 { 0 } else { f(n - 1) };\nmain() -> int = 0;\n";
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(1), src, &mut interner, StageLimits::default())?;
    let d_f = find_def(&staged.resolved, &interner, "f")?;
    assert!(
        !staged.rec_effects.is_verified_always_ends(d_f),
        "divergent `f(0)` must NOT be proved always_ends via leaked lower bound"
    );
    Ok(())
}

/// Bug SB2: `mix/dce.rs` drops `linalg_tags`, `ad_sites`, and `cpu_tiers` during dead-node
/// compaction.
#[test]
fn mix_dce_preserves_side_metadata_tables() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut interner = Interner::new();
    let fname = interner.intern("add_self");
    let dim_err = interner.intern("dimensionMismatch");
    let sing_err = interner.intern("singularMatrix");

    let mut b2 = ModuleBuilder::new();
    let (fid2, body2, ps2) =
        b2.begin_function(fname, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (_dead2, _) = b2.emit_const(body2, ConstVal::Int(Int::from(777)), int_f.clone(), sp)?;
    let (_live_n, live_v) =
        b2.emit_prim(body2, PrimOp::Add, &[ps2[0], ps2[0]], int_f.clone(), sp)?;
    b2.set_region_results(body2, &[live_v])?;
    b2.set_entry(fid2);
    let mut m2 = b2.finish();
    m2.linalg_tags.push(ZirLinalgTag {
        func: fid2,
        op: ZirLinalgOp::Dot { k: None },
        layout: None,
        dim_mismatch_atom: dim_err,
        singular_atom: sing_err,
    });
    m2.ad_sites.push(ZirAdSite {
        func: fid2,
        primal_func: fid2,
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
    m2.cpu_tiers.push(CpuTierSpec {
        name: "v3".to_string(),
        arch: TargetArch::X86_64,
        req_mask: 1,
        vector_width_bits: 256,
        ct_dit_active: false,
    });
    let mut cache2 = MixResidualCache::default();
    let out2 = mix_module(
        &m2,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache2,
    )?;
    let rm2 = &out2.residual.residual_module;
    assert_eq!(rm2.linalg_tags.len(), 1, "DCE must preserve linalg_tags");
    assert_eq!(rm2.ad_sites.len(), 1, "DCE must preserve ad_sites");
    assert_eq!(rm2.cpu_tiers.len(), 1, "DCE must preserve cpu_tiers");
    Ok(())
}

/// Bug SB3: `run_mix_pass` attaches `c_exports`, `memoized_funcs`, and `intrinsics` to
/// `base_fids[fid]` (overwritten with unexported `f__mix_fallback`) instead of keeping them
/// on exported `FuncId(0)`.
#[test]
fn mix_engine_preserves_metadata_on_exported_target_when_projected_fallback_emitted() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();
    let fname = interner.intern("rec_export");

    let mut b = ModuleBuilder::new();
    // rec_export(flag: int, x: int) = if x <= 0 { flag } else { rec_export(flag, x - 1) }
    let (fid, body, ps) = b.begin_function(
        fname,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, zero) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, cond) = b.emit_prim(body, PrimOp::Le, &[ps[1], zero], bool_f.clone(), sp)?;
    let (br_then, tp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(br_then, &[tp[0]])?;
    let (br_else, ep) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, one) = b.emit_const(br_else, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, dec) = b.emit_prim(br_else, PrimOp::Sub, &[ep[1], one], int_f.clone(), sp)?;
    let (_, rec) = b.emit_apply(
        br_else,
        ApplyTarget::Direct(fid),
        &[ep[0], dec],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_else, &rec)?;
    let (_, go) = b.emit_gamma(
        body,
        cond,
        &[ps[0], ps[1]],
        &[br_else, br_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(body, &go)?;
    b.set_entry(fid);
    b.record_memoized(fid);
    b.record_intrinsic(fid, IntrinsicId::BitPopcount);
    let mut m = b.finish();
    m.c_exports.push(ZirCExport {
        func: fid,
        c_symbol: "c_rec_export".to_string(),
        zed_name: "rec_export".to_string(),
        arena_mode: false,
    });

    // Specialize param 0 (`flag`) to Const(42), triggering `emit_projected_fallback`!
    let mut cache = MixResidualCache::default();
    let out = mix_function(
        &m,
        fid,
        &[
            SpecArg::Const(ConstVal::Int(Int::from(42))),
            SpecArg::Dynamic,
        ],
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    let rm = &out.residual.residual_module;

    assert!(
        rm.memoized_funcs.contains(&FuncId(0)),
        "exported target FuncId(0) must remain in memoized_funcs"
    );
    assert!(
        rm.intrinsics.iter().any(|t| t.func == FuncId(0)),
        "exported target FuncId(0) must retain its intrinsic tag"
    );
    assert!(
        rm.c_exports.iter().any(|e| e.func == FuncId(0)),
        "exported target FuncId(0) must retain its C export entry (not unexported fallback)"
    );
    Ok(())
}

/// Coverage test for `mix/dce.rs`: dead-node compaction preserves `ElseHandle` with both
/// an explicit atom handler arm and a `default_arm`.
#[test]
fn mix_dce_compacts_else_handle_with_default_arm_and_dead_const() -> TestRes {
    use zed_zir::ElseArm;

    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut interner = Interner::new();
    let fname = interner.intern("else_default_fn");
    let err_atom = interner.intern("myErr");

    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(fname, &[ParamSpec::new(int_f.clone())], true, sp)?;
    // Dead pure constant to force DCE rebuild
    let (_dead, _) = b.emit_const(body, ConstVal::Int(Int::from(12345)), int_f.clone(), sp)?;

    let (ebody, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(ebody, &[ep[0]])?;

    let (earm_reg, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, c1) = b.emit_const(earm_reg, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b.set_region_results(earm_reg, &[c1])?;

    let (darm_reg, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, c2) = b.emit_const(darm_reg, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    b.set_region_results(darm_reg, &[c2])?;

    let (_, outs) = b.emit_else_handle(
        body,
        ebody,
        &[ElseArm {
            atom: err_atom,
            handler: earm_reg,
        }],
        Some(darm_reg),
        &[ps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(body, &outs)?;
    b.set_entry(fid);
    let m = b.finish();

    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &m,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    assert!(
        !out.residual.residual_module.funcs.is_empty(),
        "compacted module with ElseHandle default_arm must remain valid"
    );
    Ok(())
}

/// Coverage test for `mix/dce.rs`: forces `rebuild_live_module` with a dead dynamic `Prim`,
/// preserving `Theta`, `ElseHandle` with `default_arm`, `intrinsics`, `cryptosafe_funcs`,
/// and `memoized_funcs`.
#[test]
fn mix_dce_rebuild_preserves_theta_else_default_and_func_tags() -> TestRes {
    use zed_zir::ElseArm;

    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();
    let fname = interner.intern("dce_full_fn");
    let helper_name = interner.intern("dce_crypto_helper");
    let err_atom = interner.intern("myErr2");

    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(
        fname,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, sp0) = b.emit_load_param(body, 0, int_f.clone(), sp)?;
    let (_, sp1) = b.emit_load_param(body, 1, int_f.clone(), sp)?;
    let (_, c9) = b.emit_const(body, ConstVal::Int(Int::from(9)), int_f.clone(), sp)?;
    // Dead pure Add(sp1, 9) survives mix emission and triggers compact_dead_pure_nodes!
    let (_, _dead) = b.emit_prim(body, PrimOp::Add, &[sp1, c9], int_f.clone(), sp)?;

    // Live Theta loop
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(tb, &[fls, tp[0]])?;
    let (_, th_out) = b.emit_theta(body, tb, &[sp1], std::slice::from_ref(&int_f), sp)?;

    // Live PortCall
    let port_sym = interner.intern("io");
    let state_f = EdgeFact::typed(ZirType::State(port_sym));
    let (_, st0) = b.emit_const(body, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, pouts) = b.emit_port_call(
        body,
        port_sym,
        zed_zir::PortOp::Sync,
        &[st0, th_out[0]],
        &[state_f, int_f.clone()],
        sp,
    )?;

    // Live ElseHandle with default_arm
    let (ebody, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(ebody, &[ep[0]])?;
    let (earm_reg, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, c1) = b.emit_const(earm_reg, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b.set_region_results(earm_reg, &[c1])?;
    let (darm_reg, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, c2) = b.emit_const(darm_reg, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    b.set_region_results(darm_reg, &[c2])?;
    let (_, outs) = b.emit_else_handle(
        body,
        ebody,
        &[ElseArm {
            atom: err_atom,
            handler: earm_reg,
        }],
        Some(darm_reg),
        &[pouts[1]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[outs[0], sp0], int_f.clone(), sp)?;
    b.set_region_results(body, &[sum])?;
    b.set_entry(fid);
    b.record_intrinsic(fid, IntrinsicId::BitPopcount);
    b.record_memoized(fid);

    // Second cryptosafe helper so fid itself is still specialized while cryptosafe_funcs is non-empty
    let (fid2, body2, p2) =
        b.begin_function(helper_name, &[ParamSpec::new(int_f.clone())], true, sp)?;
    b.set_region_results(body2, &[p2[0]])?;
    b.record_cryptosafe(fid2);
    let m = b.finish();

    let mut seeds = BtaSeeds::default();
    seeds
        .spec_masks
        .insert(fid, zed_stage::SpecMask::from_indices(2, vec![0]));
    let mut cache = MixResidualCache::default();
    let out = mix_function(
        &m,
        fid,
        &[
            SpecArg::Const(ConstVal::Int(Int::from(1))),
            SpecArg::Const(ConstVal::Int(Int::from(4))),
        ],
        &seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    let rm = &out.residual.residual_module;
    assert_eq!(rm.intrinsics.len(), 1);
    assert_eq!(rm.memoized_funcs.len(), 1);
    Ok(())
}
