//! Scalar operator matrix, fail-on-false guard, dynamic `Mod` edge-case, and
//! extractor/validator/reference-evaluator negative-control coverage for
//! body-bound ZIR `loop_gen` (`Pillar 1`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AtomTable, BodyBinOp, BodyInst, JitConfig, JitModule, LoopBodyKind, LoopDependenceSpec,
    LoopExecPlan, OptLevel, ZirLoopBodyRef, classify_loop_body_exec_plan, compile_loop_kernel_jit,
    compute_loop_body_digest, compute_loop_gen_digest_with_body, eval_direct_ring_body_ref,
    eval_loop_body_ref, eval_parallel_patch_body_ref, eval_stencil_1d_body_ref,
    eval_wavefront_2d_body_ref, exec_edit_distance_jit, exec_parallel_patch_jit,
    exec_stencil_1d_jit, extract_loop_body,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DpDep2D, OwnedWord, RtContext, RtHeap, StencilDep1D};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FrameWindowPlan, IntInterval, ModuleBuilder,
    ParamSpec, PatchDomainPrune, PatchEditSpec, PatchKeyPresence, PatchOpKind, PatchPlan,
    PatchTargetKind, PrimOp, RegionId, RegionKind, SplicePlan, ThetaGenVarSpec, ThetaKeyOnlySplit,
    ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind,
    ThetaStopSpec, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(-1_000_000),
        Int::from(1_000_000),
    )))
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

fn sample_theta_and_frames(
    interner: &Interner,
    lookback: u32,
) -> Result<(ThetaLoopPlan, FrameWindowPlan), Box<dyn Error>> {
    let gen_vars = vec![ThetaGenVarSpec {
        slot: 0,
        ty: ZirType::Int,
        local: false,
        carry_forward: false,
        max_lookback: lookback,
        retention: ThetaRetentionSpec::FixedRing(lookback),
        may_carry_skipped_sentinel: false,
        debug_name: None,
    }];
    let stops = vec![ThetaStopSpec {
        kind: ThetaStopKind::WhileBefore,
        is_presburger: true,
        can_bubble_atom: false,
        reads_primed: false,
    }];
    let theta = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        gen_vars,
        vec![],
        stops,
        vec![],
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 4,
            has_upper_bound: true,
        },
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        sp(),
        interner,
    );
    let frames = FrameWindowPlan::from_theta_plan(&theta, &[], interner)?;
    Ok((theta, frames))
}

fn sample_patch_and_splice(interner: &Interner) -> (PatchPlan, SplicePlan) {
    let edit = PatchEditSpec::set(0, 0, 0, 42, PatchKeyPresence::GuaranteedPresent);
    let patch = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(64),
        PatchDomainPrune::pruned_all(),
        vec![edit.clone()],
        None,
        sp(),
        interner,
    );
    let splice = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(64),
        PatchDomainPrune::pruned_all(),
        vec![edit],
        None,
        sp(),
        interner,
    );
    (patch, splice)
}

#[test]
fn body_all_scalar_ops_fail_on_false_and_extraction_error_coverage() -> TestRes {
    let mut interner = Interner::new();
    let bad_atom = interner.intern("badCell");
    let (theta, frames) = sample_theta_and_frames(&interner, 1)?;

    // 1. Stencil1D body exercising ConstBool, Abs, Not, BitNot, Ne, Ge, And, Xor, safe Mod, and FailIf(false).
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("all_ops_stencil"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c_true) = b.emit_const(root, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, c_0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c_7) = b.emit_const(root, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, ok_cond) = b.emit_prim(root, PrimOp::Ge, &[ps[1], c_0], f_bool(), sp())?;
    let (br_fail, _) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, fail_a) = b.emit_const(br_fail, ConstVal::Atom(bad_atom), f_unk(), sp())?;
    b.set_region_results(br_fail, &[fail_a])?;

    let (br_ok, bp) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, abs_l) = b.emit_prim(br_ok, PrimOp::Abs, &[bp[0]], f_int(), sp())?;
    let (_, ne_lr) = b.emit_prim(br_ok, PrimOp::Ne, &[bp[0], bp[2]], f_bool(), sp())?;
    let (_, not_t) = b.emit_prim(br_ok, PrimOp::Not, &[bp[3]], f_bool(), sp())?;
    let (_, and_b) = b.emit_prim(br_ok, PrimOp::And, &[ne_lr, bp[3]], f_bool(), sp())?;
    let (_, xor_b) = b.emit_prim(br_ok, PrimOp::Xor, &[and_b, not_t], f_bool(), sp())?;
    let (_, bnot_c) = b.emit_prim(br_ok, PrimOp::BitNot, &[bp[1]], f_int(), sp())?;
    let (_, rem7) = b.emit_prim(br_ok, PrimOp::Mod, &[abs_l, bp[4]], f_int(), sp())?;
    let (_, sum) = b.emit_prim(br_ok, PrimOp::Add, &[rem7, bnot_c], f_int(), sp())?;
    let (br_z, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z_val) = b.emit_const(br_z, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(br_z, &[z_val])?;
    let (br_o, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, o_val) = b.emit_const(br_o, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(br_o, &[o_val])?;
    let (_, bit_int) = b.emit_gamma(br_ok, xor_b, &[], &[br_z, br_o], &[f_int()], sp())?;
    let (_, sel) = b.emit_prim(br_ok, PrimOp::Add, &[sum, bit_int[0]], f_int(), sp())?;
    b.set_region_results(br_ok, &[sel])?;

    let (_, g_out) = b.emit_gamma(
        root,
        ok_cond,
        &[ps[0], ps[1], ps[2], c_true, c_7],
        &[br_fail, br_ok],
        &[f_unk()],
        sp(),
    )?;
    b.set_region_results(root, &[g_out[0]])?;
    let st_mod = b.finish();
    let st_dep = LoopDependenceSpec::Stencil1D {
        width: 5,
        deps: vec![
            StencilDep1D { dt: 1, dx: -1 },
            StencilDep1D { dt: 1, dx: 0 },
            StencilDep1D { dt: 1, dx: 1 },
        ],
        weights: [1, 2, 1],
        divisor: 4,
        fail_threshold: None,
    };
    let st_plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &st_mod,
            region: root,
        },
        &theta,
        &frames,
        None,
        None,
        &st_dep,
        &interner,
    )?;
    let st_body = st_plan.body.as_ref().ok_or("missing body")?;
    let st_kern = compile_loop_kernel_jit(&st_plan, OptLevel::Fast)?;
    let mut heap = RtHeap::new();
    let init_ok = vec![10, 2, 15, 4, 20];
    assert_eq!(
        exec_stencil_1d_jit(&st_kern, &mut heap, None, &init_ok, 1)?,
        eval_stencil_1d_body_ref(st_body, &init_ok, 1)?,
    );
    let init_fail = vec![10, 2, -3, 4, 20];
    assert_eq!(
        exec_stencil_1d_jit(&st_kern, &mut heap, None, &init_fail, 1).unwrap_err(),
        eval_stencil_1d_body_ref(st_body, &init_fail, 1).unwrap_err(),
    );
    assert_eq!(heap.live_objects(), 0);

    // 2. Wavefront2D 7-param body + Stencil1D dynamic Mod (normal, zero -> DIV_BY_ZERO, i64::MIN % -1 -> 0).
    let mut wb = ModuleBuilder::new();
    let (wfid, wr, wps) = wb.begin_function(
        interner.intern("wf_add"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    wb.set_entry(wfid);
    let (_, wsum) = wb.emit_prim(wr, PrimOp::Add, &[wps[3], wps[4]], f_int(), sp())?;
    wb.set_region_results(wr, &[wsum])?;
    let wf_mod = wb.finish();
    let wf_dep = LoopDependenceSpec::Wavefront2D {
        rows: 2,
        cols: 2,
        deps: vec![DpDep2D { di: 1, dj: 0 }, DpDep2D { di: 0, dj: 1 }],
        tile_rows: 2,
        tile_cols: 2,
    };
    let wf_plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &wf_mod,
            region: wr,
        },
        &theta,
        &frames,
        None,
        None,
        &wf_dep,
        &interner,
    )?;
    let wf_body = wf_plan.body.as_ref().ok_or("missing wf body")?;
    let wf_kern = compile_loop_kernel_jit(&wf_plan, OptLevel::Fast)?;
    assert_eq!(
        exec_edit_distance_jit(&wf_kern, None, &[17, 23], &[5, 7])?,
        eval_wavefront_2d_body_ref(wf_body, &[17, 23], &[5, 7])?,
    );
    // Exercise dynamic `Mod` (positive Euclidean mod, negative divisor -> #divByZero, zero -> #divByZero).
    let mut mb = ModuleBuilder::new();
    let (mfid, mr, mps) = mb.begin_function(
        interner.intern("st_dyn_mod"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    mb.set_entry(mfid);
    let (_, smod) = mb.emit_prim(mr, PrimOp::Mod, &[mps[0], mps[2]], f_int(), sp())?;
    mb.set_region_results(mr, &[smod])?;
    let smod_mod = mb.finish();
    let smod_plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &smod_mod,
            region: mr,
        },
        &theta,
        &frames,
        None,
        None,
        &st_dep,
        &interner,
    )?;
    let smod_kern = compile_loop_kernel_jit(&smod_plan, OptLevel::Fast)?;
    let smod_body = smod_plan.body.as_ref().ok_or("missing smod body")?;
    let mod_ok = vec![-7, 5, 4, 17, 3];
    assert_eq!(
        exec_stencil_1d_jit(&smod_kern, &mut heap, None, &mod_ok, 1)?,
        eval_stencil_1d_body_ref(smod_body, &mod_ok, 1)?,
    );
    let mod_neg = vec![i64::MIN, 5, -1, 17, 3];
    assert_eq!(
        exec_stencil_1d_jit(&smod_kern, &mut heap, None, &mod_neg, 1).unwrap_err(),
        eval_stencil_1d_body_ref(smod_body, &mod_neg, 1).unwrap_err(),
    );
    let mod_zero = vec![9, 5, 0, 17, 3];
    assert_eq!(
        exec_stencil_1d_jit(&smod_kern, &mut heap, None, &mod_zero, 1).unwrap_err(),
        eval_stencil_1d_body_ref(smod_body, &mod_zero, 1).unwrap_err(),
    );
    assert_eq!(
        eval_loop_body_ref(smod_body, &[i64::MIN, 0, -1])?,
        zed_rt::CellOutcome::FailAtom(zed_rt::builtin_atom::DIV_BY_ZERO),
    );
    assert_eq!(
        eval_loop_body_ref(smod_body, &[-7, 0, 4])?,
        zed_rt::CellOutcome::Ok(1),
    );
    // Hardening: malformed external `LoopBodyProgram` returns `Err(InvalidSpec)` instead of panicking.
    let mut bad_res = smod_body.clone();
    bad_res.result_slot = 999;
    assert!(matches!(
        eval_loop_body_ref(&bad_res, &[1, 2, 3]),
        Err(zed_codegen::LoopGenError::InvalidSpec { .. })
    ));
    let mut bad_op = smod_body.clone();
    bad_op
        .insts
        .push(BodyInst::Un(zed_codegen::BodyUnOp::Neg, 999));
    assert!(matches!(
        eval_loop_body_ref(&bad_op, &[1, 2, 3]),
        Err(zed_codegen::LoopGenError::InvalidSpec { .. })
    ));
    assert_eq!(heap.live_objects(), 0);

    // 3. ParallelPatch with GuardFail triggers FailureAtom in both JIT and ref.
    let mut pb = ModuleBuilder::new();
    let (pfid, pr, pps) = pb.begin_function(
        interner.intern("patch_fail"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    pb.set_entry(pfid);
    let (_, p_bad) = pb.emit_const(pr, ConstVal::Int(Int::from(99)), f_int(), sp())?;
    let (_, p_eq) = pb.emit_prim(pr, PrimOp::Eq, &[pps[0], p_bad], f_bool(), sp())?;
    let (p_ok_br, p_ok_p) =
        pb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    pb.set_region_results(p_ok_br, &[p_ok_p[0]])?;
    let (p_fail_br, _) = pb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, pf_atom) = pb.emit_const(p_fail_br, ConstVal::Atom(bad_atom), f_unk(), sp())?;
    pb.set_region_results(p_fail_br, &[pf_atom])?;
    let (_, pg) = pb.emit_gamma(pr, p_eq, &[pps[0]], &[p_ok_br, p_fail_br], &[f_unk()], sp())?;
    pb.set_region_results(pr, &[pg[0]])?;
    let p_mod = pb.finish();
    let (p_plan, _s_plan) = sample_patch_and_splice(&interner);
    let p_dep = LoopDependenceSpec::ParallelPatch {
        len: 4,
        scale: 1,
        bias: 0,
        fail_on_val: None,
    };
    let patch_plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &p_mod,
            region: pr,
        },
        &theta,
        &frames,
        Some(&p_plan),
        None,
        &p_dep,
        &interner,
    )?;
    let patch_kern = compile_loop_kernel_jit(&patch_plan, OptLevel::Fast)?;
    let patch_body = patch_plan.body.as_ref().ok_or("missing patch body")?;
    assert_eq!(
        exec_parallel_patch_jit(&patch_kern, &mut heap, None, &[1, 99, 3, 4]).unwrap_err(),
        eval_parallel_patch_body_ref(patch_body, &[1, 99, 3, 4]).unwrap_err(),
    );
    assert_eq!(heap.live_objects(), 0);

    // 4. Negative controls for extractor, validator, and ref evaluators.
    assert!(extract_loop_body(&st_mod, RegionId(999), LoopBodyKind::Stencil1D, &interner).is_err());
    assert!(eval_loop_body_ref(st_body, &[1]).is_err());
    assert!(eval_direct_ring_body_ref(st_body, &[vec![1]], 1, 1).is_err());
    assert!(eval_stencil_1d_body_ref(wf_body, &[1, 2], 1).is_err());
    assert!(eval_wavefront_2d_body_ref(st_body, &[1], &[1]).is_err());
    assert!(eval_parallel_patch_body_ref(st_body, &[1]).is_err());
    let mut mis_plan = wf_plan.clone();
    mis_plan.body = Some(st_body.clone());
    mis_plan.digest = compute_loop_gen_digest_with_body(
        mis_plan.exec_plan,
        mis_plan.theta_digest,
        mis_plan.frame_digest,
        mis_plan.patch_digest,
        mis_plan.body.as_ref().map(|b| b.digest),
    );
    assert!(compile_loop_kernel_jit(&mis_plan, OptLevel::Fast).is_err());

    let mut bad_body = st_body.clone();
    bad_body.kind = LoopBodyKind::DirectRing;
    bad_body.param_count = 4;
    bad_body.has_guard_fail = false;
    bad_body.insts = vec![
        BodyInst::Param(0),
        BodyInst::Param(1),
        BodyInst::Param(2),
        BodyInst::Param(3),
        BodyInst::Bin(BodyBinOp::Div, 0, 1),
    ];
    bad_body.result_slot = 4;
    bad_body.digest = compute_loop_body_digest(
        bad_body.kind,
        bad_body.param_count,
        &bad_body.insts,
        bad_body.result_slot,
        bad_body.has_guard_fail,
        bad_body.module_alpha_digest,
    );
    let mut non_fail_plan = st_plan.clone();
    non_fail_plan.exec_plan = LoopExecPlan::DirectRingBuffer {
        var_count: 1,
        max_lookback: 1,
        sentinel_depth: 1,
        peeled_steps: 1,
    };
    non_fail_plan.body = Some(bad_body);
    non_fail_plan.digest = compute_loop_gen_digest_with_body(
        non_fail_plan.exec_plan,
        non_fail_plan.theta_digest,
        non_fail_plan.frame_digest,
        non_fail_plan.patch_digest,
        non_fail_plan.body.as_ref().map(|b| b.digest),
    );
    assert!(compile_loop_kernel_jit(&non_fail_plan, OptLevel::Fast).is_err());

    let mut dr_b = ModuleBuilder::new();
    let (dr_f, dr_r, dr_p) = dr_b.begin_function(
        interner.intern("dr_id"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    dr_b.set_entry(dr_f);
    dr_b.set_region_results(dr_r, &[dr_p[0]])?;
    let dr_mod = dr_b.finish();
    let dr_body = extract_loop_body(&dr_mod, dr_r, LoopBodyKind::DirectRing, &interner)?;
    assert!(eval_direct_ring_body_ref(&dr_body, &[], 1, 1).is_err());
    assert!(eval_direct_ring_body_ref(&dr_body, &[vec![1, 2], vec![3]], 2, 1).is_err());

    // DirectRing JIT error path: sentinel row width mismatch hits `push_sentinel_scalars?` and `run_direct_ring_steps?`.
    let dr_dep = LoopDependenceSpec::DirectRing { lookback: 1 };
    let dr_plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &dr_mod,
            region: dr_r,
        },
        &theta,
        &frames,
        None,
        None,
        &dr_dep,
        &interner,
    )?;
    let dr_kern = compile_loop_kernel_jit(&dr_plan, OptLevel::Fast)?;
    assert!(zed_codegen::exec_direct_ring_jit(&dr_kern, &mut heap, &[vec![1, 2]], 1).is_err());
    // Zero-budget RtHeap exercises OOM error propagation in `exec_direct_ring_jit` & `exec_parallel_patch_jit`;
    // empty `StencilRing1D` exercises `latest_frame?` in `exec_stencil_1d_step_in_ring`.
    let mut oom_heap = RtHeap::with_memory_limit(0);
    assert!(zed_codegen::exec_direct_ring_jit(&dr_kern, &mut oom_heap, &[vec![1]], 1).is_err());
    assert!(exec_parallel_patch_jit(&patch_kern, &mut oom_heap, None, &[1, 2, 3, 4]).is_err());
    let mut tight_heap = RtHeap::with_memory_limit(200);
    let _ = exec_parallel_patch_jit(&patch_kern, &mut tight_heap, None, &[1, 2, 3, 4]);
    assert_eq!(tight_heap.live_objects(), 0);
    let mut empty_ring = zed_rt::StencilRing1D::new(
        5,
        2,
        zed_rt::StencilHalo1D {
            max_lookback: 1,
            left_halo: 1,
            right_halo: 1,
        },
    )?;
    let mut pbuf = [0i64; 5];
    let mut nbuf = [0i64; 5];
    assert!(
        zed_codegen::exec_stencil_1d_step_in_ring(
            &st_kern,
            &mut empty_ring,
            &mut heap,
            None,
            &mut pbuf,
            &mut nbuf,
        )
        .is_err()
    );
    empty_ring.release_into(&mut heap)?;
    assert_eq!(oom_heap.live_objects(), 0);
    assert_eq!(heap.live_objects(), 0);

    // Extractor rejections on valid ZIR modules (each validated cleanly by `validate_module`!):
    // 0-result region, overflowing i128 const, Str const, Apply node, 3-branch Gamma, 2-output node,
    // non-fallible fail Gamma, and 1-node Gamma arm whose result is a param (not the const atom).
    let mut eb = ModuleBuilder::new();
    let (ef0, er0, _) = eb.begin_function(interner.intern("e0"), &[], true, sp())?;
    eb.set_entry(ef0);
    eb.set_region_results(er0, &[])?;
    let (ef1, er1, _) = eb.begin_function(interner.intern("e1"), &[], true, sp())?;
    let (_, c0) = eb.emit_const(er1, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    eb.set_region_results(er1, &[c0])?;
    let (ef2, er2, _) = eb.begin_function(interner.intern("e2"), &[], true, sp())?;
    let (_, c1) = eb.emit_const(er2, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    eb.set_region_results(er2, &[c1, c1])?;
    let (_, er_2res, p2r) = eb.begin_function(
        interner.intern("e_2res"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    eb.set_region_results(er_2res, &[p2r[0], p2r[1]])?;
    let (_, er_ov, _) = eb.begin_function(
        interner.intern("e_ov"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, big_c) = eb.emit_const(er_ov, ConstVal::Int(Int::from(i128::MAX)), f_int(), sp())?;
    eb.set_region_results(er_ov, &[big_c])?;
    let (_, er_str, _) = eb.begin_function(
        interner.intern("e_str"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, str_c) = eb.emit_const(er_str, ConstVal::Str("hi".to_owned()), f_unk(), sp())?;
    eb.set_region_results(er_str, &[str_c])?;
    let (_, er_app, _) = eb.begin_function(
        interner.intern("e_app"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, ap_out) = eb.emit_apply(er_app, ApplyTarget::Direct(ef1), &[], &[f_int()], sp())?;
    eb.set_region_results(er_app, &[ap_out[0]])?;
    let (_, er_g3, egp) = eb.begin_function(
        interner.intern("e_g3"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (g3_0, g3_p0) = eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    eb.set_region_results(g3_0, &[g3_p0[0]])?;
    let (g3_1, g3_p1) = eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    eb.set_region_results(g3_1, &[g3_p1[0]])?;
    let (g3_2, g3_p2) = eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    eb.set_region_results(g3_2, &[g3_p2[0]])?;
    let (_, g3_out) = eb.emit_gamma(
        er_g3,
        egp[0],
        &[egp[1]],
        &[g3_0, g3_1, g3_2],
        &[f_int()],
        sp(),
    )?;
    eb.set_region_results(er_g3, &[g3_out[0]])?;
    let (_, er_2out, _) = eb.begin_function(
        interner.intern("e_2out"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, a2) = eb.emit_apply(
        er_2out,
        ApplyTarget::Direct(ef2),
        &[],
        &[f_int(), f_int()],
        sp(),
    )?;
    eb.set_region_results(er_2out, &[a2[0]])?;
    let (_, er_fail_dr, fdp) = eb.begin_function(
        interner.intern("e_fdr"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    let (fd_b0, fd_p0) = eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, _unused) = eb.emit_const(fd_b0, ConstVal::Atom(bad_atom), f_unk(), sp())?;
    eb.set_region_results(fd_b0, &[fd_p0[0]])?;
    let (fd_b1, _) = eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, fd_at) = eb.emit_const(fd_b1, ConstVal::Atom(bad_atom), f_unk(), sp())?;
    eb.set_region_results(fd_b1, &[fd_at])?;
    let (_, fdg) = eb.emit_gamma(
        er_fail_dr,
        fdp[0],
        &[fdp[1]],
        &[fd_b1, fd_b0],
        &[f_unk()],
        sp(),
    )?;
    eb.set_region_results(er_fail_dr, &[fdg[0]])?;
    // Gamma whose `then` and `else` arms contain unsupported `Apply` nodes (hits `lower_gamma` error `?` paths).
    let (_, er_g_then, gtp) = eb.begin_function(
        interner.intern("e_gthen"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (gt_ok, gt_p0) = eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    eb.set_region_results(gt_ok, &[gt_p0[0]])?;
    let (gt_bad, _) = eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, gt_ap) = eb.emit_apply(gt_bad, ApplyTarget::Direct(ef1), &[], &[f_int()], sp())?;
    eb.set_region_results(gt_bad, &[gt_ap[0]])?;
    let (_, gtg) = eb.emit_gamma(
        er_g_then,
        gtp[0],
        &[gtp[1]],
        &[gt_ok, gt_bad],
        &[f_int()],
        sp(),
    )?;
    eb.set_region_results(er_g_then, &[gtg[0]])?;
    let (_, er_g_else, gep) = eb.begin_function(
        interner.intern("e_gelse"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (ge_bad, _) = eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, ge_ap) = eb.emit_apply(ge_bad, ApplyTarget::Direct(ef1), &[], &[f_int()], sp())?;
    eb.set_region_results(ge_bad, &[ge_ap[0]])?;
    let (ge_ok, ge_p1) = eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    eb.set_region_results(ge_ok, &[ge_p1[0]])?;
    let (_, geg) = eb.emit_gamma(
        er_g_else,
        gep[0],
        &[gep[1]],
        &[ge_bad, ge_ok],
        &[f_int()],
        sp(),
    )?;
    eb.set_region_results(er_g_else, &[geg[0]])?;
    let mut emod = eb.finish();
    zed_zir::validate_module(&emod)?;
    for (rid, kind) in [
        (er_2res, LoopBodyKind::ParallelPatch),
        (er_ov, LoopBodyKind::ParallelPatch),
        (er_str, LoopBodyKind::ParallelPatch),
        (er_app, LoopBodyKind::ParallelPatch),
        (er_g3, LoopBodyKind::ParallelPatch),
        (er_2out, LoopBodyKind::ParallelPatch),
        (er_fail_dr, LoopBodyKind::DirectRing),
        (er_g_then, LoopBodyKind::ParallelPatch),
        (er_g_else, LoopBodyKind::ParallelPatch),
    ] {
        assert!(extract_loop_body(&emod, rid, kind, &interner).is_err());
    }
    // Also hit `classify_loop_body_exec_plan` error propagation (lines 341 & 343) and `validate_module?` (line 286).
    assert!(
        classify_loop_body_exec_plan(
            ZirLoopBodyRef {
                module: &emod,
                region: er_app,
            },
            &theta,
            &frames,
            None,
            None,
            &st_dep,
            &interner,
        )
        .is_err()
    );
    assert!(
        classify_loop_body_exec_plan(
            ZirLoopBodyRef {
                module: &st_mod,
                region: root,
            },
            &theta,
            &frames,
            Some(&p_plan),
            Some(&_s_plan),
            &p_dep,
            &interner,
        )
        .is_err()
    );
    emod.entry = Some(zed_zir::FuncId(999));
    assert!(extract_loop_body(&emod, er_ov, LoopBodyKind::ParallelPatch, &interner).is_err());
    Ok(())
}

fn f_range(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn loop_gen_gamma_select_ignores_branch_local_div_mod_and_shl_bounds_are_sound() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let cfg_on = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let cfg_off = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: false,
        atoms,
    };

    // 1. Speculative Gamma flattening MUST ignore branch-local `elide_div_zero` / `elide_overflow`
    //    so `if d > 0 { 10 div p_t } else { 0 }` (with branch-refined `p_t: int[1..=10]`) never
    //    hoists an unguarded `sdiv(10, 0)` (SIGFPE) for either `Div` or `Mod`.
    for (op, expect_d2) in [(PrimOp::Div, 5i64), (PrimOp::Mod, 0i64)] {
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b.begin_function(
            interner.intern("theta_gamma_div_mod"),
            &[ParamSpec::new(f_range(-10, 10))],
            true,
            sp(),
        )?;
        let (_, z0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_range(0, 0), sp())?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_range(0, 10))])?;
        let (_, zero) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_range(0, 0), sp())?;
        let (_, gt0) = b.emit_prim(tb, PrimOp::Gt, &[ps[0], zero], f_bool(), sp())?;
        let (bf, _) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_range(-10, 0))])?;
        let (_, bf0) = b.emit_const(bf, ConstVal::Int(Int::zero()), f_range(0, 0), sp())?;
        b.set_region_results(bf, &[bf0])?;
        let (bt, btp) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_range(1, 10))])?;
        let (_, c10) = b.emit_const(bt, ConstVal::Int(Int::from(10)), f_range(10, 10), sp())?;
        let (_, q) = b.emit_prim(bt, op, &[c10, btp[0]], f_range(0, 10), sp())?;
        b.set_region_results(bt, &[q])?;
        let (_, g) = b.emit_gamma(tb, gt0, &[ps[0]], &[bf, bt], &[f_range(0, 10)], sp())?;
        let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        let _ = tp[0];
        b.set_region_results(tb, &[cf, g[0]])?;
        let (_, tout) = b.emit_theta(body, tb, &[z0], &[f_range(0, 10)], sp())?;
        b.set_region_results(body, &[tout[0]])?;
        b.set_entry(fid);
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jit_on = JitModule::compile(&m, &rc, cfg_on)?;
        let jit_off = JitModule::compile(&m, &rc, cfg_off)?;
        assert_eq!(jit_on.loop_gen_thetas_lowered(), 0);
        for jit in [&jit_on, &jit_off] {
            let mut ctx = RtContext::default();
            for (d, want) in [(0, 0), (2, expect_d2)] {
                let arg = OwnedWord::int(d);
                let out = jit.call_func_owned(fid, &mut ctx, &[&arg])?;
                assert_eq!(out.as_int(), Some(want));
                ctx.heap.release(out)?;
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        }

        // Same branch-refined Gamma in `extract_loop_body(ParallelPatch)` MUST also be rejected.
        let mut eb = ModuleBuilder::new();
        let (_, er, ep) = eb.begin_function(
            interner.intern("patch_gamma_div"),
            &[
                ParamSpec::new(f_range(-10, 10)),
                ParamSpec::new(f_range(0, 10)),
            ],
            true,
            sp(),
        )?;
        let (_, ez) = eb.emit_const(er, ConstVal::Int(Int::zero()), f_range(0, 0), sp())?;
        let (_, egt) = eb.emit_prim(er, PrimOp::Gt, &[ep[0], ez], f_bool(), sp())?;
        let (ebf, _) =
            eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_range(-10, 0))])?;
        let (_, ebf0) = eb.emit_const(ebf, ConstVal::Int(Int::zero()), f_range(0, 0), sp())?;
        eb.set_region_results(ebf, &[ebf0])?;
        let (ebt, ebtp) =
            eb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_range(1, 10))])?;
        let (_, e10) = eb.emit_const(ebt, ConstVal::Int(Int::from(10)), f_range(10, 10), sp())?;
        let (_, eqv) = eb.emit_prim(ebt, op, &[e10, ebtp[0]], f_range(0, 10), sp())?;
        eb.set_region_results(ebt, &[eqv])?;
        let (_, eg) = eb.emit_gamma(er, egt, &[ep[0]], &[ebf, ebt], &[f_range(0, 10)], sp())?;
        eb.set_region_results(er, &[eg[0]])?;
        assert!(
            extract_loop_body(&eb.finish(), er, LoopBodyKind::ParallelPatch, &interner).is_err()
        );
    }

    // 2. Sound `Shl` bounds: `1 << b - 1` (for `b in [0..=1]`) and `-1 << b + 1` BOTH include `0`,
    //    so `10 div d` MUST reject `loop_gen` and return `#divByZero` on `b = 0` without SIGFPE.
    for (lhs_val, adj_op, adj_val) in [(1i64, PrimOp::Sub, 1i64), (-1i64, PrimOp::Add, 1i64)] {
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b.begin_function(
            interner.intern("theta_shl_zero_div"),
            &[ParamSpec::new(f_range(0, 1))],
            true,
            sp(),
        )?;
        let (_, z0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_range(0, 0), sp())?;
        let (tb, tp) =
            b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_range(-20, 20))])?;
        let (_, cl) = b.emit_const(
            tb,
            ConstVal::Int(Int::from(lhs_val)),
            f_range(lhs_val, lhs_val),
            sp(),
        )?;
        let (_, y) = b.emit_prim(tb, PrimOp::Shl, &[cl, ps[0]], f_range(-4, 4), sp())?;
        let (_, ca) = b.emit_const(
            tb,
            ConstVal::Int(Int::from(adj_val)),
            f_range(adj_val, adj_val),
            sp(),
        )?;
        let (_, d) = b.emit_prim(tb, adj_op, &[y, ca], f_range(-4, 4), sp())?;
        let (_, c10) = b.emit_const(tb, ConstVal::Int(Int::from(10)), f_range(10, 10), sp())?;
        let (_, q) = b.emit_prim(tb, PrimOp::Div, &[c10, d], f_unk(), sp())?;
        let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        let _ = tp[0];
        b.set_region_results(tb, &[cf, q])?;
        let (_, tout) = b.emit_theta(body, tb, &[z0], &[f_unk()], sp())?;
        b.set_region_results(body, &[tout[0]])?;
        b.set_entry(fid);
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jit_on = JitModule::compile(&m, &rc, cfg_on)?;
        let jit_off = JitModule::compile(&m, &rc, cfg_off)?;
        assert_eq!(jit_on.loop_gen_thetas_lowered(), 0);
        for jit in [&jit_on, &jit_off] {
            let mut ctx = RtContext::default();
            let b0 = OwnedWord::int(0);
            let out = jit.call_func_owned(fid, &mut ctx, &[&b0])?;
            assert_eq!(out.as_atom(), Some(atoms.div_by_zero));
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0);
        }
    }

    // 3. Positive control: `2 << b` for `b in [0..=1]` has exact sound interval `[2, 4]` (> 0),
    //    so `12 div (2 << b)` DOES lower through `loop_gen` and returns `6` (b=0) and `3` (b=1).
    let mut bp = ModuleBuilder::new();
    let (pfid, pbody, pps) = bp.begin_function(
        interner.intern("theta_shl_nonzero_ok"),
        &[ParamSpec::new(f_range(0, 1))],
        true,
        sp(),
    )?;
    let (_, pz0) = bp.emit_const(pbody, ConstVal::Int(Int::zero()), f_range(0, 0), sp())?;
    let (ptb, ptp) = bp.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_range(0, 20))])?;
    let (_, c2) = bp.emit_const(ptb, ConstVal::Int(Int::from(2)), f_range(2, 2), sp())?;
    let (_, py) = bp.emit_prim(ptb, PrimOp::Shl, &[c2, pps[0]], f_range(2, 4), sp())?;
    let (_, c12) = bp.emit_const(ptb, ConstVal::Int(Int::from(12)), f_range(12, 12), sp())?;
    let (_, pq) = bp.emit_prim(ptb, PrimOp::Div, &[c12, py], f_range(0, 12), sp())?;
    let (_, pcf) = bp.emit_const(ptb, ConstVal::Bool(false), f_bool(), sp())?;
    let _ = ptp[0];
    bp.set_region_results(ptb, &[pcf, pq])?;
    let (_, ptout) = bp.emit_theta(pbody, ptb, &[pz0], &[f_range(0, 12)], sp())?;
    bp.set_region_results(pbody, &[ptout[0]])?;
    bp.set_entry(pfid);
    let pm = bp.finish();
    let pjit = JitModule::compile(&pm, &plan_module_rc(&pm)?, cfg_on)?;
    assert_eq!(pjit.loop_gen_thetas_lowered(), 1);
    let mut pctx = RtContext::default();
    for (bv, want) in [(0, 6), (1, 3)] {
        let a = OwnedWord::int(bv);
        let out = pjit.call_func_owned(pfid, &mut pctx, &[&a])?;
        assert_eq!(out.as_int(), Some(want));
        pctx.heap.release(out)?;
    }
    assert_eq!(pctx.heap.live_objects(), 0);
    Ok(())
}
