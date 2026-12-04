//! Body-bound ZIR `loop_gen` Cranelift SSA compilation, 4-family execution parity,
//! fail-closed extraction/digest/word checks, and multi-worker failure-atom tests
//! (`R4-01b/par-seq-upd`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    BodyBinOp, BodyInst, BodyUnOp, LoopBodyKind, LoopBodyProgram, LoopDependenceSpec, LoopGenError,
    OptLevel, ZirLoopBodyRef, classify_loop_body_exec_plan, classify_loop_exec_plan,
    compile_loop_kernel_jit, dump_loop_kernel_clif, emit_loop_kernel_object,
    eval_direct_ring_body_ref, eval_loop_body_ref, eval_parallel_patch_body_ref,
    eval_stencil_1d_body_ref, eval_wavefront_2d_body_ref, exec_direct_ring_jit,
    exec_edit_distance_jit, exec_parallel_patch_jit, exec_stencil_1d_jit,
    exec_stencil_1d_step_in_ring, extract_loop_body,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{
    CellOutcome, DpDep2D, FrameRetention, FrameRing, HeartbeatConfig, HeartbeatScheduler, RtHeap,
    StencilDep1D, StencilHalo1D, StencilRing1D, WavefrontError, Word,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FrameWindowPlan, IntInterval, ModuleBuilder, ParamSpec,
    PatchDomainPrune, PatchEditSpec, PatchKeyPresence, PatchOpKind, PatchPlan, PatchTargetKind,
    PrimOp, RegionId, RegionKind, SplicePlan, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ValueId,
    ZirModule, ZirType,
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

fn build_body_module(
    interner: &mut Interner,
    name: &str,
    param_count: usize,
    build: impl FnOnce(&mut ModuleBuilder, RegionId, &[ValueId]) -> Result<ValueId, Box<dyn Error>>,
) -> Result<(ZirModule, RegionId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let fname = interner.intern(name);
    let params = vec![ParamSpec::new(f_int()); param_count];
    let (fid, body, pvals) = b.begin_function(fname, &params, true, sp())?;
    let res = build(&mut b, body, &pvals)?;
    b.set_region_results(body, &[res])?;
    b.set_entry(fid);
    Ok((b.finish(), body))
}

fn emit_i64(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())?
        .1)
}

fn emit_atom(b: &mut ModuleBuilder, r: RegionId, id: u32) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Atom(SymId(id)), f_unk(), sp())?.1)
}

fn emit_p(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    args: &[ValueId],
    ef: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_prim(r, op, args, ef, sp())?.1)
}

fn make_sched(workers: usize) -> Result<Option<HeartbeatScheduler>, Box<dyn Error>> {
    if workers == 0 {
        Ok(None)
    } else {
        Ok(Some(HeartbeatScheduler::new(
            HeartbeatConfig::deterministic(workers, 1),
        )?))
    }
}

#[test]
fn direct_ring_body_bound_changes_digest_clif_obj_and_matches_ref() -> TestRes {
    let mut interner = Interner::new();
    let (theta, frames) = sample_theta_and_frames(&interner, 2)?;
    let dep = LoopDependenceSpec::DirectRing { lookback: 2 };

    // Body A: (3 * prev1 - prevk + step + var_idx + 5) ^ ((prev1 & 7) << 1)
    let (mod_a, reg_a) = build_body_module(&mut interner, "ring_a", 4, |b, r, p| {
        let c3 = emit_i64(b, r, 3)?;
        let c5 = emit_i64(b, r, 5)?;
        let c7 = emit_i64(b, r, 7)?;
        let c1 = emit_i64(b, r, 1)?;
        let m = emit_p(b, r, PrimOp::Mul, &[c3, p[0]], f_int())?;
        let d = emit_p(b, r, PrimOp::Sub, &[m, p[1]], f_int())?;
        let d2 = emit_p(b, r, PrimOp::Add, &[d, p[2]], f_int())?;
        let d3 = emit_p(b, r, PrimOp::Add, &[d2, p[3]], f_int())?;
        let s = emit_p(b, r, PrimOp::Add, &[d3, c5], f_int())?;
        let masked = emit_p(b, r, PrimOp::BitAnd, &[p[0], c7], f_int())?;
        let sh = emit_p(b, r, PrimOp::Shl, &[masked, c1], f_int())?;
        emit_p(b, r, PrimOp::BitXor, &[s, sh], f_int())
    })?;
    // Body B: different ZIR body ops (`Neg`, `Shr`, `BitOr`) and constant (5 -> 11)
    let (mod_b, reg_b) = build_body_module(&mut interner, "ring_b", 4, |b, r, p| {
        let c3 = emit_i64(b, r, 3)?;
        let c11 = emit_i64(b, r, 11)?;
        let c1 = emit_i64(b, r, 1)?;
        let m = emit_p(b, r, PrimOp::Mul, &[c3, p[0]], f_int())?;
        let neg_p1 = emit_p(b, r, PrimOp::Neg, &[p[1]], f_int())?;
        let s = emit_p(b, r, PrimOp::Add, &[m, neg_p1], f_int())?;
        let s2 = emit_p(b, r, PrimOp::Add, &[s, c11], f_int())?;
        let shr = emit_p(b, r, PrimOp::Shr, &[p[0], c1], f_int())?;
        emit_p(b, r, PrimOp::BitOr, &[s2, shr], f_int())
    })?;

    let plan_a = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &mod_a,
            region: reg_a,
        },
        &theta,
        &frames,
        None,
        None,
        &dep,
        &interner,
    )?;
    let plan_b = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &mod_b,
            region: reg_b,
        },
        &theta,
        &frames,
        None,
        None,
        &dep,
        &interner,
    )?;
    assert_ne!(
        plan_a.digest, plan_b.digest,
        "ZIR body edit must change plan digest"
    );
    assert_ne!(
        dump_loop_kernel_clif(&plan_a)?,
        dump_loop_kernel_clif(&plan_b)?,
        "ZIR body edit must change emitted CLIF"
    );
    assert_ne!(
        emit_loop_kernel_object(&plan_a, OptLevel::Speed)?,
        emit_loop_kernel_object(&plan_b, OptLevel::Speed)?,
        "ZIR body edit must change emitted PIC .o bytes"
    );

    let kern_a = compile_loop_kernel_jit(&plan_a, OptLevel::Speed)?;
    let kern_b = compile_loop_kernel_jit(&plan_b, OptLevel::Speed)?;
    let mut heap = RtHeap::new();
    let sentinels = vec![vec![2i64], vec![1i64]];
    let got_a = exec_direct_ring_jit(&kern_a, &mut heap, &sentinels, 12)?;
    let got_b = exec_direct_ring_jit(&kern_b, &mut heap, &sentinels, 12)?;
    let want_a = eval_direct_ring_body_ref(
        plan_a.body.as_ref().ok_or("missing body A")?,
        &sentinels,
        2,
        12,
    )?;
    let want_b = eval_direct_ring_body_ref(
        plan_b.body.as_ref().ok_or("missing body B")?,
        &sentinels,
        2,
        12,
    )?;
    assert_eq!(got_a, want_a);
    assert_eq!(got_b, want_b);
    assert_ne!(got_a, got_b);
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn stencil_1d_body_bound_nonlinear_failure_atom_and_div_by_zero_parity() -> TestRes {
    let mut interner = Interner::new();
    let (theta, frames) = sample_theta_and_frames(&interner, 1)?;
    let dep = LoopDependenceSpec::Stencil1D {
        width: 64,
        deps: vec![
            StencilDep1D { dt: 1, dx: -1 },
            StencilDep1D { dt: 1, dx: 0 },
            StencilDep1D { dt: 1, dx: 1 },
        ],
        weights: [1, 2, 1],
        divisor: 4,
        fail_threshold: None,
    };

    // Nonlinear stencil body with conditional failure atom `#77` when center == 99,
    // branchless Gamma select, and safe constant division + modulo.
    let (mod_nl, reg_nl) = build_body_module(&mut interner, "stencil_nl", 3, |b, r, p| {
        let c99 = emit_i64(b, r, 99)?;
        let is_bad = emit_p(b, r, PrimOp::Eq, &[p[1], c99], f_bool())?;

        let p3 = vec![ParamSpec::new(f_int()); 3];
        let p2 = vec![ParamSpec::new(f_int()); 2];
        let (br_ok, bp) = b.create_region(RegionKind::GammaBranch, &p3)?;
        let prod = emit_p(b, br_ok, PrimOp::Mul, &[bp[0], bp[2]], f_int())?;
        let sum = emit_p(b, br_ok, PrimOp::Add, &[prod, bp[1]], f_int())?;
        let c5 = emit_i64(b, br_ok, 5)?;
        let c3 = emit_i64(b, br_ok, 3)?;
        let c10 = emit_i64(b, br_ok, 10)?;
        let q = emit_p(b, br_ok, PrimOp::Div, &[sum, c5], f_int())?;
        let rem = emit_p(b, br_ok, PrimOp::Mod, &[sum, c3], f_int())?;
        let gt10 = emit_p(b, br_ok, PrimOp::Gt, &[q, c10], f_bool())?;
        let (sel_lo, sp_lo) = b.create_region(RegionKind::GammaBranch, &p2)?;
        let lo_res = emit_p(b, sel_lo, PrimOp::Add, &[sp_lo[0], sp_lo[1]], f_int())?;
        b.set_region_results(sel_lo, &[lo_res])?;
        let (sel_hi, sp_hi) = b.create_region(RegionKind::GammaBranch, &p2)?;
        let hi_res = emit_p(b, sel_hi, PrimOp::Sub, &[sp_hi[0], sp_hi[1]], f_int())?;
        b.set_region_results(sel_hi, &[hi_res])?;
        let (_, sel_out) =
            b.emit_gamma(br_ok, gt10, &[q, rem], &[sel_lo, sel_hi], &[f_int()], sp())?;
        b.set_region_results(br_ok, &[sel_out[0]])?;

        let (br_fail, _) = b.create_region(RegionKind::GammaBranch, &p3)?;
        let fail_a = emit_atom(b, br_fail, 77)?;
        b.set_region_results(br_fail, &[fail_a])?;

        let (_, gout) = b.emit_gamma(
            r,
            is_bad,
            &[p[0], p[1], p[2]],
            &[br_ok, br_fail],
            &[f_unk()],
            sp(),
        )?;
        Ok(gout[0])
    })?;

    let plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &mod_nl,
            region: reg_nl,
        },
        &theta,
        &frames,
        None,
        None,
        &dep,
        &interner,
    )?;
    let body = plan.body.as_ref().ok_or("missing stencil body")?;
    let kern = compile_loop_kernel_jit(&plan, OptLevel::Speed)?;

    let init: Vec<i64> = (0..64).map(|i| (i * 7 - 19) % 41).collect();
    let want = eval_stencil_1d_body_ref(body, &init, 4)?;
    let mut heap = RtHeap::new();
    for workers in [0usize, 1, 2, 4] {
        let sched = make_sched(workers)?;
        let got = exec_stencil_1d_jit(&kern, &mut heap, sched.as_ref(), &init, 4)?;
        assert_eq!(got, want, "1D stencil mismatch at workers={workers}");
        assert_eq!(heap.live_objects(), 0);
    }

    // Exercise `exec_stencil_1d_step_in_ring` with body-bound kernel AND zero leaks.
    let halo = StencilHalo1D {
        max_lookback: 1,
        left_halo: 1,
        right_halo: 1,
    };
    let mut ring = StencilRing1D::new(init.len(), 2, halo)?;
    let init_words: Vec<Word> = init.iter().map(|&v| Word::int(v)).collect();
    ring.push_initial_scalars(&mut heap, &init_words)?;
    let mut prev_buf = vec![0i64; init.len()];
    let mut next_buf = vec![0i64; init.len()];
    exec_stencil_1d_step_in_ring(
        &kern,
        &mut ring,
        &mut heap,
        None,
        &mut prev_buf,
        &mut next_buf,
    )?;
    let one_step_want = eval_stencil_1d_body_ref(body, &init, 1)?;
    let mut ring_got = Vec::with_capacity(init.len());
    for i in 0..init.len() {
        ring_got.push(
            ring.ring()
                .get_relative_ref(&heap, 1, i)?
                .as_int()
                .unwrap_or(i64::MIN),
        );
    }
    assert_eq!(ring_got, one_step_want);
    ring.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);

    // Deterministic leftmost failure atom across 1/2/4 workers (interior + both boundaries!).
    for fail_pos in [0usize, 17, 63] {
        let mut bad_init = init.clone();
        bad_init[fail_pos] = 99;
        if fail_pos + 10 < bad_init.len() {
            bad_init[fail_pos + 10] = 99;
        }
        let ref_err = eval_stencil_1d_body_ref(body, &bad_init, 1).unwrap_err();
        for workers in [0usize, 1, 2, 4] {
            let sched = make_sched(workers)?;
            let got_err =
                exec_stencil_1d_jit(&kern, &mut heap, sched.as_ref(), &bad_init, 1).unwrap_err();
            assert_eq!(got_err, ref_err, "fail_pos={fail_pos}, workers={workers}");
            assert_eq!(heap.live_objects(), 0);
        }
    }

    // Dynamic division-by-zero and `i64::MIN / -1` overflow guard parity!
    let div_dep = LoopDependenceSpec::Stencil1D {
        width: 6,
        deps: vec![
            StencilDep1D { dt: 1, dx: -1 },
            StencilDep1D { dt: 1, dx: 0 },
            StencilDep1D { dt: 1, dx: 1 },
        ],
        weights: [1, 2, 1],
        divisor: 4,
        fail_threshold: None,
    };
    let (mod_div, reg_div) = build_body_module(&mut interner, "stencil_div", 3, |b, r, p| {
        let sum = emit_p(b, r, PrimOp::Add, &[p[0], p[2]], f_int())?;
        emit_p(b, r, PrimOp::Div, &[sum, p[1]], f_unk())
    })?;
    let div_plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &mod_div,
            region: reg_div,
        },
        &theta,
        &frames,
        None,
        None,
        &div_dep,
        &interner,
    )?;
    let div_body = div_plan.body.as_ref().ok_or("missing div body")?;
    let div_kern = compile_loop_kernel_jit(&div_plan, OptLevel::Speed)?;
    let ok_in = vec![10, 2, 3, 4, 5, 6];
    assert_eq!(
        exec_stencil_1d_jit(&div_kern, &mut heap, None, &ok_in, 1)?,
        eval_stencil_1d_body_ref(div_body, &ok_in, 1)?
    );
    let zero_in = vec![10, 2, 0, 4, 5, 6];
    let z_ref = eval_stencil_1d_body_ref(div_body, &zero_in, 1).unwrap_err();
    assert_eq!(
        exec_stencil_1d_jit(&div_kern, &mut heap, None, &zero_in, 1).unwrap_err(),
        z_ref
    );
    let min_in = vec![i64::MIN, -1, 0, 2, 2, 2];
    let min_ref = eval_stencil_1d_body_ref(div_body, &min_in, 1).unwrap_err();
    assert_eq!(
        exec_stencil_1d_jit(&div_kern, &mut heap, None, &min_in, 1).unwrap_err(),
        min_ref
    );
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn wavefront_2d_and_parallel_patch_body_bound_parity_and_idx_binding() -> TestRes {
    let mut interner = Interner::new();
    let (theta, frames) = sample_theta_and_frames(&interner, 1)?;
    let wf_dep = LoopDependenceSpec::Wavefront2D {
        rows: 16,
        cols: 16,
        deps: vec![
            DpDep2D { di: 1, dj: 0 },
            DpDep2D { di: 0, dj: 1 },
            DpDep2D { di: 1, dj: 1 },
        ],
        tile_rows: 4,
        tile_cols: 4,
    };

    // Custom weighted 2D wavefront DP: ins=2, del=3, sub=(a==b ? 0 : 4)
    let (mod_wf, reg_wf) = build_body_module(&mut interner, "wf_custom", 7, |b, r, p| {
        let eq = emit_p(b, r, PrimOp::Eq, &[p[0], p[1]], f_bool())?;
        let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let c4 = emit_i64(b, br0, 4)?;
        b.set_region_results(br0, &[c4])?;
        let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let c0 = emit_i64(b, br1, 0)?;
        b.set_region_results(br1, &[c0])?;
        let (_, sub_cost) = b.emit_gamma(r, eq, &[], &[br0, br1], &[f_int()], sp())?;
        let d_cand = emit_p(b, r, PrimOp::Add, &[p[4], sub_cost[0]], f_int())?;
        let c3 = emit_i64(b, r, 3)?;
        let c2 = emit_i64(b, r, 2)?;
        let u_cand = emit_p(b, r, PrimOp::Add, &[p[2], c3], f_int())?;
        let l_cand = emit_p(b, r, PrimOp::Add, &[p[3], c2], f_int())?;

        let p2 = vec![ParamSpec::new(f_int()); 2];
        let u_le_l = emit_p(b, r, PrimOp::Le, &[u_cand, l_cand], f_bool())?;
        let (m1_f, m1_fp) = b.create_region(RegionKind::GammaBranch, &p2)?;
        b.set_region_results(m1_f, &[m1_fp[1]])?;
        let (m1_t, m1_tp) = b.create_region(RegionKind::GammaBranch, &p2)?;
        b.set_region_results(m1_t, &[m1_tp[0]])?;
        let (_, m1) = b.emit_gamma(
            r,
            u_le_l,
            &[u_cand, l_cand],
            &[m1_f, m1_t],
            &[f_int()],
            sp(),
        )?;

        let d_lt_m = emit_p(b, r, PrimOp::Lt, &[d_cand, m1[0]], f_bool())?;
        let (m2_f, m2_fp) = b.create_region(RegionKind::GammaBranch, &p2)?;
        b.set_region_results(m2_f, &[m2_fp[1]])?;
        let (m2_t, m2_tp) = b.create_region(RegionKind::GammaBranch, &p2)?;
        b.set_region_results(m2_t, &[m2_tp[0]])?;
        let (_, m2) = b.emit_gamma(r, d_lt_m, &[d_cand, m1[0]], &[m2_f, m2_t], &[f_int()], sp())?;
        Ok(m2[0])
    })?;

    let wf_plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &mod_wf,
            region: reg_wf,
        },
        &theta,
        &frames,
        None,
        None,
        &wf_dep,
        &interner,
    )?;
    let wf_kern = compile_loop_kernel_jit(&wf_plan, OptLevel::Speed)?;
    let wf_body = wf_plan.body.as_ref().ok_or("missing wf body")?;
    let want_wf = eval_wavefront_2d_body_ref(wf_body, b"kitten_zed", b"sitting_zed")?;
    for workers in [0usize, 1, 2, 4] {
        let sched = make_sched(workers)?;
        let got_wf =
            exec_edit_distance_jit(&wf_kern, sched.as_ref(), b"kitten_zed", b"sitting_zed")?;
        assert_eq!(got_wf, want_wf, "Wavefront2D mismatch at workers={workers}");
    }

    // ParallelPatch body using BOTH `val` (`p[0]`) and true element `idx` (`p[1]`) + failure atom!
    let (patch, _splice) = sample_patch_and_splice(&interner);
    let patch_dep = LoopDependenceSpec::ParallelPatch {
        len: 32,
        scale: 1,
        bias: 0,
        fail_on_val: None,
    };
    let (mod_pp, reg_pp) = build_body_module(&mut interner, "patch_idx", 2, |b, r, p| {
        let c42 = emit_i64(b, r, 42)?;
        let c13 = emit_i64(b, r, 13)?;
        let is_v = emit_p(b, r, PrimOp::Eq, &[p[0], c42], f_bool())?;
        let is_i = emit_p(b, r, PrimOp::Eq, &[p[1], c13], f_bool())?;
        let bad = emit_p(b, r, PrimOp::Or, &[is_v, is_i], f_bool())?;

        let p2 = vec![ParamSpec::new(f_int()); 2];
        let (ok_r, op) = b.create_region(RegionKind::GammaBranch, &p2)?;
        let sq = emit_p(b, ok_r, PrimOp::Mul, &[op[0], op[0]], f_int())?;
        let c3 = emit_i64(b, ok_r, 3)?;
        let ix3 = emit_p(b, ok_r, PrimOp::Mul, &[op[1], c3], f_int())?;
        let sum = emit_p(b, ok_r, PrimOp::Add, &[sq, ix3], f_int())?;
        b.set_region_results(ok_r, &[sum])?;

        let (fail_r, _) = b.create_region(RegionKind::GammaBranch, &p2)?;
        let fa = emit_atom(b, fail_r, 88)?;
        b.set_region_results(fail_r, &[fa])?;

        let (_, gout) = b.emit_gamma(r, bad, &[p[0], p[1]], &[ok_r, fail_r], &[f_unk()], sp())?;
        Ok(gout[0])
    })?;
    let pp_plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &mod_pp,
            region: reg_pp,
        },
        &theta,
        &frames,
        Some(&patch),
        None,
        &patch_dep,
        &interner,
    )?;
    let pp_kern = compile_loop_kernel_jit(&pp_plan, OptLevel::Speed)?;
    let pp_body = pp_plan.body.as_ref().ok_or("missing pp body")?;
    let ok_vals: Vec<i64> = (0..12).map(|i| i + 1).collect();
    let want_pp = eval_parallel_patch_body_ref(pp_body, &ok_vals)?;
    let mut heap = RtHeap::new();
    for workers in [0usize, 1, 2, 4] {
        let sched = make_sched(workers)?;
        let got_pp = exec_parallel_patch_jit(&pp_kern, &mut heap, sched.as_ref(), &ok_vals)?;
        assert_eq!(
            got_pp, want_pp,
            "ParallelPatch mismatch at workers={workers}"
        );
        assert_eq!(heap.live_objects(), 0);
    }

    // Index-based failure at idx == 13 across 1/2/4 workers proves true `idx` passes to body!
    let idx_fail_vals: Vec<i64> = (0..32).map(|i| i + 1).collect();
    let ref_fail = eval_parallel_patch_body_ref(pp_body, &idx_fail_vals).unwrap_err();
    assert_eq!(
        ref_fail,
        LoopGenError::Wavefront(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: 13,
            atom_id: 88,
        })
    );
    for workers in [0usize, 1, 2, 4] {
        let sched = make_sched(workers)?;
        let got_fail = exec_parallel_patch_jit(&pp_kern, &mut heap, sched.as_ref(), &idx_fail_vals)
            .unwrap_err();
        assert_eq!(
            got_fail, ref_fail,
            "idx failure mismatch at workers={workers}"
        );
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn loop_body_fail_closed_extraction_tamper_and_non_int_buffer_checks() -> TestRes {
    let mut interner = Interner::new();
    let (theta, frames) = sample_theta_and_frames(&interner, 1)?;
    let dep = LoopDependenceSpec::DirectRing { lookback: 1 };

    // 1. Wrong param count rejected.
    let (m_arity, r_arity) =
        build_body_module(&mut interner, "bad_arity", 3, |_b, _r, p| Ok(p[0]))?;
    assert!(matches!(
        extract_loop_body(&m_arity, r_arity, LoopBodyKind::DirectRing, &interner),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // 2. Unsupported node kind (`TupleMake`) rejected fail-closed.
    let (m_tup, r_tup) = build_body_module(&mut interner, "bad_tup", 4, |b, r, p| {
        emit_p(b, r, PrimOp::TupleMake, &[p[0], p[1]], f_unk())
    })?;
    assert!(matches!(
        extract_loop_body(&m_tup, r_tup, LoopBodyKind::DirectRing, &interner),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // 3. Dynamic division in non-fallible `DirectRing` rejected fail-closed.
    let (m_div, r_div) = build_body_module(&mut interner, "bad_div", 4, |b, r, p| {
        emit_p(b, r, PrimOp::Div, &[p[0], p[1]], f_int())
    })?;
    assert!(matches!(
        extract_loop_body(&m_div, r_div, LoopBodyKind::DirectRing, &interner),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // 4. Tampered `LoopBodyProgram` digest & instruction rejected by `compile_loop_kernel_jit`.
    let (m_ok, r_ok) = build_body_module(&mut interner, "ok_ring", 4, |b, r, p| {
        emit_p(b, r, PrimOp::Add, &[p[0], p[1]], f_int())
    })?;
    let mut plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &m_ok,
            region: r_ok,
        },
        &theta,
        &frames,
        None,
        None,
        &dep,
        &interner,
    )?;
    if let Some(body) = &mut plan.body {
        body.insts.push(BodyInst::ConstInt(999));
    }
    assert!(matches!(
        compile_loop_kernel_jit(&plan, OptLevel::Fast),
        Err(LoopGenError::DigestMismatch)
    ));

    // 5. Exercise `eval_loop_body_ref` unary & bitwise/comparison ops directly.
    let body_ops = LoopBodyProgram {
        kind: LoopBodyKind::ParallelPatch,
        param_count: 2,
        insts: vec![
            BodyInst::Param(0),
            BodyInst::Param(1),
            BodyInst::Un(BodyUnOp::Not, 0),
            BodyInst::Un(BodyUnOp::BitNot, 1),
            BodyInst::Bin(BodyBinOp::Ne, 0, 1),
            BodyInst::Bin(BodyBinOp::Ge, 0, 1),
            BodyInst::Bin(BodyBinOp::And, 4, 5),
            BodyInst::Bin(BodyBinOp::Xor, 6, 2),
            BodyInst::Select {
                cond: 7,
                then_val: 3,
                else_val: 0,
            },
        ],
        result_slot: 8,
        has_guard_fail: false,
        module_alpha_digest: zed_hash::Digest::ZERO,
        digest: zed_hash::Digest::ZERO,
    };
    assert_eq!(eval_loop_body_ref(&body_ops, &[5, 3])?, CellOutcome::Ok(!3));
    assert_eq!(eval_loop_body_ref(&body_ops, &[0, 3])?, CellOutcome::Ok(!3));

    // 6. Fail-closed non-int & failure-atom word detection in `StencilRing1D`!
    let s_dep = LoopDependenceSpec::Stencil1D {
        width: 4,
        deps: vec![
            StencilDep1D { dt: 1, dx: -1 },
            StencilDep1D { dt: 1, dx: 0 },
            StencilDep1D { dt: 1, dx: 1 },
        ],
        weights: [1, 2, 1],
        divisor: 4,
        fail_threshold: None,
    };
    let s_plan = classify_loop_exec_plan(&theta, &frames, None, None, &s_dep, &interner)?;
    let s_kern = compile_loop_kernel_jit(&s_plan, OptLevel::Fast)?;
    let mut heap = RtHeap::new();
    let halo = StencilHalo1D {
        max_lookback: 1,
        left_halo: 1,
        right_halo: 1,
    };
    let mut ring = StencilRing1D::new(4, 2, halo)?;
    let mut prev_buf = [0i64; 4];
    let mut next_buf = [0i64; 4];
    ring.push_initial_scalars(
        &mut heap,
        &[Word::int(1), Word::int(2), Word::atom(55), Word::int(4)],
    )?;
    let atom_err = exec_stencil_1d_step_in_ring(
        &s_kern,
        &mut ring,
        &mut heap,
        None,
        &mut prev_buf,
        &mut next_buf,
    )
    .unwrap_err();
    assert_eq!(
        atom_err,
        LoopGenError::Wavefront(WavefrontError::FailureAtom {
            wave: 0,
            cell_idx: 2,
            atom_id: 55,
        })
    );
    ring.push_initial_scalars(
        &mut heap,
        &[Word::int(1), Word::unit(), Word::int(3), Word::int(4)],
    )?;
    let unit_err = exec_stencil_1d_step_in_ring(
        &s_kern,
        &mut ring,
        &mut heap,
        None,
        &mut prev_buf,
        &mut next_buf,
    )
    .unwrap_err();
    assert!(matches!(unit_err, LoopGenError::InvalidSpec { .. }));
    ring.release_into(&mut heap)?;
    let fr = FrameRing::new(FrameRetention::FixedRing(1), 1)?;
    fr.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn body_bound_euclidean_div_and_positive_mod_match_full_jit_and_reject_neg_const_mod() -> TestRes {
    let mut interner = Interner::new();
    let atoms = zed_codegen::AtomTable::from_interner(&mut interner);
    let (theta, frames) = sample_theta_and_frames(&interner, 1)?;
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

    // 1. Dynamic Euclidean `Div` and positive Euclidean `Mod` in `Stencil1D`, cross-checked
    //    against BOTH `eval_loop_body_ref` AND full `JitModule::compile` execution!
    let run_full_jit =
        |m: &ZirModule, a: i64, b: i64| -> Result<zed_rt::CellOutcome<i64>, Box<dyn Error>> {
            let rc = zed_zir::plan_module_rc(m)?;
            let cfg = zed_codegen::JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: false,
                atoms,
            };
            let jit = zed_codegen::JitModule::compile(m, &rc, cfg)?;
            let mut ctx = zed_rt::RtContext::default();
            let wa = zed_rt::OwnedWord::int(a);
            let w1 = zed_rt::OwnedWord::int(1);
            let wb = zed_rt::OwnedWord::int(b);
            let out = jit.call_func_owned(m.entry.ok_or("entry")?, &mut ctx, &[&wa, &w1, &wb])?;
            let r = out.as_ref(&ctx.heap)?;
            let res = if let Some(n) = r.as_int() {
                zed_rt::CellOutcome::Ok(n)
            } else if let Some(aid) = r.as_atom() {
                zed_rt::CellOutcome::FailAtom(aid)
            } else {
                return Err("unexpected word kind".into());
            };
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0);
            Ok(res)
        };

    // Body uses `(left, center, right) -> left op right`; row `[a, 1, b, 1, 1]` evaluates `a op b` at cell 1.
    let (m_div, r_div) = build_body_module(&mut interner, "st_euclid_div", 3, |b, r, p| {
        emit_p(b, r, PrimOp::Div, &[p[0], p[2]], f_unk())
    })?;
    let p_div = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &m_div,
            region: r_div,
        },
        &theta,
        &frames,
        None,
        None,
        &st_dep,
        &interner,
    )?;
    let b_div = p_div.body.as_ref().ok_or("div body")?;
    let k_div = compile_loop_kernel_jit(&p_div, OptLevel::Fast)?;
    let mut heap = RtHeap::new();
    for (a, b, exp) in [(-7, 4, -2), (-7, -4, 2), (7, -4, -1), (7, 4, 1)] {
        assert_eq!(
            eval_loop_body_ref(b_div, &[a, 1, b])?,
            zed_rt::CellOutcome::Ok(exp)
        );
        assert_eq!(run_full_jit(&m_div, a, b)?, zed_rt::CellOutcome::Ok(exp));
        let row = vec![a, 1, b, 1, 1];
        assert_eq!(
            exec_stencil_1d_jit(&k_div, &mut heap, None, &row, 1)?,
            eval_stencil_1d_body_ref(b_div, &row, 1)?,
        );
        assert_eq!(
            exec_stencil_1d_jit(&k_div, &mut heap, None, &row, 1)?[1],
            exp
        );
    }
    // Unbounded `Div` (where `i64::MIN div -1` can overflow signed i64) MUST be rejected fail-closed!
    let mut ub = ModuleBuilder::new();
    let f_full_i64 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(i64::MIN), Int::from(i64::MAX)),
    ));
    let (ufid, ur, ups) = ub.begin_function(
        interner.intern("st_unbounded_div"),
        &[
            ParamSpec::new(f_full_i64.clone()),
            ParamSpec::new(f_full_i64.clone()),
            ParamSpec::new(f_full_i64),
        ],
        true,
        sp(),
    )?;
    ub.set_entry(ufid);
    let (_, ud) = ub.emit_prim(ur, PrimOp::Div, &[ups[0], ups[2]], f_unk(), sp())?;
    ub.set_region_results(ur, &[ud])?;
    let u_mod = ub.finish();
    assert!(matches!(
        extract_loop_body(&u_mod, ur, LoopBodyKind::Stencil1D, &interner),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    let (m_mod, r_mod) = build_body_module(&mut interner, "st_pos_mod", 3, |b, r, p| {
        emit_p(b, r, PrimOp::Mod, &[p[0], p[2]], f_unk())
    })?;
    let p_mod = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &m_mod,
            region: r_mod,
        },
        &theta,
        &frames,
        None,
        None,
        &st_dep,
        &interner,
    )?;
    let b_mod = p_mod.body.as_ref().ok_or("mod body")?;
    let k_mod = compile_loop_kernel_jit(&p_mod, OptLevel::Fast)?;
    for (a, b, exp) in [(-7, 4, 1), (-8, 4, 0), (7, 4, 3)] {
        assert_eq!(
            eval_loop_body_ref(b_mod, &[a, 1, b])?,
            zed_rt::CellOutcome::Ok(exp)
        );
        assert_eq!(run_full_jit(&m_mod, a, b)?, zed_rt::CellOutcome::Ok(exp));
        let row = vec![a, 1, b, 1, 1];
        assert_eq!(
            exec_stencil_1d_jit(&k_mod, &mut heap, None, &row, 1)?[1],
            exp
        );
    }
    for bad_b in [-4, -1, 0] {
        assert_eq!(
            eval_loop_body_ref(b_mod, &[7, 1, bad_b])?,
            zed_rt::CellOutcome::FailAtom(zed_rt::builtin_atom::DIV_BY_ZERO),
        );
        assert_eq!(
            run_full_jit(&m_mod, 7, bad_b)?,
            zed_rt::CellOutcome::FailAtom(atoms.div_by_zero),
        );
        let row = vec![7, 1, bad_b, 1, 1];
        assert_eq!(
            exec_stencil_1d_jit(&k_mod, &mut heap, None, &row, 1).unwrap_err(),
            LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave: 0,
                cell_idx: 1,
                atom_id: zed_rt::builtin_atom::DIV_BY_ZERO,
            }),
        );
    }

    // 2. Non-fallible `DirectRing` & `Wavefront2D` reject constant negative `Mod` (`x mod -4`),
    //    while accepting constant positive `Mod` (`x mod 4`) and negative `Div` (`x div -4`)!
    let (m_ring_neg_mod, r_rnm) =
        build_body_module(&mut interner, "ring_neg_mod", 4, |b, r, p| {
            let cm4 = emit_i64(b, r, -4)?;
            emit_p(b, r, PrimOp::Mod, &[p[0], cm4], f_int())
        })?;
    assert!(matches!(
        extract_loop_body(&m_ring_neg_mod, r_rnm, LoopBodyKind::DirectRing, &interner),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    let (m_wf_neg_mod, r_wnm) = build_body_module(&mut interner, "wf_neg_mod", 7, |b, r, p| {
        let cm4 = emit_i64(b, r, -4)?;
        emit_p(b, r, PrimOp::Mod, &[p[0], cm4], f_int())
    })?;
    assert!(matches!(
        extract_loop_body(&m_wf_neg_mod, r_wnm, LoopBodyKind::Wavefront2D, &interner),
        Err(LoopGenError::InvalidSpec { .. })
    ));
    let (m_ring_const_euclid, r_rce) =
        build_body_module(&mut interner, "ring_euclid", 4, |b, r, p| {
            let c4 = emit_i64(b, r, 4)?;
            let cm4 = emit_i64(b, r, -4)?;
            let d1 = emit_p(b, r, PrimOp::Div, &[p[0], cm4], f_int())?;
            let m1 = emit_p(b, r, PrimOp::Mod, &[p[0], c4], f_int())?;
            emit_p(b, r, PrimOp::Add, &[d1, m1], f_int())
        })?;
    let b_rce = extract_loop_body(
        &m_ring_const_euclid,
        r_rce,
        LoopBodyKind::DirectRing,
        &interner,
    )?;
    // (-7 div -4) + (-7 mod 4) = 2 + 1 = 3
    assert_eq!(
        eval_loop_body_ref(&b_rce, &[-7, 0, 0, 0])?,
        zed_rt::CellOutcome::Ok(3)
    );
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
