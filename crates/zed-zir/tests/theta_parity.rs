//! Exact semantic parity verification between un-lowered [`ThetaLoopPlan`]
//! reference evaluation (`eval_theta_plan_ref`) and lowered RVSDG `Theta`
//! ZIR execution (`eval_lowered_theta_zir`) across every stop, break, sentinel,
//! carry-forward, retention, and Law-15 key-only split regime (`R4-01a/gen-zir`).

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ThetaBreakTrigger, ThetaCheckpointSlot, ThetaError, ThetaEvalInput, ThetaExitReason,
    ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopKind, ThetaStopSpec, ThetaVal, ZirModule,
    ZirType, eval_lowered_theta_zir, eval_theta_plan_ref, lower_theta_plan_to_zir,
};

type TestResult = Result<(), Box<dyn Error>>;

fn assert_parity(
    module: &ZirModule,
    lowered: &zed_zir::ThetaLoweredIr,
    input: &ThetaEvalInput,
) -> Result<(zed_zir::ThetaEvalResult, zed_zir::ThetaEvalResult), Box<dyn Error>> {
    let ref_res = eval_theta_plan_ref(&lowered.plan, input)?;
    let zir_res = eval_lowered_theta_zir(module, lowered, input)?;
    assert_eq!(
        ref_res.steps_executed, zir_res.steps_executed,
        "steps mismatch"
    );
    assert_eq!(
        ref_res.final_gen_vars, zir_res.final_gen_vars,
        "gen_vars mismatch"
    );
    assert_eq!(
        ref_res.final_step_locals, zir_res.final_step_locals,
        "step_locals mismatch"
    );
    assert_eq!(
        ref_res.key_only_fam_outputs, zir_res.key_only_fam_outputs,
        "key_only_fam mismatch"
    );
    Ok((ref_res, zir_res))
}

fn build_multilevel_plan(
    interner: &mut Interner,
    has_while: bool,
    has_until: bool,
    enable_key_only: bool,
) -> ThetaLoopPlan {
    let skipped = interner.intern("skippedByBreak");
    let gen_vars = vec![
        ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FixedRing(2),
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("s")),
        },
        ThetaGenVarSpec {
            slot: 1,
            ty: ZirType::Int,
            local: false,
            carry_forward: true,
            max_lookback: 0,
            retention: ThetaRetentionSpec::FixedRing(2),
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("cf")),
        },
        ThetaGenVarSpec {
            slot: 2,
            ty: ZirType::Bool,
            local: false,
            carry_forward: false,
            max_lookback: 0,
            retention: ThetaRetentionSpec::FixedRing(2),
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("flag")),
        },
        ThetaGenVarSpec {
            slot: 3,
            ty: ZirType::Array(Box::new(ZirType::Int)),
            local: false,
            carry_forward: false,
            max_lookback: 0,
            retention: ThetaRetentionSpec::FixedRing(2),
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("hist")),
        },
    ];
    let step_locals = vec![
        ThetaStepLocalSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: Some(1),
            skippable: false,
            skipped_sentinel_atom: None,
            key_only: true,
            debug_name: Some(interner.intern("u1_a")),
        },
        ThetaStepLocalSpec {
            slot: 1,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: Some(2),
            skippable: true,
            skipped_sentinel_atom: Some(skipped),
            key_only: false,
            debug_name: Some(interner.intern("u2_b")),
        },
        ThetaStepLocalSpec {
            slot: 2,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: Some(3),
            skippable: true,
            skipped_sentinel_atom: Some(skipped),
            key_only: true,
            debug_name: Some(interner.intern("u3_c")),
        },
        ThetaStepLocalSpec {
            slot: 3,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: None,
            skippable: true,
            skipped_sentinel_atom: Some(skipped),
            key_only: false,
            debug_name: Some(interner.intern("post_d")),
        },
    ];
    let mut stops = Vec::new();
    if has_while {
        stops.push(ThetaStopSpec {
            kind: ThetaStopKind::WhileBefore,
            is_presburger: true,
            can_bubble_atom: false,
            reads_primed: false,
        });
    }
    if has_until {
        stops.push(ThetaStopSpec {
            kind: ThetaStopKind::UntilAfter,
            is_presburger: false,
            can_bubble_atom: false,
            reads_primed: true,
        });
    }
    let checkpoints = vec![
        ThetaCheckpointSlot {
            level: 1,
            break_count: 2,
            new_step_locals: vec![0],
            depends_on_levels: vec![],
            reads_primed: false,
        },
        ThetaCheckpointSlot {
            level: 2,
            break_count: 1,
            new_step_locals: vec![1],
            depends_on_levels: vec![1],
            reads_primed: false,
        },
        ThetaCheckpointSlot {
            level: 3,
            break_count: 1,
            new_step_locals: vec![2],
            depends_on_levels: vec![2],
            reads_primed: false,
        },
    ];
    let min_steps = if has_until && !has_while { 1 } else { 0 };
    let step_count = if enable_key_only {
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps,
            has_upper_bound: true,
        }
    } else {
        ThetaStepCountSpec::RuntimeTested { min_steps }
    };
    let key_only_split = if enable_key_only {
        ThetaKeyOnlySplit {
            enabled: true,
            key_only_slots: vec![0, 2],
            cryptosafe_padded_bound: Some(64),
        }
    } else {
        ThetaKeyOnlySplit::default()
    };
    ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        gen_vars,
        step_locals,
        stops,
        checkpoints,
        step_count,
        Some(2),
        key_only_split,
        true,
        None,
        Span::synthetic(),
        interner,
    )
}

#[test]
fn parity_while_zero_step_normal_and_multilevel_breaks() -> TestResult {
    let mut interner = Interner::new();
    let plan = build_multilevel_plan(&mut interner, true, true, true);
    let mut module = ZirModule::new();
    let lowered = lower_theta_plan_to_zir(&mut module, &plan, &mut interner)?;

    // 1. Zero-step `while` (bound = 0): sentinels returned, all step-locals = #outOfBounds.
    let mut inp = ThetaEvalInput::for_plan(&plan, 0);
    inp.init_gen_vars[0] = ThetaVal::Int(42);
    inp.init_gen_vars[1] = ThetaVal::Int(7);
    let (r0, _) = assert_parity(&module, &lowered, &inp)?;
    assert_eq!(r0.steps_executed, 0);
    assert_eq!(r0.exited_via, ThetaExitReason::WhileFalse);
    assert_eq!(r0.final_gen_vars[0], ThetaVal::Int(42));
    assert_eq!(r0.final_step_locals, vec![ThetaVal::OutOfBounds; 4]);
    assert!(r0.retained_frames.is_empty());

    // 2. Zero-step via while_limit = Some(0) with positive bound.
    let mut inp_wl0 = inp.clone();
    inp_wl0.bound = 10;
    inp_wl0.while_limit = Some(0);
    let (rw0, _) = assert_parity(&module, &lowered, &inp_wl0)?;
    assert_eq!(rw0.steps_executed, 0);
    assert_eq!(rw0.final_step_locals, vec![ThetaVal::OutOfBounds; 4]);

    // 3. Normal 5-step execution + carry_forward + HeapRc IntArray + key-only fam parity!
    let mut inp5 = ThetaEvalInput::for_plan(&plan, 5);
    inp5.init_gen_vars[0] = ThetaVal::Int(10);
    let (r5, _) = assert_parity(&module, &lowered, &inp5)?;
    assert_eq!(r5.steps_executed, 5);
    assert_eq!(
        r5.final_gen_vars[3],
        ThetaVal::IntArray(vec![0, 1, 2, 3, 4])
    );
    // Retention cap is FixedRing(2): last 2 frames (steps 3 and 4) retained.
    assert_eq!(r5.retained_frames.len(), 2);
    assert_eq!(r5.retained_frames[0].step, 3);
    assert_eq!(r5.retained_frames[1].step, 4);
    let fam = r5
        .key_only_fam_outputs
        .as_ref()
        .ok_or("expected fam outputs")?;
    assert_eq!(fam.len(), 5);
    // Final step (t = 4) key-only slots [0, 2] match sequential step-locals!
    assert_eq!(fam[4][0], r5.final_step_locals[0]);
    assert_eq!(fam[4][1], r5.final_step_locals[2]);

    // 4. Independent level-1 breaks (both level 1 and level 2 armed at t = 2 -> level 1 wins!).
    let mut inp_b1 = ThetaEvalInput::for_plan(&plan, 6);
    inp_b1.init_gen_vars[0] = ThetaVal::Int(100);
    inp_b1.break_triggers = vec![
        ThetaBreakTrigger { step: 2, level: 2 },
        ThetaBreakTrigger { step: 2, level: 1 },
        ThetaBreakTrigger { step: 0, level: 99 }, // invalid level ignored
    ];
    let (rb1, _) = assert_parity(&module, &lowered, &inp_b1)?;
    assert_eq!(rb1.steps_executed, 3); // frames 0, 1 committed; frame 2 broke
    assert_eq!(rb1.exited_via, ThetaExitReason::BreakLevel(1));
    // Gen vars retain frame 1's committed value (100 + (0+1) + (1+1) = 103; NOT frame 2's 106!).
    assert_eq!(rb1.final_gen_vars[0], ThetaVal::Int(103));
    assert_eq!(rb1.final_gen_vars[3], ThetaVal::IntArray(vec![0, 1]));
    // U_1 = {slot 0} computed; slots 1, 2, 3 are #skippedByBreak!
    assert_eq!(rb1.final_step_locals[0], ThetaVal::Int(20));
    assert_eq!(rb1.final_step_locals[1], ThetaVal::SkippedByBreak);
    assert_eq!(rb1.final_step_locals[2], ThetaVal::SkippedByBreak);
    assert_eq!(rb1.final_step_locals[3], ThetaVal::SkippedByBreak);

    // 5. Dependent level-2 break (`U_1 -> U_2` at t = 2): slots 0 & 1 computed, 2 & 3 skipped!
    let mut inp_b2 = ThetaEvalInput::for_plan(&plan, 6);
    inp_b2.init_gen_vars[0] = ThetaVal::Int(100);
    inp_b2.break_triggers = vec![ThetaBreakTrigger { step: 2, level: 2 }];
    let (rb2, _) = assert_parity(&module, &lowered, &inp_b2)?;
    assert_eq!(rb2.exited_via, ThetaExitReason::BreakLevel(2));
    assert_eq!(rb2.final_gen_vars[0], ThetaVal::Int(103));
    assert_eq!(rb2.final_step_locals[0], ThetaVal::Int(20));
    assert_eq!(rb2.final_step_locals[1], ThetaVal::Int(21 + 103));
    assert_eq!(rb2.final_step_locals[2], ThetaVal::SkippedByBreak);
    assert_eq!(rb2.final_step_locals[3], ThetaVal::SkippedByBreak);

    // 6. Dependent level-3 break at t = 1: slots 0, 1, 2 computed, slot 3 skipped!
    let mut inp_b3 = ThetaEvalInput::for_plan(&plan, 6);
    inp_b3.break_triggers = vec![ThetaBreakTrigger { step: 1, level: 3 }];
    let (rb3, _) = assert_parity(&module, &lowered, &inp_b3)?;
    assert_eq!(rb3.exited_via, ThetaExitReason::BreakLevel(3));
    assert_eq!(rb3.final_step_locals[3], ThetaVal::SkippedByBreak);
    assert!(matches!(rb3.final_step_locals[2], ThetaVal::Int(_)));

    // 7. `until` stops at t = 2 before `while_limit = Some(4)`.
    let mut inp_u = ThetaEvalInput::for_plan(&plan, 10);
    inp_u.while_limit = Some(4);
    inp_u.until_limit = Some(2);
    let (ru, _) = assert_parity(&module, &lowered, &inp_u)?;
    assert_eq!(ru.steps_executed, 3);
    assert_eq!(ru.exited_via, ThetaExitReason::UntilTrue);

    // 8. `while_limit = Some(2)` stops before `until_limit = Some(5)`.
    let mut inp_w = ThetaEvalInput::for_plan(&plan, 10);
    inp_w.while_limit = Some(2);
    inp_w.until_limit = Some(5);
    let (rw, _) = assert_parity(&module, &lowered, &inp_w)?;
    assert_eq!(rw.steps_executed, 2);
    assert_eq!(rw.exited_via, ThetaExitReason::WhileFalse);
    Ok(())
}

#[test]
fn parity_until_only_runs_at_least_one_step_and_guard_atoms() -> TestResult {
    let mut interner = Interner::new();
    let plan = build_multilevel_plan(&mut interner, false, true, false);
    let mut module = ZirModule::new();
    let lowered = lower_theta_plan_to_zir(&mut module, &plan, &mut interner)?;

    // `until`-only ALWAYS runs >= 1 step even when bound == 0 or until_limit == Some(0)!
    let mut inp = ThetaEvalInput::for_plan(&plan, 0);
    inp.until_limit = Some(0);
    let (r1, _) = assert_parity(&module, &lowered, &inp)?;
    assert_eq!(r1.steps_executed, 1);
    assert_eq!(r1.exited_via, ThetaExitReason::UntilTrue);
    assert_eq!(r1.final_gen_vars[0], ThetaVal::Int(1));

    // Atom-yielding guards in reference semantics (§4.3):
    // - WhileBefore at t = 1 stops with 1 frame (no frame 1), loop value = #atom.
    let plan_w = build_multilevel_plan(&mut interner, true, true, false);
    let mut inp_wa = ThetaEvalInput::for_plan(&plan_w, 5);
    inp_wa.guard_atom = Some((ThetaStopKind::WhileBefore, 1, 77));
    let r_wa = eval_theta_plan_ref(&plan_w, &inp_wa)?;
    assert_eq!(r_wa.steps_executed, 1);
    assert_eq!(r_wa.exited_via, ThetaExitReason::GuardAtom(77));
    assert_eq!(r_wa.bubbled_atom, Some(77));

    // - UntilAfter at t = 1 completes frame 1 (`steps == 2`), loop value = #atom.
    let mut inp_ua = ThetaEvalInput::for_plan(&plan_w, 5);
    inp_ua.guard_atom = Some((ThetaStopKind::UntilAfter, 1, 88));
    let r_ua = eval_theta_plan_ref(&plan_w, &inp_ua)?;
    assert_eq!(r_ua.steps_executed, 2);
    assert_eq!(r_ua.exited_via, ThetaExitReason::GuardAtom(88));
    assert_eq!(r_ua.bubbled_atom, Some(88));

    // Negative controls: mismatched init_gen_vars length and max_steps overflow.
    let mut bad_inp = ThetaEvalInput::for_plan(&plan, 5);
    bad_inp.init_gen_vars.pop();
    assert!(matches!(
        eval_theta_plan_ref(&plan, &bad_inp),
        Err(ThetaError::Eval { .. })
    ));
    assert!(matches!(
        eval_lowered_theta_zir(&module, &lowered, &bad_inp),
        Err(ThetaError::Eval { .. })
    ));

    let mut oob_steps = ThetaEvalInput::for_plan(&plan, 50);
    oob_steps.max_steps = 3;
    assert!(matches!(
        eval_theta_plan_ref(&plan, &oob_steps),
        Err(ThetaError::Eval { .. })
    ));
    assert!(matches!(
        eval_lowered_theta_zir(&module, &lowered, &oob_steps),
        Err(ThetaError::Eval { .. })
    ));

    // FullHistory + InPlaceZero retention coverage in eval_theta_plan_ref.
    let full_plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 0,
            retention: ThetaRetentionSpec::FullHistory,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(4),
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        &interner,
    );
    let r_full = eval_theta_plan_ref(&full_plan, &ThetaEvalInput::for_plan(&full_plan, 4))?;
    assert_eq!(r_full.retained_frames.len(), 4);
    assert_eq!(r_full.exited_via, ThetaExitReason::StepBound);

    // 0-gen-var / 0-step-local parity (exercises ConstVal::Unit and empty unpackers).
    let empty_plan = ThetaLoopPlan::new(
        ThetaLoopKind::ForParallelFam,
        vec![],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(3),
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        &interner,
    );
    let mut m_empty = ZirModule::new();
    let l_empty = lower_theta_plan_to_zir(&mut m_empty, &empty_plan, &mut interner)?;
    let (re, _) = assert_parity(
        &m_empty,
        &l_empty,
        &ThetaEvalInput::for_plan(&empty_plan, 3),
    )?;
    assert_eq!(re.steps_executed, 3);
    assert!(re.final_gen_vars.is_empty());
    assert!(re.final_step_locals.is_empty());

    // Malformed-ZIR negative controls for `eval_lowered_theta_zir`.
    let plan_w2 = build_multilevel_plan(&mut interner, true, true, true);
    let mut m_base = ZirModule::new();
    let l_base = lower_theta_plan_to_zir(&mut m_base, &plan_w2, &mut interner)?;
    let inp_ok = ThetaEvalInput::for_plan(&plan_w2, 2);

    // 1. driver_fn returns Int instead of Tuple.
    let mut m_non_tup = m_base.clone();
    let drv_body = m_non_tup.funcs.get(l_base.driver_fn).map(|f| f.body);
    if let Some(body_rid) = drv_body {
        let p0 = m_non_tup.regions.get(body_rid).map(|r| r.params[0]);
        if let (Some(p0), Some(reg)) = (p0, m_non_tup.regions.get_mut(body_rid)) {
            reg.results = vec![p0];
        }
    }
    assert!(eval_lowered_theta_zir(&m_non_tup, &l_base, &inp_ok).is_err());

    // 2. driver_fn returns 2-tuple (arity != 3) and 3-tuple with Bool steps.
    let mut m_arity = m_base.clone();
    for idx in 0..m_arity.nodes.len() {
        let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(node) = m_arity.nodes.get_mut(nid)
            && matches!(
                node.kind,
                zed_zir::NodeKind::Prim(zed_zir::PrimOp::TupleMake)
            )
            && node.inputs.len == 3
        {
            node.inputs.len = 2;
        }
    }
    assert!(eval_lowered_theta_zir(&m_arity, &l_base, &inp_ok).is_err());

    let mut m_bad_steps = m_base.clone();
    let bool_vid = m_bad_steps.values.iter_enumerated().find_map(|(vid, _)| {
        m_bad_steps
            .edge_fact(vid)
            .is_some_and(|f| matches!(f.ty, ZirType::Bool))
            .then_some(vid)
    });
    if let Some(bvid) = bool_vid {
        for idx in 0..m_bad_steps.nodes.len() {
            let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
            if let Some(node) = m_bad_steps.nodes.get(nid)
                && matches!(
                    node.kind,
                    zed_zir::NodeKind::Prim(zed_zir::PrimOp::TupleMake)
                )
                && node.inputs.len == 3
            {
                let start = node.inputs.start as usize;
                if let Some(slot) = m_bad_steps.value_pool.get_mut(start) {
                    *slot = bvid;
                }
            }
        }
        assert!(eval_lowered_theta_zir(&m_bad_steps, &l_base, &inp_ok).is_err());
    }

    // 3. key_only_fam_fn returns non-Array.
    if let Some(fam_fid) = l_base.key_only_fam_fn {
        let mut m_bad_fam = m_base.clone();
        if let Some(fam_body) = m_bad_fam.funcs.get(fam_fid).map(|f| f.body) {
            let t0 = m_bad_fam.regions.get(fam_body).map(|r| r.params[0]);
            if let (Some(t0), Some(reg)) = (t0, m_bad_fam.regions.get_mut(fam_body)) {
                reg.results = vec![t0];
            }
        }
        assert!(eval_lowered_theta_zir(&m_bad_fam, &l_base, &inp_ok).is_err());
    }

    // 4. ThetaBody result[0] is not Bool.
    let mut m_bad_theta = m_base.clone();
    let t0 = m_bad_theta
        .regions
        .get(l_base.theta_body)
        .map(|r| r.params[0]);
    if let (Some(t0), Some(reg)) = (t0, m_bad_theta.regions.get_mut(l_base.theta_body)) {
        reg.results[0] = t0;
    }
    assert!(eval_lowered_theta_zir(&m_bad_theta, &l_base, &inp_ok).is_err());

    // 5. Gamma predicate is not Bool.
    let mut m_bad_gamma = m_base.clone();
    if let Some(body_rid) = drv_body
        && let Some(p0) = m_bad_gamma.regions.get(body_rid).map(|r| r.params[0])
    {
        for idx in 0..m_bad_gamma.nodes.len() {
            let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
            if let Some(node) = m_bad_gamma.nodes.get(nid)
                && matches!(node.kind, zed_zir::NodeKind::Gamma { .. })
            {
                let start = node.inputs.start as usize;
                if let Some(slot) = m_bad_gamma.value_pool.get_mut(start) {
                    *slot = p0;
                }
                break;
            }
        }
        assert!(eval_lowered_theta_zir(&m_bad_gamma, &l_base, &inp_ok).is_err());
    }

    // 6. Unsupported node kind (`NodeKind::Apply`) inside driver_fn.
    let mut m_unsup = m_base.clone();
    for idx in 0..m_unsup.nodes.len() {
        let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(node) = m_unsup.nodes.get_mut(nid)
            && matches!(node.kind, zed_zir::NodeKind::Prim(_))
        {
            node.kind = zed_zir::NodeKind::Apply {
                target: zed_zir::ApplyTarget::Direct(l_base.driver_fn),
            };
            break;
        }
    }
    assert!(eval_lowered_theta_zir(&m_unsup, &l_base, &inp_ok).is_err());

    // 7. Additional corrupt-ZIR paths: unbound result/input, bad const/prim, gamma/theta arity, bad tuple fields.
    let bad_vid = zed_zir::ValueId(999_999);
    if let Some(body_rid) = drv_body {
        let mut m_ub = m_base.clone();
        if let Some(reg) = m_ub.regions.get_mut(body_rid) {
            reg.results = vec![bad_vid];
        }
        assert!(eval_lowered_theta_zir(&m_ub, &l_base, &inp_ok).is_err());
    }
    // ThetaBody returns extra carried val (triggers bind_region_params mismatch on cont==true) & Theta outputs len==0 on cont==false.
    let mut m_th_rep = m_base.clone();
    if let Some(reg) = m_th_rep.regions.get_mut(l_base.theta_body)
        && let Some(&r0) = reg.results.first()
    {
        reg.results.push(r0);
    }
    assert!(eval_lowered_theta_zir(&m_th_rep, &l_base, &inp_ok).is_err());

    let mut m_th_out = m_base.clone();
    if let Some(tn) = m_th_out.nodes.get_mut(l_base.theta_node) {
        tn.outputs.len = 0;
    }
    assert!(
        eval_lowered_theta_zir(&m_th_out, &l_base, &ThetaEvalInput::for_plan(&plan_w2, 1)).is_err()
    );

    // Gamma output len==0, Gamma unbound fwd arg, and Gamma branch param mismatch.
    for mode in 0..3 {
        let mut mg = m_base.clone();
        for idx in 0..mg.nodes.len() {
            let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
            if let Some(node) = mg.nodes.get_mut(nid)
                && let zed_zir::NodeKind::Gamma { branches } = node.kind
            {
                if mode == 0 {
                    node.outputs.len = 0;
                } else if mode == 1 {
                    let s = node.inputs.start as usize + 1;
                    if let Some(slot) = mg.value_pool.get_mut(s) {
                        *slot = bad_vid;
                    }
                } else if let Some(brs) = mg.gamma_branches(branches).map(|s| s.to_vec()) {
                    for br in brs {
                        if let Some(r) = mg.regions.get_mut(br) {
                            let _ = r.params.pop();
                        }
                    }
                }
                break;
            }
        }
        assert!(eval_lowered_theta_zir(&mg, &l_base, &inp_ok).is_err());
    }

    // Theta unbound input & ThetaBody param count mismatch.
    let mut m_th_in = m_base.clone();
    if let Some(tn) = m_th_in.nodes.get(l_base.theta_node) {
        let s = tn.inputs.start as usize;
        if let Some(slot) = m_th_in.value_pool.get_mut(s) {
            *slot = bad_vid;
        }
    }
    assert!(eval_lowered_theta_zir(&m_th_in, &l_base, &inp_ok).is_err());

    let mut m_th_pm = m_base.clone();
    if let Some(r) = m_th_pm.regions.get_mut(l_base.theta_body) {
        let _ = r.params.pop();
    }
    assert!(eval_lowered_theta_zir(&m_th_pm, &l_base, &inp_ok).is_err());

    // Bad ConstVal, unbound Prim input, unsupported PrimOp, and bad gen_state/locals_buf slots in result tuple.
    let mut m_bad_c = m_base.clone();
    if let Some(c0) = m_bad_c.consts.get_mut(zed_zir::ConstId(0)) {
        *c0 = zed_zir::ConstVal::Str("bad".to_owned());
    }
    assert!(eval_lowered_theta_zir(&m_bad_c, &l_base, &inp_ok).is_err());

    let mut m_bad_pin = m_base.clone();
    for idx in 0..m_bad_pin.nodes.len() {
        let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(node) = m_bad_pin.nodes.get(nid)
            && matches!(node.kind, zed_zir::NodeKind::Prim(_))
            && node.inputs.len > 0
        {
            let s = node.inputs.start as usize;
            if let Some(slot) = m_bad_pin.value_pool.get_mut(s) {
                *slot = bad_vid;
            }
            break;
        }
    }
    assert!(eval_lowered_theta_zir(&m_bad_pin, &l_base, &inp_ok).is_err());

    let mut m_bad_pop = m_base.clone();
    for idx in 0..m_bad_pop.nodes.len() {
        let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(node) = m_bad_pop.nodes.get_mut(nid)
            && matches!(node.kind, zed_zir::NodeKind::Prim(_))
        {
            node.kind = zed_zir::NodeKind::Prim(zed_zir::PrimOp::Sub);
            break;
        }
    }
    assert!(eval_lowered_theta_zir(&m_bad_pop, &l_base, &inp_ok).is_err());

    if let Some(body_rid) = drv_body
        && let Some(p0) = m_base.regions.get(body_rid).map(|r| r.params[0])
    {
        for field in [1usize, 2usize] {
            let mut m_f = m_base.clone();
            for idx in 0..m_f.nodes.len() {
                let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
                if let Some(node) = m_f.nodes.get(nid)
                    && matches!(
                        node.kind,
                        zed_zir::NodeKind::Prim(zed_zir::PrimOp::TupleMake)
                    )
                    && node.inputs.len == 3
                {
                    let s = node.inputs.start as usize + field;
                    if let Some(slot) = m_f.value_pool.get_mut(s) {
                        *slot = p0;
                    }
                }
            }
            assert!(eval_lowered_theta_zir(&m_f, &l_base, &inp_ok).is_err());
        }
    }

    // 8. key_only_fam_fn invalid FuncId, non-scalar element in fam array, and Const/Prim output arity mismatch.
    let mut l_bad_fam_id = l_base.clone();
    l_bad_fam_id.key_only_fam_fn = Some(zed_zir::FuncId(999));
    assert!(eval_lowered_theta_zir(&m_base, &l_bad_fam_id, &inp_ok).is_err());

    if let Some(fam_fid) = l_base.key_only_fam_fn {
        let mut m_fam_tup = m_base.clone();
        if let Some(fam_body) = m_fam_tup.funcs.get(fam_fid).map(|f| f.body)
            && let Some(nodes) = m_fam_tup.regions.get(fam_body).map(|r| r.nodes.clone())
        {
            for nid in nodes {
                if let Some(node) = m_fam_tup.nodes.get_mut(nid)
                    && matches!(node.kind, zed_zir::NodeKind::Prim(zed_zir::PrimOp::Mul))
                {
                    node.kind = zed_zir::NodeKind::Prim(zed_zir::PrimOp::TupleMake);
                    break;
                }
            }
            // Also make the outer Add pass through by replacing Add with TupleMake so ArrayMake gets a Tuple elem.
            for nid in m_fam_tup
                .regions
                .get(fam_body)
                .map(|r| r.nodes.clone())
                .unwrap_or_default()
            {
                if let Some(node) = m_fam_tup.nodes.get_mut(nid)
                    && matches!(node.kind, zed_zir::NodeKind::Prim(zed_zir::PrimOp::Add))
                {
                    node.kind = zed_zir::NodeKind::Prim(zed_zir::PrimOp::TupleMake);
                }
            }
        }
        assert!(eval_lowered_theta_zir(&m_fam_tup, &l_base, &inp_ok).is_err());
    }

    let mut m_const_out = m_base.clone();
    for idx in 0..m_const_out.nodes.len() {
        let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(node) = m_const_out.nodes.get_mut(nid)
            && matches!(node.kind, zed_zir::NodeKind::Const(_))
        {
            node.outputs.len = 0;
            break;
        }
    }
    assert!(eval_lowered_theta_zir(&m_const_out, &l_base, &inp_ok).is_err());

    let mut m_prim_out = m_base;
    for idx in 0..m_prim_out.nodes.len() {
        let nid = zed_zir::NodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(node) = m_prim_out.nodes.get_mut(nid)
            && matches!(node.kind, zed_zir::NodeKind::Prim(_))
        {
            node.outputs.len = 0;
            break;
        }
    }
    assert!(eval_lowered_theta_zir(&m_prim_out, &l_base, &inp_ok).is_err());
    Ok(())
}
