//! Adversarial and failure-as-data controls for `R4-01b/gen-parity`:
//! missing boundary sentinels, forward reads, cyclic dependences, `break;`
//! checkpoint preservation, sticky failure atoms across `patch`/`splice`,
//! lazy `FunctionPatchOverlay` non-forcing, and surface 4-way recovery.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_check::elab::{LoweredGenUnit, lower_gen_checked};
use zed_check::{
    E_GEN_FORWARD_READ, E_GEN_MISSING_BOUNDARY, E_GEN_PRIMED_READ, check_module_source,
};
use zed_codegen::{
    LoopDependenceSpec, LoopGenError, OptLevel, classify_loop_exec_plan, compile_loop_kernel_jit,
    eval_parallel_patch_ref, eval_stencil_1d_ref, exec_parallel_patch_jit, exec_stencil_1d_jit,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_rt::{
    DpDep2D, EditOp, EditRank, FrameRetention, FrameRing, FrameRingError, FunctionPatchOverlay,
    HeapEditOp, HeapIndexEdit, HeapKeyedEdit, HeapUpdateFn, HeartbeatConfig, HeartbeatScheduler,
    KeyedEdit, OwnedWord, PATCH_ATOM_EXISTS, PATCH_ATOM_MISSING, PATCH_ATOM_OUT_OF_BOUNDS,
    PatchAtoms, PatchValue, RankPatchOutcome, RtError, RtHeap, SpliceOutcome, StencilDep1D,
    UpdateFn, WavefrontError, Word, patch_pmap_owned, patch_pvec_owned, plan_wavefront_skew_2d,
    splice_pvec_owned, validate_stencil_deps_1d,
};
use zed_span::{FileId, Span};
use zed_zir::{
    FrameAccessKind, FrameEvalInput, FrameEvalVal, FrameWindowPlan, PatchDomainPrune,
    PatchEditSpec, PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal, PatchKeyPresence,
    PatchOpKind, PatchPlan, PatchTargetKind, PatchUpdateOp, SplicePlan, ThetaGenVarSpec,
    ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec,
    ThetaStopKind, ThetaStopSpec, ZirModule, ZirType, eval_frame_plan_ref, eval_lowered_frame_zir,
    eval_lowered_patch_zir, eval_patch_plan, eval_splice_plan, lower_frame_window_to_zir,
    lower_splice_plan_to_zir,
};

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy)]
enum IntHeapOp {
    Add(i64),
    Fail(u32),
}

impl HeapUpdateFn for IntHeapOp {
    fn apply_heap_update(&self, _heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        let cur = old.as_int().unwrap_or(0);
        match *self {
            Self::Add(d) => Ok(OwnedWord::int(cur.wrapping_add(d))),
            Self::Fail(atom) => Ok(OwnedWord::atom(atom)),
        }
    }
}

#[derive(Clone, Copy)]
struct AddPure(i64);

impl UpdateFn<i64> for AddPure {
    fn apply_update(&self, old: &i64) -> PatchValue<i64> {
        PatchValue::Ok(old.wrapping_add(self.0))
    }
}

fn lower_gen_source(src: &str) -> Result<(LoweredGenUnit, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors for:\n{src}\n{:?}",
        parsed.errors
    );
    assert!(
        !typed.has_errors(),
        "type errors for:\n{src}\n{:#?}",
        typed.diags
    );
    let lowered = lower_gen_checked(&parsed.arena, &resolved, &typed, &interner)?;
    Ok((lowered, interner))
}

fn assert_gen_check_code(src: &str, expected_code: &str) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors for:\n{src}\n{:?}",
        parsed.errors
    );
    let hit = typed
        .diags
        .as_slice()
        .iter()
        .any(|d| d.code == expected_code);
    assert!(
        hit,
        "expected diagnostic `{expected_code}` for:\n{src}\ngot: {:#?}",
        typed.diags
    );
}

fn assert_4way_parity(tag: &str, src: &str, want_canon: &str) -> TestResult {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want_canon);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn r4_generations_adversarial_and_failure_as_data_controls() -> TestResult {
    // 1. Missing boundary sentinel rejection (surface `gen-check` + `FrameRing` `#outOfBounds`).
    assert_gen_check_code(
        "f(n: int) = { local walk = loop t { initial p = 1; while t < n; prev2 = walk::frames[t - 2].p; p' = p + prev2; }; walk };",
        E_GEN_MISSING_BOUNDARY,
    );
    let mut heap = RtHeap::new();
    let mut ring = FrameRing::new(FrameRetention::FixedRing(2), 1)?;
    ring.push_scalars(&mut heap, &[Word::int(42)])?;
    assert!(matches!(
        ring.get_lookback_with_sentinels(2),
        Err(FrameRingError::OutOfBounds { .. })
    ));
    ring.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);

    // 2. Forward-read (`t + 1`) rejection (surface `gen-check` + `validate_stencil_deps_1d`).
    assert_gen_check_code(
        "f(n: int) = { local walk = loop t { initial p = 0; while t < n; fut = walk::frames[t + 1].p; p' = p + fut; }; walk };",
        E_GEN_FORWARD_READ,
    );
    assert!(matches!(
        validate_stencil_deps_1d(&[StencilDep1D { dt: -1, dx: 0 }]),
        Err(WavefrontError::NonPositiveTimeDependence { dt: -1, dx: 0 })
    ));

    // 3. Cyclic dependence rejection (surface `gen-check` + 1D stencil `dt == 0` + 2D DP cycle).
    assert_gen_check_code(
        "f() = loop { initial x = 0; x' = x + 1; y = x' + 1; until x' > 10; };",
        E_GEN_PRIMED_READ,
    );
    assert!(matches!(
        validate_stencil_deps_1d(&[StencilDep1D { dt: 0, dx: -1 }]),
        Err(WavefrontError::NonPositiveTimeDependence { dt: 0, dx: -1 })
    ));
    assert!(matches!(
        plan_wavefront_skew_2d(&[DpDep2D { di: 0, dj: 0 }], 4, 4),
        Err(WavefrontError::IllegalDpDependence { di: 0, dj: 0 })
    ));
    assert!(matches!(
        plan_wavefront_skew_2d(&[DpDep2D { di: -1, dj: 2 }], 4, 4),
        Err(WavefrontError::IllegalDpDependence { di: -1, dj: 2 })
    ));

    // 4. `break;` checkpoint (`U_k`) preservation: broken step is NOT committed!
    let mut interner = Interner::new();
    let (break_unit, mut b_int) = lower_gen_source(
        "f(n: int) = { local s = loop t { while t < n; initial x = 10; if x >= 15 { break; }; x' = x + 2; }; (s.x, s::len) };",
    )?;
    let b_plan = FrameWindowPlan::from_theta_plan(
        &break_unit.theta_plans[0].1,
        &[(
            0,
            FrameAccessKind::RelativeLookback { dist: 1 },
            1,
            Span::synthetic(),
        )],
        &b_int,
    )?;
    let (bmod, b_lowered) = lower_frame_window_to_zir(&b_plan, &mut b_int)?;
    let b_in = FrameEvalInput {
        n_steps: 10,
        init_seed: 10,
        break_at: Some(3),
        sentinels: vec![],
        slice_k: 2,
    };
    let b_res = eval_frame_plan_ref(&b_plan, &b_in)?;
    assert_eq!(
        b_res,
        eval_lowered_frame_zir(&bmod, &b_lowered, &b_plan, &b_in)?
    );
    assert_eq!(b_res.total_committed, 3);
    assert_eq!(b_res.access_results[0], FrameEvalVal::Int(b_res.latest[0]));

    // 5. Sticky failure-atom preservation across `patch`/`splice` (`#exists`, `#missing`, `#outOfBounds`,
    //    updater failure atom, lazy `FunctionPatchOverlay` non-forcing of divergent base keys, `live_objects() == 0`)!
    let splice_fail_plan = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(3),
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: true,
            may_emit_oob: true,
        },
        vec![
            PatchEditSpec::update(
                0,
                1,
                0,
                PatchUpdateOp::EmitFailureAtom(0xE001),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::insert(1, 3, 1, 99, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &interner,
    );
    let mut smod = ZirModule::new();
    let lowered_s = lower_splice_plan_to_zir(&mut smod, &splice_fail_plan, &mut interner)?;
    let s_in = PatchEvalInput::RankArray(vec![
        PatchEvalVal::Int(10),
        PatchEvalVal::Int(20),
        PatchEvalVal::Int(30),
    ]);
    let atoms_eval = PatchEvalAtoms::canonical();
    let s_ref = eval_splice_plan(&splice_fail_plan, &s_in, atoms_eval)?;
    let s_vm = eval_lowered_patch_zir(&smod, &lowered_s, &s_in, atoms_eval)?;
    assert_eq!(s_ref, s_vm);
    assert_eq!(
        s_ref,
        PatchEvalResult::RankArray(vec![
            PatchEvalVal::Int(10),
            PatchEvalVal::Atom(0xE001),
            PatchEvalVal::Int(30),
            PatchEvalVal::Int(99),
        ])
    );

    // Mirror sticky updater failure atom & OOB in `zed-rt::splice_pvec_owned` & `patch_pvec_owned` (`live_objects() == 0`).
    let base_items = [OwnedWord::int(10), OwnedWord::int(20), OwnedWord::int(30)];
    let base_refs: Vec<&OwnedWord> = base_items.iter().collect();
    let base_vec = heap.alloc_pvec_owned(&base_refs)?;
    let v99 = OwnedWord::int(99);
    let sp_out = splice_pvec_owned(
        &mut heap,
        &base_vec,
        &[
            HeapIndexEdit {
                index: 1,
                rank: EditRank(0),
                op: HeapEditOp::Update(IntHeapOp::Fail(0xE001)),
            },
            HeapIndexEdit {
                index: 3,
                rank: EditRank(1),
                op: HeapEditOp::Insert(&v99),
            },
        ],
        PatchAtoms::default(),
    )?;
    let SpliceOutcome::Applied(sp_vec) = sp_out else {
        return Err("expected Applied splice outcome".into());
    };
    let sp_words = heap.inspect_pvec_items(sp_vec.as_ref(&heap)?)?;
    assert_eq!(sp_words.len(), 4);
    assert_eq!(sp_words[1].as_atom(), Some(0xE001));
    assert_eq!(sp_words[3].as_int(), Some(99));
    heap.release(sp_vec)?;

    // Out-of-bounds patch returns `#outOfBounds` cleanly without leaking.
    let oob_out = patch_pvec_owned(
        &mut heap,
        &base_vec,
        &[HeapIndexEdit::<IntHeapOp> {
            index: 9,
            rank: EditRank(0),
            op: HeapEditOp::Set(&v99),
        }],
        PatchAtoms::default(),
    )?;
    assert!(matches!(
        oob_out,
        RankPatchOutcome::OutOfBounds(PATCH_ATOM_OUT_OF_BOUNDS)
    ));
    heap.release(base_vec)?;

    // Sticky `#exists` / `#missing` in `patch_pmap_owned` + lazy `FunctionPatchOverlay` non-forcing!
    let k1 = OwnedWord::int(1);
    let k2 = OwnedWord::int(2);
    let v1 = OwnedWord::int(10);
    let m0 = heap.alloc_pmap_owned(&[(&k1, &v1)])?;
    let m_sticky = patch_pmap_owned(
        &mut heap,
        &m0,
        &[
            HeapKeyedEdit {
                key: &k1,
                rank: EditRank(0),
                op: HeapEditOp::Insert(&v99),
            },
            HeapKeyedEdit {
                key: &k2,
                rank: EditRank(1),
                op: HeapEditOp::Update(IntHeapOp::Add(1)),
            },
        ],
        PatchAtoms::default(),
    )?;
    let sticky_entries = heap.inspect_pmap_entries(m_sticky.as_ref(&heap)?)?;
    assert_eq!(sticky_entries[0].1.as_atom(), Some(PATCH_ATOM_EXISTS));
    assert_eq!(sticky_entries[1].1.as_atom(), Some(PATCH_ATOM_MISSING));
    heap.release(m_sticky)?;
    heap.release(m0)?;
    assert_eq!(heap.live_objects(), 0);

    // Lazy FunctionPatchOverlay (zed-rt) AND PatchEvalInput::FunctionOverride (zed-zir):
    // eager Set override on divergent key 999 NEVER forces base function, while unoverridden
    // divergent key 888 fails closed in zed-zir!
    let base_fn = |k: &i64| -> Option<PatchValue<i64>> {
        assert_ne!(*k, 999, "divergent key 999 must never be forced!");
        Some(PatchValue::Ok((*k) * 10))
    };
    let overlay =
        FunctionPatchOverlay::<i64, i64, AddPure>::new(PatchAtoms::default()).patch(&[
            KeyedEdit {
                key: 999,
                rank: EditRank(0),
                op: EditOp::Set(777),
            },
            KeyedEdit {
                key: 3,
                rank: EditRank(1),
                op: EditOp::Update(AddPure(5)),
            },
        ])?;
    assert_eq!(overlay.eval_at(&999, base_fn), Some(PatchValue::Ok(777)));
    assert_eq!(overlay.eval_at(&3, base_fn), Some(PatchValue::Ok(35)));

    let fn_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::FunctionOverride,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![
            PatchEditSpec::update(
                0,
                3,
                0,
                PatchUpdateOp::AddConst(5),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::set(1, 999, 1, 777, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &interner,
    );
    let mut fn_base = BTreeMap::new();
    fn_base.insert(3, PatchEvalVal::Int(30));
    let divergent_keys: BTreeSet<i64> = [999, 888].into_iter().collect();
    let fn_eval_in = PatchEvalInput::FunctionOverride {
        base: fn_base,
        divergent_keys,
    };
    let PatchEvalResult::FunctionOverlay(fn_ov) =
        eval_patch_plan(&fn_plan, &fn_eval_in, atoms_eval)?
    else {
        return Err("expected FunctionOverlay patch result".into());
    };
    assert_eq!(fn_ov.eval_at(999)?, Some(PatchEvalVal::Int(777)));
    assert_eq!(fn_ov.eval_at(3)?, Some(PatchEvalVal::Int(35)));
    assert!(fn_ov.eval_at(888).is_err());

    // 6. `atom_id == 0` & `u32::MAX` + boundary `fail_threshold` deterministic leftmost ordering
    //    across `1, 2, 4, 8` workers with `live_objects() == 0` on failure abort!
    let theta_f = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FixedRing(1),
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        vec![],
        vec![ThetaStopSpec {
            kind: ThetaStopKind::WhileBefore,
            is_presburger: true,
            can_bubble_atom: false,
            reads_primed: false,
        }],
        vec![],
        ThetaStepCountSpec::ExactConst(8),
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        Span::synthetic(),
        &interner,
    );
    let frames_f = FrameWindowPlan::from_theta_plan(&theta_f, &[], &interner)?;
    let p_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![PatchEditSpec::set(
            0,
            0,
            0,
            1,
            PatchKeyPresence::GuaranteedPresent,
        )],
        None,
        Span::synthetic(),
        &interner,
    );

    let width = 160usize;
    for atom_id in [0u32, u32::MAX] {
        let st_plan = classify_loop_exec_plan(
            &theta_f,
            &frames_f,
            None,
            None,
            &LoopDependenceSpec::Stencil1D {
                width,
                deps: vec![
                    StencilDep1D { dt: 1, dx: -1 },
                    StencilDep1D { dt: 1, dx: 0 },
                    StencilDep1D { dt: 1, dx: 1 },
                ],
                weights: [0, 1, 0],
                divisor: 1,
                fail_threshold: Some((50, atom_id)),
            },
            &interner,
        )?;
        let st_kernel = compile_loop_kernel_jit(&st_plan, OptLevel::Speed)?;

        // Left boundary `i == 0` beats interior `i == 70` and right `i == 159`.
        let mut row_left = vec![10i64; width];
        row_left[0] = 90;
        row_left[70] = 95;
        row_left[width - 1] = 99;
        let exp_left = eval_stencil_1d_ref(&row_left, [0, 1, 0], 1, Some((50, atom_id)), 1);
        assert_eq!(
            exp_left,
            Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave: 0,
                cell_idx: 0,
                atom_id,
            }))
        );

        // Right-only boundary `i == width - 1` fails cleanly at `width - 1`.
        let mut row_right = vec![10i64; width];
        row_right[width - 1] = 88;
        let exp_right = eval_stencil_1d_ref(&row_right, [0, 1, 0], 1, Some((50, atom_id)), 1);
        assert_eq!(
            exp_right,
            Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave: 0,
                cell_idx: width - 1,
                atom_id,
            }))
        );

        let patch_plan = classify_loop_exec_plan(
            &theta_f,
            &frames_f,
            Some(&p_plan),
            None,
            &LoopDependenceSpec::ParallelPatch {
                len: width,
                scale: 2,
                bias: 1,
                fail_on_val: Some((77, atom_id)),
            },
            &interner,
        )?;
        let patch_kernel = compile_loop_kernel_jit(&patch_plan, OptLevel::Speed)?;
        let mut p_in: Vec<i64> = (0..width as i64).collect();
        p_in[19] = 77;
        p_in[130] = 77;
        let exp_patch = eval_parallel_patch_ref(&p_in, 2, 1, Some((77, atom_id)));
        assert_eq!(
            exp_patch,
            Err(LoopGenError::Wavefront(WavefrontError::FailureAtom {
                wave: 0,
                cell_idx: 19,
                atom_id,
            }))
        );

        for workers in [1usize, 2, 4, 8] {
            let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
            assert_eq!(
                exec_stencil_1d_jit(&st_kernel, &mut heap, Some(&sched), &row_left, 1),
                exp_left
            );
            assert_eq!(heap.live_objects(), 0);
            assert_eq!(
                exec_stencil_1d_jit(&st_kernel, &mut heap, Some(&sched), &row_right, 1),
                exp_right
            );
            assert_eq!(heap.live_objects(), 0);
            assert_eq!(
                exec_parallel_patch_jit(&patch_kernel, &mut heap, Some(&sched), &p_in),
                exp_patch
            );
            assert_eq!(heap.live_objects(), 0);
            sched.shutdown();
        }
    }

    // 7. Surface 4-way failure-as-data recovery (`else #outOfBounds` & `else #notFound`).
    let src_fail_4way = r#"
main() -> int = {
    local v = [10, 20, 30];
    local oob = v[9] else #outOfBounds -> 41;
    local m = Map((1, 100), (2, 200));
    local miss = m[9] else #notFound -> 17;
    local hit = m[2] else #notFound -> 0;
    oob + miss + hit
};
"#;
    assert_4way_parity("r4_gen_failure_as_data", src_fail_4way, "int:258")?;
    Ok(())
}
