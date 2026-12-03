//! End-to-end `R4-01b/gen-parity` Parent-Chain Convergence (Corpus `#27`),
//! Surface Generation Pipeline (`gen-ast` -> `gen-check` -> `gen-zir` ->
//! `frame-ring` -> `patch-splice` -> `loop_gen`), canonical `alpha_hash_module`
//! convergence, and adversarial / failure-as-data negative controls.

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
    CellOutcome, DpDep2D, EditOp, EditRank, FrameRetention, FrameRing, FrameRingError,
    FunctionPatchOverlay, HeapEditOp, HeapIndexEdit, HeapKeyedEdit, HeapUpdateFn, HeartbeatConfig,
    HeartbeatScheduler, KeyedEdit, OwnedWord, PATCH_ATOM_EXISTS, PATCH_ATOM_MISSING,
    PATCH_ATOM_OUT_OF_BOUNDS, PatchAtoms, PatchValue, RankPatchOutcome, RtError, RtHeap,
    SpliceOutcome, StencilDep1D, UpdateFn, WavefrontError, Word, par_patch_pvec_owned,
    patch_pmap_owned, patch_pvec_owned, plan_wavefront_skew_2d, splice_pvec_owned,
    validate_stencil_deps_1d,
};
use zed_span::{FileId, Span};
use zed_zir::{
    FrameAccessKind, FrameEvalInput, FrameEvalVal, FrameWindowPlan, PatchDomainPrune,
    PatchEditSpec, PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal, PatchKeyPresence,
    PatchOpKind, PatchPlan, PatchTargetKind, PatchUpdateOp, SplicePlan, ThetaGenVarSpec,
    ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec,
    ThetaStopKind, ThetaStopSpec, ZirModule, ZirType, alpha_hash_module, eval_frame_plan_ref,
    eval_lowered_frame_zir, eval_lowered_patch_zir, eval_patch_plan, eval_splice_plan,
    lower_frame_window_to_zir, lower_patch_plan_to_zir, lower_splice_plan_to_zir,
    validate_frame_window_plan, validate_theta_plan,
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

fn run_par_pointer_jumping(
    parents_init: &[i64],
    sched: Option<&HeartbeatScheduler>,
) -> Result<Vec<i64>, Box<dyn Error>> {
    let n = parents_init.len();
    let mut heap = RtHeap::new();
    let init_words: Vec<OwnedWord> = parents_init.iter().copied().map(OwnedWord::int).collect();
    let init_refs: Vec<&OwnedWord> = init_words.iter().collect();
    let mut cur_vec = heap.alloc_pvec_owned(&init_refs)?;
    let indices: Vec<i64> = (0..n as i64).collect();

    let mut cur_host = parents_init.to_vec();
    for wave in 0..16usize {
        let snap = cur_host.clone();
        let next_res =
            par_patch_pvec_owned(&mut heap, sched, &cur_vec, &indices, wave, &|pos, _| {
                let p = snap[pos] as usize;
                CellOutcome::Ok(snap[p])
            })?;
        let RankPatchOutcome::Applied(next_vec) = next_res else {
            return Err("unexpected OutOfBounds in pointer jumping".into());
        };
        let next_host: Vec<i64> = {
            let vref = next_vec.as_ref(&heap)?;
            heap.inspect_pvec_items(vref)?
                .into_iter()
                .map(|w| w.as_int().unwrap_or(0))
                .collect()
        };
        heap.release(cur_vec)?;
        cur_vec = next_vec;
        let converged = next_host == cur_host;
        cur_host = next_host;
        if converged {
            break;
        }
    }
    heap.release(cur_vec)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(cur_host)
}

#[test]
fn corpus27_parent_chain_convergence_and_surface_gen_pipeline() -> TestResult {
    // 1. Corpus `#27` canonical graph (`27-parent-chain.{in,out}`):
    //    0=root(-), 1=a(root), 2=b(a), 3=c(b), 4=d(a), 5=x(-), 6=y(x), 7=z(y), 8=w(z).
    //    Three spellings (plain recursion, fixpoint tail walk, pointer jumping) verified
    //    via real 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)!
    let src_parent_4way = r#"
up(par: Vec(int), v: int) -> int = par[v] else #outOfBounds -> v;

root_rec(par: Vec(int), v: int) -> int = {
    p = up(par, v);
    if p == v { v } else { root_rec(par, p) }
};

depth_rec(par: Vec(int), v: int) -> int = {
    p = up(par, v);
    if p == v { 0 } else { 1 + depth_rec(par, p) }
};

root_fix(par: Vec(int), v: int, fuel: int) -> int = {
    p = up(par, v);
    if p == v || fuel <= 0 { v } else { root_fix(par, p, fuel - 1) }
};

jump_step(cur: Vec(int), i: int, n: int, acc: Vec(int)) -> Vec(int) =
    if i >= n {
        acc
    } else {
        p = cur[i] else #outOfBounds -> i;
        gp = cur[p] else #outOfBounds -> p;
        jump_step(cur, i + 1, n, acc.push(gp))
    };

pointer_jump(cur: Vec(int), rounds: int) -> Vec(int) =
    if rounds <= 0 {
        cur
    } else {
        next = jump_step(cur, 0, cur.len, []);
        pointer_jump(next, rounds - 1)
    };

check_all(par: Vec(int), roots_pj: Vec(int), v: int, n: int, out: Vec(int)) -> Vec(int) =
    if v >= n {
        out
    } else {
        rr = root_rec(par, v);
        rf = root_fix(par, v, n);
        rj = roots_pj[v] else #outOfBounds -> -1;
        d = depth_rec(par, v);
        tag = if rr == rf && rr == rj { rr * 10 + d } else { -999 };
        check_all(par, roots_pj, v + 1, n, out.push(tag))
    };

main() -> Vec(int) = {
    par = [0, 0, 1, 2, 1, 5, 5, 6, 7];
    roots_pj = pointer_jump(par, 4);
    check_all(par, roots_pj, 0, 9, [])
};
"#;
    // Expected `root * 10 + depth`: root=0(0), a=0(1), b=0(2), c=0(3), d=0(2), x=5(0), y=5(1), z=5(2), w=5(3).
    assert_4way_parity(
        "r4_corpus27_parent_chain",
        src_parent_4way,
        "array:[int:0,int:1,int:2,int:3,int:2,int:50,int:51,int:52,int:53]",
    )?;

    // Parallel atomic pointer-jumping waves over RtHeap PVec across 1/2/4/8 workers (`live_objects() == 0`).
    let parents_27 = [0i64, 0, 1, 2, 1, 5, 5, 6, 7];
    let want_roots = vec![0i64, 0, 0, 0, 0, 5, 5, 5, 5];
    assert_eq!(run_par_pointer_jumping(&parents_27, None)?, want_roots);
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        assert_eq!(
            run_par_pointer_jumping(&parents_27, Some(&sched))?,
            want_roots
        );
        sched.shutdown();
    }

    // 2. Surface Generation Pipeline (`gen-ast` -> `gen-check` -> `gen-zir` -> `alpha_hash_module` -> `frame-ring`):
    //    (a) Equivalent surface spellings converge to IDENTICAL canonical `alpha_hash_module` & `ThetaLoopPlan.digest`!
    let spell_a = r#"
walk(v0: int) -> int = {
    sim = loop t {
        while t < 8;
        initial v = v0;
        local next_v = if v > 0 { v - 1 } else { 0 };
        v' = next_v;
    };
    sim.v
};
"#;
    let spell_b = r#"
walk(start_node: int) -> int = {
    run = loop step {
        while step < 8;
        initial v = start_node;
        local cand = if v > 0 { v - 1 } else { 0 };
        v' = cand;
    };
    run.v
};
"#;
    let (unit_a, interner_a) = lower_gen_source(spell_a)?;
    let (unit_b, interner_b) = lower_gen_source(spell_b)?;
    assert_eq!(unit_a.theta_plans.len(), 1);
    assert_eq!(unit_b.theta_plans.len(), 1);
    assert_eq!(
        alpha_hash_module(&unit_a.module, &interner_a)?,
        alpha_hash_module(&unit_b.module, &interner_b)?,
        "α-equivalent generation loops must converge to identical ZIR hashes"
    );
    assert_eq!(
        unit_a.theta_plans[0].1.digest, unit_b.theta_plans[0].1.digest,
        "α-equivalent ThetaLoopPlans must share identical BLAKE3 digests"
    );

    //    (b) `frames[-2]` negative boundary sentinel check via `gen-ast` -> `gen-check` (`0` errors,
    //        retention window covers `lookback == 2`)!
    {
        let lookback_src = r#"
fib_lookback(n: int) = {
    walk = loop t {
        initial p = 1;
        initial walk::frames[-2].p = 0;
        while t < n;
        prev2 = walk::frames[t - 2].p;
        p' = p + prev2;
    };
    walk.p
};
"#;
        let mut lb_int = Interner::new();
        let (lb_parsed, _lb_res, lb_typed) =
            check_module_source(FileId(0), lookback_src, &mut lb_int);
        assert!(lb_parsed.errors.is_empty(), "{:?}", lb_parsed.errors);
        assert!(!lb_typed.has_errors(), "{:#?}", lb_typed.diags);
    }

    //    (c) `loop t` with `with carryForward`, `sim::frames with bound(4)`, and `U_k` `break;`
    //        checkpoint lowered end-to-end through `gen-zir` -> `FrameWindowPlan` -> `FrameRing`!
    let rich_gen_src = r#"
fixpoint_walk(v0: int) -> int =
    loop {
        initial v = v0;
        next_v = if v > 0 { v - 1 } else { 0 };
        v' = next_v;
        until v' == v;
    }.v;

sim_with_features(n: int) = {
    sim = loop t {
        while t < n;
        initial a = 1;
        initial keep = 7 with carryForward;
        if a > 20 { break; };
        a' = a + 1;
        if t == 3 { keep' = keep + 1; };
    };
    recent = sim::frames with bound(4);
    (sim.a, sim.keep, sim::len, recent)
};
"#;
    let (rich_unit, mut rich_interner) = lower_gen_source(rich_gen_src)?;
    assert_eq!(rich_unit.theta_plans.len(), 2);
    let sim_theta = &rich_unit.theta_plans[1].1;
    validate_theta_plan(sim_theta)?;
    assert!(!sim_theta.checkpoints.is_empty());
    assert_eq!(sim_theta.demanded_bound, Some(4));

    let fplan = FrameWindowPlan::from_theta_plan(sim_theta, &[], &rich_interner)?;
    validate_frame_window_plan(&fplan, &rich_interner)?;
    let (fmod, lowered_f) = lower_frame_window_to_zir(&fplan, &mut rich_interner)?;
    let f_in = FrameEvalInput {
        n_steps: 8,
        init_seed: 1,
        break_at: Some(5),
        sentinels: vec![vec![0, 0], vec![7, 7]],
        slice_k: 4,
    };
    let f_ref = eval_frame_plan_ref(&fplan, &f_in)?;
    let f_vm = eval_lowered_frame_zir(&fmod, &lowered_f, &fplan, &f_in)?;
    assert_eq!(f_ref, f_vm);
    assert_eq!(f_ref.total_committed, 5);

    // 3. Atomic wave `patch` / `splice` end-to-end parity across `zed-zir` VM, `zed-rt`, and `loop_gen` JIT!
    let mut interner = Interner::new();
    let edits_map = vec![
        PatchEditSpec::set(0, 1, 0, 100, PatchKeyPresence::Dynamic),
        PatchEditSpec::update(
            1,
            2,
            1,
            PatchUpdateOp::AddConst(5),
            PatchKeyPresence::Dynamic,
        ),
        PatchEditSpec::delete(2, 3, 2, PatchKeyPresence::Dynamic),
        PatchEditSpec::insert(3, 4, 3, 400, PatchKeyPresence::Dynamic),
    ];
    let map_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        edits_map,
        None,
        Span::synthetic(),
        &interner,
    );
    let mut pmod = ZirModule::new();
    let lowered_p = lower_patch_plan_to_zir(&mut pmod, &map_plan, &mut interner)?;
    assert!(lowered_p.verify_digest(&pmod, &interner));
    let mut init_map = BTreeMap::new();
    init_map.insert(1, PatchEvalVal::Int(10));
    init_map.insert(2, PatchEvalVal::Int(20));
    init_map.insert(3, PatchEvalVal::Int(30));
    let eval_in = PatchEvalInput::Map(init_map);
    let atoms = PatchEvalAtoms::canonical();
    let p_ref = eval_patch_plan(&map_plan, &eval_in, atoms)?;
    let p_vm = eval_lowered_patch_zir(&pmod, &lowered_p, &eval_in, atoms)?;
    assert_eq!(p_ref, p_vm);

    // Mirror exact same atomic Map wave in `zed-rt::patch_pmap_owned` (`live_objects() == 0`).
    let mut heap = RtHeap::new();
    let k1 = OwnedWord::int(1);
    let k2 = OwnedWord::int(2);
    let k3 = OwnedWord::int(3);
    let k4 = OwnedWord::int(4);
    let v1 = OwnedWord::int(10);
    let v2 = OwnedWord::int(20);
    let v3 = OwnedWord::int(30);
    let base_map = heap.alloc_pmap_owned(&[(&k1, &v1), (&k2, &v2), (&k3, &v3)])?;
    let v100 = OwnedWord::int(100);
    let v400 = OwnedWord::int(400);
    let rt_edits = [
        HeapKeyedEdit {
            key: &k1,
            rank: EditRank(0),
            op: HeapEditOp::Set(&v100),
        },
        HeapKeyedEdit {
            key: &k2,
            rank: EditRank(1),
            op: HeapEditOp::Update(IntHeapOp::Add(5)),
        },
        HeapKeyedEdit {
            key: &k3,
            rank: EditRank(2),
            op: HeapEditOp::Delete,
        },
        HeapKeyedEdit {
            key: &k4,
            rank: EditRank(3),
            op: HeapEditOp::Insert(&v400),
        },
    ];
    let patched_map = patch_pmap_owned(&mut heap, &base_map, &rt_edits, PatchAtoms::default())?;
    let rt_entries: BTreeMap<i64, PatchEvalVal> = {
        let mref = patched_map.as_ref(&heap)?;
        heap.inspect_pmap_entries(mref)?
            .into_iter()
            .map(|(k, v)| {
                (
                    k.as_int().unwrap_or(0),
                    PatchEvalVal::Int(v.as_int().unwrap_or(0)),
                )
            })
            .collect()
    };
    assert_eq!(p_ref, PatchEvalResult::Map(rt_entries));
    heap.release(patched_map)?;
    heap.release(base_map)?;

    // ParallelPatchUpdate Cranelift JIT parity across 1/2/4/8 workers (`live_objects() == 0`).
    let theta_p = ThetaLoopPlan::new(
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
        ThetaStepCountSpec::ExactConst(16),
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        Span::synthetic(),
        &interner,
    );
    let frames_p = FrameWindowPlan::from_theta_plan(&theta_p, &[], &interner)?;
    let seq_splice = SplicePlan::new(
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
    let par_plan = classify_loop_exec_plan(
        &theta_p,
        &frames_p,
        None,
        Some(&seq_splice),
        &LoopDependenceSpec::ParallelPatch {
            len: 128,
            scale: 5,
            bias: -3,
            fail_on_val: None,
        },
        &interner,
    )?;
    let par_kernel = compile_loop_kernel_jit(&par_plan, OptLevel::Speed)?;
    let patch_in: Vec<i64> = (0..128).collect();
    let expected_patch = eval_parallel_patch_ref(&patch_in, 5, -3, None)?;
    assert_eq!(
        exec_parallel_patch_jit(&par_kernel, &mut heap, None, &patch_in)?,
        expected_patch
    );
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        assert_eq!(
            exec_parallel_patch_jit(&par_kernel, &mut heap, Some(&sched), &patch_in)?,
            expected_patch
        );
        assert_eq!(heap.live_objects(), 0);
        sched.shutdown();
    }
    Ok(())
}

#[test]
fn r4_generations_adversarial_and_failure_as_data_controls() -> TestResult {
    // 1. Missing boundary sentinel rejection (surface `gen-check` + `FrameRing` `#outOfBounds`).
    assert_gen_check_code(
        "f(n: int) = { walk = loop t { initial p = 1; while t < n; prev2 = walk::frames[t - 2].p; p' = p + prev2; }; walk };",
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
        "f(n: int) = { walk = loop t { initial p = 0; while t < n; fut = walk::frames[t + 1].p; p' = p + fut; }; walk };",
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
        "f(n: int) = { s = loop t { while t < n; initial x = 10; if x >= 15 { break; }; x' = x + 2; }; (s.x, s::len) };",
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
    v = [10, 20, 30];
    oob = v[9] else #outOfBounds -> 41;
    m = Map((1, 100), (2, 200));
    miss = m[9] else #notFound -> 17;
    hit = m[2] else #notFound -> 0;
    oob + miss + hit
};
"#;
    assert_4way_parity("r4_gen_failure_as_data", src_fail_4way, "int:258")?;
    Ok(())
}
