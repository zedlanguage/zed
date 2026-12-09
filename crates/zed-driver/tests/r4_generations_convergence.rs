//! End-to-end `R4-01b/gen-parity` Parent-Chain Convergence (Corpus `#27`),
//! Surface Generation Pipeline (`gen-ast` -> `gen-check` -> `gen-zir` ->
//! `frame-ring` -> `patch-splice` -> `loop_gen`), canonical `alpha_hash_module`
//! convergence, and adversarial / failure-as-data negative controls.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_check::check_module_source;
use zed_check::elab::{LoweredGenUnit, lower_gen_checked};
use zed_codegen::{
    LoopDependenceSpec, OptLevel, classify_loop_exec_plan, compile_loop_kernel_jit,
    eval_parallel_patch_ref, exec_parallel_patch_jit,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    compile_source, run_zir_jit, verify_differential,
};
use zed_intern::Interner;
use zed_opt::{
    ConvergeConfig, ConvergeError, ConvergeKind, PipelineOptConfig, RecFuseConfig, ReuseOptConfig,
    converge_module, optimize_r4_converged, verify_converge_cert,
};
use zed_rt::{
    CellOutcome, EditRank, HeapEditOp, HeapKeyedEdit, HeapUpdateFn, HeartbeatConfig,
    HeartbeatScheduler, OwnedWord, PatchAtoms, RankPatchOutcome, RtError, RtHeap,
    par_patch_pvec_owned, patch_pmap_owned,
};
use zed_span::{FileId, Span};
use zed_zir::{
    FrameEvalInput, FrameWindowPlan, PatchDomainPrune, PatchEditSpec, PatchEvalAtoms,
    PatchEvalInput, PatchEvalResult, PatchEvalVal, PatchKeyPresence, PatchOpKind, PatchPlan,
    PatchTargetKind, PatchUpdateOp, SplicePlan, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ZirModule,
    ZirType, alpha_hash_func, alpha_hash_module, eval_frame_plan_ref, eval_lowered_frame_zir,
    eval_lowered_patch_zir, eval_patch_plan, lower_frame_window_to_zir, lower_patch_plan_to_zir,
    plan_module_rc, validate_frame_window_plan, validate_theta_plan, verify_rc_balance,
};

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy)]
enum IntHeapOp {
    Add(i64),
}

impl HeapUpdateFn for IntHeapOp {
    fn apply_heap_update(&self, _heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        let cur = old.as_int().unwrap_or(0);
        match *self {
            Self::Add(d) => Ok(OwnedWord::int(cur.wrapping_add(d))),
        }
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
    //    Three genuinely distinct surface spellings (plain recursion, uncounted `loop { ... until }`
    //    fixpoint, and counted `loop t { while ... }` pointer jumping) verified via full 4-way
    //    differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
    let src_parent_4way = r#"
up(par: Vec(int), v: int) -> int = par[v] else #outOfBounds -> v;

root_rec(par: Vec(int), v: int) -> int = {
    local p = up(par, v);
    if p == v { v } else { root_rec(par, p) }
};

depth_rec(par: Vec(int), v: int) -> int = {
    local p = up(par, v);
    if p == v { 0 } else { 1 + depth_rec(par, p) }
};

root_fix(par: Vec(int), v: int) -> int =
    loop {
        initial cur = v;
        p = up(par, cur);
        cur' = p;
        until cur' == cur;
    }.cur;

jump_step(cur: Vec(int), i: int, n: int, acc: Vec(int)) -> Vec(int) =
    if i >= n {
        acc
    } else {
        local p = cur[i] else #outOfBounds -> i;
        local gp = cur[p] else #outOfBounds -> p;
        jump_step(cur, i + 1, n, acc.push(gp))
    };

pointer_jump(par: Vec(int), rounds: int) -> Vec(int) = {
    local sim = loop t {
        while t < rounds;
        initial cur = par;
        cur' = jump_step(cur, 0, cur.len, []);
    };
    sim.cur
};

check_all(par: Vec(int), roots_pj: Vec(int), v: int, n: int, out: Vec(int)) -> Vec(int) =
    if v >= n {
        out
    } else {
        local rr = root_rec(par, v);
        local rf = root_fix(par, v);
        local rj = roots_pj[v] else #outOfBounds -> -1;
        local d = depth_rec(par, v);
        local tag = if rr == rf && rr == rj { rr * 10 + d } else { -999 };
        check_all(par, roots_pj, v + 1, n, out.push(tag))
    };

main() -> Vec(int) = {
    local par = [0, 0, 1, 2, 1, 5, 5, 6, 7];
    local roots_pj = pointer_jump(par, 4);
    check_all(par, roots_pj, 0, 9, [])
};
"#;
    // Expected `root * 10 + depth`: root=0(0), a=0(1), b=0(2), c=0(3), d=0(2), x=5(0), y=5(1), z=5(2), w=5(3).
    assert_4way_parity(
        "r4_corpus27_parent_chain",
        src_parent_4way,
        "array:[int:0,int:1,int:2,int:3,int:2,int:50,int:51,int:52,int:53]",
    )?;

    // 1b. Three genuinely distinct surface formulations (counted `loop t { while }`, uncounted
    //     fixpoint `loop { until }`, and recursive `Chain` Euler-tour `.fold`) converging to
    //     identical 4-way differential outputs (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF < 1 MB`).
    let src_three_spellings = r#"
type Chain = #nil | #cons(int, Chain);

sum_chain(xs: Chain) -> int =
    xs.fold((node: #nil | #cons(int, int)) -> match node {
        #nil -> 0,
        #cons(v, acc) -> v + acc,
    });

spell_counted_loop(n: int) -> int = {
    local sim = loop t {
        while t < n;
        initial s = 0;
        s' = s + t + 1;
    };
    sim.s
};

spell_fixpoint_until(n: int) -> int = {
    local sim = loop {
        initial i = 0;
        initial s = 0;
        i' = i + 1;
        s' = s + i + 1;
        until i' >= n;
    };
    sim.s
};

spell_chain_fold(n: int) -> int = {
    local mk = loop t {
        while t < n;
        initial c: Chain = #nil;
        c' = #cons(t + 1, c);
    };
    sum_chain(mk.c)
};

main() -> (int, int, int) = (spell_counted_loop(12), spell_fixpoint_until(12), spell_chain_fold(12));
"#;
    assert_4way_parity(
        "r4_three_distinct_surface_spellings",
        src_three_spellings,
        "tuple:(int:78,int:78,int:78)",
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
    //    (a) α-equivalence invariance (`spell_a` vs `spell_b` share identical canonical `alpha_hash_module`
    //        & `ThetaLoopPlan.digest` under binder/variable renaming), contrasted with a structurally distinct
    //        fixpoint `until` spelling (`spell_until`) that produces a distinct ZIR digest while converging
    //        semantically to the same 4-way result.
    let spell_a = r#"
walk(v0: int) -> int = {
    local sim = loop t {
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
    local run = loop step {
        while step < 8;
        initial v = start_node;
        local cand = if v > 0 { v - 1 } else { 0 };
        v' = cand;
    };
    run.v
};
"#;
    let spell_until = r#"
walk(v0: int) -> int = {
    local sim = loop {
        initial v = v0;
        local next_v = if v > 0 { v - 1 } else { 0 };
        v' = next_v;
        until v' == v;
    };
    sim.v
};
"#;
    let (unit_a, interner_a) = lower_gen_source(spell_a)?;
    let (unit_b, interner_b) = lower_gen_source(spell_b)?;
    let (unit_u, interner_u) = lower_gen_source(spell_until)?;
    assert_eq!(unit_a.theta_plans.len(), 1);
    assert_eq!(unit_b.theta_plans.len(), 1);
    assert_eq!(unit_u.theta_plans.len(), 1);
    validate_theta_plan(&unit_u.theta_plans[0].1)?;
    let hash_a = alpha_hash_module(&unit_a.module, &interner_a)?;
    let hash_b = alpha_hash_module(&unit_b.module, &interner_b)?;
    let hash_u = alpha_hash_module(&unit_u.module, &interner_u)?;
    assert_eq!(
        hash_a, hash_b,
        "α-equivalent generation loops must converge to identical ZIR hashes"
    );
    assert_eq!(
        unit_a.theta_plans[0].1.digest, unit_b.theta_plans[0].1.digest,
        "α-equivalent ThetaLoopPlans must share identical BLAKE3 digests"
    );
    assert_ne!(
        hash_a, hash_u,
        "distinct loop stop shapes (counted `while` vs fixpoint `until`) must retain distinct structural ZIR hashes"
    );

    //    (b) `frames[-2]` negative boundary sentinel check via `gen-ast` -> `gen-check` (`0` errors,
    //        retention window covers `lookback == 2`)!
    {
        let lookback_src = r#"
fib_lookback(n: int) = {
    local walk = loop t {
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
    local sim = loop t {
        while t < n;
        initial a = 1;
        initial keep = 7 with carryForward;
        if a > 20 { break; };
        a' = a + 1;
        if t == 3 { keep' = keep + 1; };
    };
    local recent = sim::frames with bound(4);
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
fn corpus27_three_parent_chain_spellings_converge_to_byte_identical_optimized_zir() -> TestResult {
    // Regression check for Corpus `#27` bounded-vs-unbounded convergence soundness:
    //   Family A (Unbounded fixpoint — 3 genuinely distinct, semantically identical surface spellings
    //     converging to 100% byte-identical canonical unbounded `Theta` ZIR):
    //     1. Tail-recursive fixed-point (`if p == v { v } else { walk(par, p) }`)
    //     2. Fixpoint generation loop (`loop { initial cur = v; p = up(par, cur); cur' = p; until cur' == cur; }.cur`)
    //     3. Break-guarded fixpoint loop (`loop { initial cur = v; p = up(par, cur); if p == cur { break; }; cur' = p; }.cur`)
    //   Family B (Bounded `par.len`-step parent-chain — 2 distinct spellings converging to 100%
    //     byte-identical canonical bounded `if 0 < par.len { Theta(t=0, cur=v) { ... } } else { v }` ZIR,
    //     100% terminating & exact on BOTH cyclic `par = [1, 0]` AND empty `par = []`!):
    //     4. Counted parent-chain loop (`loop t { while t < par.len; initial cur = v; cur' = up(par, cur); }.cur`)
    //     5. Bounded indexed ancestor family (`local anc[k in 1..=n] = up(par, anc[k - 1]) with anc[0] = v; anc[n] else #notFound -> v`)
    let helper = "up(par: Vec(int), v: int) -> int = par[v] else #outOfBounds -> v;";
    let main_fn = "main() -> int = walk([0, 0, 1, 2, 1, 5, 5, 6, 7], 3);";

    let run_case = |label: &str,
                    want_kind: ConvergeKind,
                    body: &str,
                    main_override: Option<&str>,
                    want_canon: &str|
     -> Result<zed_hash::Digest, Box<dyn Error>> {
        let entry = main_override.unwrap_or(main_fn);
        let src = format!("{helper}\nwalk(par: Vec(int), v: int) -> int = {body};\n{entry}\n");
        assert_4way_parity(&format!("r4_c27_conv_{label}"), &src, want_canon)?;

        // This test runs its own R4 pipeline, so it starts from the residual
        // the middle end has not optimized.
        let unit = compile_source("case.zed", &src, CompileConfig::at(MiddleEndLevel::Off))?;
        assert!(
            !unit.has_errors(),
            "{label}: {}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let residual = &unit.residual().ok_or("missing residual")?.residual_module;
        let opt = optimize_r4_converged(
            residual,
            &unit.interner,
            &PipelineOptConfig::release(),
            &RecFuseConfig::release(),
            &ReuseOptConfig::release(),
            &ConvergeConfig::release(),
        )?;
        assert_eq!(
            opt.converge.stats.converged_funcs, 1,
            "{label}: expected 1 converged function, got {:?}",
            opt.converge.stats
        );
        assert_eq!(opt.converge.cert.steps[0].kind, want_kind);

        let rc = plan_module_rc(&opt.module)?;
        verify_rc_balance(&opt.module, &rc)?;
        let jit_out = run_zir_jit(
            &opt.module,
            &rc,
            unit.atoms,
            &unit.interner,
            &RunConfig::default(),
            None,
        )?;
        assert_eq!(
            jit_out.canonical, want_canon,
            "{label}: converged JIT mismatch"
        );
        assert_eq!(jit_out.live_objects, 0);

        let second = converge_module(&opt.module, &unit.interner, &ConvergeConfig::release())?;
        assert_eq!(second.stats.converged_funcs, 0);
        assert_eq!(second.cert.final_addr, opt.canonical_digest);

        let dbg = converge_module(residual, &unit.interner, &ConvergeConfig::debug())?;
        assert_eq!(dbg.stats.converged_funcs, 0);
        Ok(opt.canonical_digest)
    };

    // Family A: 3 distinct unbounded fixpoint spellings -> byte-identical canonical unbounded `Theta`!
    let d_tail = run_case(
        "tail_rec",
        ConvergeKind::TailRecFixpoint,
        "{ local p = up(par, v); if p == v { v } else { walk(par, p) } }",
        None,
        "int:0",
    )?;
    let d_until = run_case(
        "loop_until",
        ConvergeKind::LoopUntilFixpoint,
        "loop { initial cur = v; p = up(par, cur); cur' = p; until cur' == cur; }.cur",
        None,
        "int:0",
    )?;
    let d_break = run_case(
        "loop_break",
        ConvergeKind::LoopBreakFixpoint,
        "loop { initial cur = v; p = up(par, cur); if p == cur { break; }; cur' = p; }.cur",
        None,
        "int:0",
    )?;
    assert_eq!(
        d_tail, d_until,
        "tail_rec and loop_until must converge byte-identically"
    );
    assert_eq!(
        d_tail, d_break,
        "tail_rec and loop_break must converge byte-identically"
    );

    // Family B: 2 distinct bounded `par.len`-step spellings -> byte-identical canonical bounded `Gamma+Theta`!
    let counted_body = "loop t { while t < par.len; initial cur = v; cur' = up(par, cur); }.cur";
    let indexed_body = "{ local n = par.len; local anc[k in 1..=n] = up(par, anc[k - 1]) with anc[0] = v; anc[n] else #notFound -> v }";
    let d_counted = run_case(
        "counted_loop",
        ConvergeKind::BoundedAncestorLoop,
        counted_body,
        None,
        "int:0",
    )?;
    let d_indexed = run_case(
        "indexed_anc",
        ConvergeKind::BoundedAncestorIndexed,
        indexed_body,
        None,
        "int:0",
    )?;
    assert_eq!(
        d_counted, d_indexed,
        "counted_loop and indexed_anc must converge byte-identically"
    );
    assert_ne!(
        d_tail, d_counted,
        "unbounded fixpoint and par.len-bounded families MUST stay distinct (never conflate cyclic behavior)"
    );

    // `#1077` Defect 1 Cyclic `par = [1, 0]` & Empty `par = []` Soundness Proof:
    // Both bounded forms MUST terminate after `par.len` steps on cyclic graphs AND return `v` on `[]`!
    let cyclic_main =
        "main() -> (int, int, int) = (walk([1, 0], 0), walk([1, 2, 0], 0), walk([], 7));";
    let d_cyc_counted = run_case(
        "cyclic_counted",
        ConvergeKind::BoundedAncestorLoop,
        counted_body,
        Some(cyclic_main),
        "tuple:(int:0,int:0,int:7)",
    )?;
    let d_cyc_indexed = run_case(
        "cyclic_indexed",
        ConvergeKind::BoundedAncestorIndexed,
        indexed_body,
        Some(cyclic_main),
        "tuple:(int:0,int:0,int:7)",
    )?;
    assert_eq!(d_cyc_counted, d_cyc_indexed);

    // Same-module per-function convergence (`alpha_hash_func` equality within BOTH families).
    let combined_src = format!(
        "{helper}\n\
         root_rec(par: Vec(int), v: int) -> int = {{ local p = up(par, v); if p == v {{ v }} else {{ root_rec(par, p) }} }};\n\
         root_fix(par: Vec(int), v: int) -> int = loop {{ initial cur = v; cur' = up(par, cur); until cur' == cur; }}.cur;\n\
         root_brk(par: Vec(int), v: int) -> int = loop {{ initial cur = v; p = up(par, cur); if p == cur {{ break; }}; cur' = p; }}.cur;\n\
         root_cnt(par: Vec(int), v: int) -> int = {counted_body};\n\
         root_idx(par: Vec(int), v: int) -> int = {indexed_body};\n\
         main() -> (int, int, int, int, int) = {{ local par = [0, 0, 1, 2, 1, 5, 5, 6, 7]; (root_rec(par, 8), root_fix(par, 8), root_brk(par, 8), root_cnt(par, 8), root_idx(par, 8)) }};\n"
    );
    assert_4way_parity(
        "r4_c27_same_mod",
        &combined_src,
        "tuple:(int:5,int:5,int:5,int:5,int:5)",
    )?;
    let cu = compile_source(
        "combined.zed",
        &combined_src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let c_res = &cu.residual().ok_or("missing residual")?.residual_module;
    let c_opt = optimize_r4_converged(
        c_res,
        &cu.interner,
        &PipelineOptConfig::release(),
        &RecFuseConfig::release(),
        &ReuseOptConfig::release(),
        &ConvergeConfig::release(),
    )?;
    assert_eq!(c_opt.converge.stats.converged_funcs, 5);
    let h_rec = alpha_hash_func(&c_opt.module, zed_zir::FuncId(1), &cu.interner)?;
    let h_fix = alpha_hash_func(&c_opt.module, zed_zir::FuncId(2), &cu.interner)?;
    let h_brk = alpha_hash_func(&c_opt.module, zed_zir::FuncId(3), &cu.interner)?;
    let h_cnt = alpha_hash_func(&c_opt.module, zed_zir::FuncId(4), &cu.interner)?;
    let h_idx = alpha_hash_func(&c_opt.module, zed_zir::FuncId(5), &cu.interner)?;
    assert_eq!(h_rec, h_fix);
    assert_eq!(h_fix, h_brk);
    assert_eq!(h_cnt, h_idx);
    assert_ne!(h_rec, h_cnt);

    // Negative control 1: semantically distinct helper body MUST produce a distinct canonical digest!
    let diff_src = r#"
up(par: Vec(int), v: int) -> int = if v <= 0 { 0 } else { par[v - 1] else #outOfBounds -> v };
walk(par: Vec(int), v: int) -> int = { local p = up(par, v); if p == v { v } else { walk(par, p) } };
main() -> int = walk([0, 0, 1, 2, 1, 5, 5, 6, 7], 3);
"#;
    let du = compile_source("case.zed", diff_src, CompileConfig::at(MiddleEndLevel::Off))?;
    let d_opt = optimize_r4_converged(
        &du.residual().ok_or("missing residual")?.residual_module,
        &du.interner,
        &PipelineOptConfig::release(),
        &RecFuseConfig::release(),
        &ReuseOptConfig::release(),
        &ConvergeConfig::release(),
    )?;
    assert_ne!(
        d_opt.canonical_digest, d_tail,
        "semantically distinct helper body MUST retain a distinct canonical ZIR digest"
    );

    // Negative control 2: non-parent counted loop (`v + 1`) MUST NOT be converted to fixpoint!
    let non_parent_src = r#"
inc(par: Vec(int), v: int) -> int = v + 1;
walk(par: Vec(int), v: int) -> int = loop t { while t < par.len; initial cur = v; cur' = inc(par, cur); }.cur;
main() -> int = walk([0, 1, 2], 10);
"#;
    assert_4way_parity("r4_c27_neg_nonparent", non_parent_src, "int:13")?;
    let nu = compile_source(
        "neg.zed",
        non_parent_src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let n_res = &nu.residual().ok_or("missing residual")?.residual_module;
    let n_conv = converge_module(n_res, &nu.interner, &ConvergeConfig::release())?;
    assert_eq!(
        n_conv.stats.converged_funcs, 0,
        "non-parent counted loop MUST NOT be unsoundly rewritten to fixpoint"
    );

    // Negative control 3: tampered `ConvergeCert` MUST fail closed in `verify_converge_cert`!
    let mut bad_cert = c_opt.converge.cert.clone();
    bad_cert.cert_digest = zed_hash::Digest::from_bytes([0xAA; 32]);
    assert!(matches!(
        verify_converge_cert(
            &c_opt.rec_fuse.module,
            &c_opt.converge.module,
            &bad_cert,
            &cu.interner
        ),
        Err(ConvergeError::CertMismatch { .. })
    ));
    Ok(())
}
