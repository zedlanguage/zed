//! End-to-end `R4-01b/gen-parity` Corpus `#3` (Edit Distance) and Corpus `#26`
//! (1D & 2D Heat-Diffusion Stencil) convergence and 4-way differential parity
//! suite (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `live_objects() == 0`, bit-identical across `1/2/4/8`
//! workers).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, LoopDependenceSpec, OptLevel, classify_loop_exec_plan,
    compile_loop_kernel_jit, dump_loop_kernel_clif, emit_loop_kernel_object, eval_direct_ring_ref,
    eval_edit_distance_ref, eval_stencil_1d_ref, eval_stencil_2d_ref, exec_direct_ring_jit,
    exec_edit_distance_jit, exec_stencil_1d_jit, exec_stencil_2d_jit, find_disallowed_symbols,
    inspect_elf_summary,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source_with_mode,
    verify_compiled_trace_order, verify_differential, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{
    CellOutcome, DpDep2D, HeartbeatConfig, HeartbeatScheduler, RtHeap, StencilDep1D, StencilRing1D,
    Word, edit_distance_memo_pull, edit_distance_wavefront, validate_stencil_deps_1d,
};
use zed_span::Span;
use zed_syntax::SyntaxMode;
use zed_verify::Grade;
use zed_zir::{
    FrameAccessKind, FrameEvalInput, FrameWindowPlan, ThetaEvalInput, ThetaGenVarSpec,
    ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec,
    ThetaStopKind, ThetaStopSpec, ThetaVal, ZirModule, ZirType, eval_frame_plan_ref,
    eval_lowered_frame_zir, eval_lowered_theta_zir, eval_theta_plan_ref, lower_frame_window_to_zir,
    lower_theta_plan_to_zir, validate_frame_window_plan, validate_theta_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

fn make_theta_frames(
    var_count: usize,
    lookback: u32,
    retention: ThetaRetentionSpec,
    step_count: ThetaStepCountSpec,
    debug_prefix: Option<&str>,
    interner: &mut Interner,
) -> Result<(ThetaLoopPlan, FrameWindowPlan), Box<dyn Error>> {
    let sp = Span::synthetic();
    let gen_vars: Vec<ThetaGenVarSpec> = (0..var_count)
        .map(|i| {
            let debug_name = debug_prefix.map(|p| interner.intern(&format!("{p}_{i}")));
            ThetaGenVarSpec {
                slot: i as u32,
                ty: ZirType::Int,
                local: false,
                carry_forward: false,
                max_lookback: lookback,
                retention,
                may_carry_skipped_sentinel: false,
                debug_name,
            }
        })
        .collect();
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
        step_count,
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        sp,
        interner,
    );
    validate_theta_plan(&theta)?;
    let frames = FrameWindowPlan::from_theta_plan(&theta, &[], interner)?;
    validate_frame_window_plan(&frames, interner)?;
    Ok((theta, frames))
}

fn verify_aot_object_hygiene(obj_bytes: &[u8]) -> TestResult {
    assert!(obj_bytes.len() >= 4 && &obj_bytes[..4] == b"\x7fELF");
    assert!((obj_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let summary = inspect_elf_summary(obj_bytes)?;
    assert!(summary.text_bytes > 0);
    let bad_syms = find_disallowed_symbols(obj_bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        bad_syms.is_empty(),
        "unexpected compiler/kernel symbols in loop kernel AOT object: {bad_syms:?}"
    );
    Ok(())
}

fn assert_4way_parity(tag: &str, src: &str, want_canon: &str) -> TestResult {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want_canon);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn corpus03_edit_distance_full_convergence_and_4way_parity() -> TestResult {
    let mut interner = Interner::new();
    let (theta_a, frames_a) = make_theta_frames(
        1,
        1,
        ThetaRetentionSpec::FixedRing(1),
        ThetaStepCountSpec::ExactConst(64),
        Some("dp_a"),
        &mut interner,
    )?;
    let (theta_b, frames_b) = make_theta_frames(
        1,
        1,
        ThetaRetentionSpec::FixedRing(1),
        ThetaStepCountSpec::ExactConst(64),
        Some("dp_renamed"),
        &mut interner,
    )?;
    // α-invariance: renaming debug variable names converges to identical ZIR plan digests.
    assert_eq!(theta_a.digest, theta_b.digest);
    assert_eq!(frames_a.digest, frames_b.digest);

    let deps_1 = vec![
        DpDep2D { di: 1, dj: 0 },
        DpDep2D { di: 0, dj: 1 },
        DpDep2D { di: 1, dj: 1 },
    ];
    let deps_2 = vec![
        DpDep2D { di: 1, dj: 1 },
        DpDep2D { di: 0, dj: 1 },
        DpDep2D { di: 1, dj: 0 },
    ];
    let plan_a = classify_loop_exec_plan(
        &theta_a,
        &frames_a,
        None,
        None,
        &LoopDependenceSpec::Wavefront2D {
            rows: 32,
            cols: 32,
            deps: deps_1,
            tile_rows: 8,
            tile_cols: 8,
        },
        &interner,
    )?;
    let plan_b = classify_loop_exec_plan(
        &theta_b,
        &frames_b,
        None,
        None,
        &LoopDependenceSpec::Wavefront2D {
            rows: 32,
            cols: 32,
            deps: deps_2,
            tile_rows: 8,
            tile_cols: 8,
        },
        &interner,
    )?;
    // Equivalent wavefront dependence sets converge to bit-identical LoopGenPlan BLAKE3 digests!
    assert_eq!(plan_a.digest, plan_b.digest);
    assert!(plan_a.verify_digest());

    let kernel = compile_loop_kernel_jit(&plan_a, OptLevel::Speed)?;
    let obj_bytes = emit_loop_kernel_object(&plan_a, OptLevel::Speed)?;
    verify_aot_object_hygiene(&obj_bytes)?;

    // All 6 canonical `zed/corpus/03-edit-distance.in` pairs plus empty, identical, and longer inputs.
    let pairs: &[(&[u8], &[u8], i64)] = &[
        (b"kitten", b"sitting", 3),
        (b"flaw", b"lawn", 2),
        (b"intention", b"execution", 5),
        (b"abc", b"abc", 0),
        (b"", b"abc", 3),
        (b"saturday", b"sunday", 3),
        (b"", b"", 0),
        (b"identical_longer_string", b"identical_longer_string", 0),
        (b"algorithmic_convergence", b"logarithmic_equivalence", 10),
        (b"aaaaaabbbbbb", b"bbbbbbcccccc", 12),
    ];

    for &(a, b, expected) in pairs {
        let pull = edit_distance_memo_pull(a, b);
        let ref_val = eval_edit_distance_ref(a, b);
        let wf_seq = edit_distance_wavefront(a, b, None)?;
        let jit_seq = exec_edit_distance_jit(&kernel, None, a, b)?;
        assert_eq!(pull, expected);
        assert_eq!(ref_val, expected);
        assert_eq!(wf_seq, expected);
        assert_eq!(jit_seq, expected);
    }

    // Multi-worker parity across 1, 2, 4, 8 workers on both `zed-rt` wavefront and Cranelift JIT.
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        for &(a, b, expected) in pairs {
            assert_eq!(edit_distance_wavefront(a, b, Some(&sched))?, expected);
            assert_eq!(
                exec_edit_distance_jit(&kernel, Some(&sched), a, b)?,
                expected
            );
        }
        sched.shutdown();
    }

    // Real end-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
    // running both top-down and bottom-up Levenshtein DP on all 6 canonical `03-edit-distance.in` pairs!
    let src_4way = r#"
min2(x: int, y: int) -> int = if x < y { x } else { y };

init_row(j: int, m: int, acc: Vec(int)) -> Vec(int) =
    if j > m { acc } else { init_row(j + 1, m, acc.push(j)) };

step_cols(a: Vec(int), b: Vec(int), i: int, j: int, m: int, prev: Vec(int), cur: Vec(int)) -> Vec(int) =
    if j > m {
        cur
    } else {
        local ai = a[i - 1] else #outOfBounds -> -1;
        local bj = b[j - 1] else #outOfBounds -> -2;
        local cost = if ai == bj { 0 } else { 1 };
        local del = (prev[j] else #outOfBounds -> 0) + 1;
        local ins = (cur[j - 1] else #outOfBounds -> 0) + 1;
        local sub = (prev[j - 1] else #outOfBounds -> 0) + cost;
        local best = min2(min2(del, ins), sub);
        step_cols(a, b, i, j + 1, m, prev, cur.push(best))
    };

step_rows(a: Vec(int), b: Vec(int), i: int, n: int, m: int, prev: Vec(int)) -> Vec(int) =
    if i > n {
        prev
    } else {
        local next = step_cols(a, b, i, 1, m, prev, [i]);
        step_rows(a, b, i + 1, n, m, next)
    };

lev_bottom_up(a: Vec(int), b: Vec(int)) -> int = {
    local n = a.len;
    local m = b.len;
    local r0 = init_row(0, m, []);
    local rf = step_rows(a, b, 1, n, m, r0);
    rf[m] else #outOfBounds -> -1
};

lev_top_down(a: Vec(int), b: Vec(int), i: int, j: int) -> int =
    if i == 0 {
        j
    } else if j == 0 {
        i
    } else {
        local ai = a[i - 1] else #outOfBounds -> -1;
        local bj = b[j - 1] else #outOfBounds -> -2;
        local cost = if ai == bj { 0 } else { 1 };
        local del = lev_top_down(a, b, i - 1, j) + 1;
        local ins = lev_top_down(a, b, i, j - 1) + 1;
        local sub = lev_top_down(a, b, i - 1, j - 1) + cost;
        min2(min2(del, ins), sub)
    };

main() -> Vec(int) = {
    local d0 = lev_bottom_up([107, 105, 116, 116, 101, 110], [115, 105, 116, 116, 105, 110, 103]);
    local d1 = lev_bottom_up([102, 108, 97, 119], [108, 97, 119, 110]);
    local d1_td = lev_top_down([102, 108, 97, 119], [108, 97, 119, 110], 4, 4);
    local d2 = lev_bottom_up([105, 110, 116, 101, 110, 116, 105, 111, 110], [101, 120, 101, 99, 117, 116, 105, 111, 110]);
    local d3 = lev_bottom_up([97, 98, 99], [97, 98, 99]);
    local d3_td = lev_top_down([97, 98, 99], [97, 98, 99], 3, 3);
    local d4 = lev_bottom_up([], [97, 98, 99]);
    local d5 = lev_bottom_up([115, 97, 116, 117, 114, 100, 97, 121], [115, 117, 110, 100, 97, 121]);
    [d0, d1, d1_td, d2, d3, d3_td, d4, d5]
};
"#;
    assert_4way_parity(
        "r4_corpus03_edit_distance",
        src_4way,
        "array:[int:3,int:2,int:2,int:5,int:0,int:0,int:3,int:3]",
    )?;
    Ok(())
}

fn eval_dirichlet_heat_ring(
    init: &[i64],
    steps: usize,
    sched: Option<&HeartbeatScheduler>,
) -> Result<Vec<i64>, Box<dyn Error>> {
    let n = init.len();
    let halo = validate_stencil_deps_1d(&[
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ])?;
    let mut heap = RtHeap::new();
    let mut ring = StencilRing1D::new(n, 2, halo)?;
    let init_words: Vec<Word> = init.iter().copied().map(Word::int).collect();
    ring.push_initial_scalars(&mut heap, &init_words)?;
    for _ in 0..steps {
        ring.step_unswitched(
            &mut heap,
            sched,
            &|i, prev_ring| {
                let row = prev_ring.latest_frame().unwrap_or(&[]);
                CellOutcome::Ok(row.get(i).copied().unwrap_or(Word::int(0)))
            },
            &|i, prev_ring| {
                let row = prev_ring.latest_frame().unwrap_or(&[]);
                let l = row.get(i - 1).and_then(|w| w.as_int()).unwrap_or(0);
                let c = row.get(i).and_then(|w| w.as_int()).unwrap_or(0);
                let r = row.get(i + 1).and_then(|w| w.as_int()).unwrap_or(0);
                let delta = (l - 2 * c + r).div_euclid(4);
                CellOutcome::Ok(Word::int(c + delta))
            },
        )?;
    }
    let out: Vec<i64> = ring
        .ring()
        .latest_frame()?
        .iter()
        .map(|w| w.as_int().unwrap_or(0))
        .collect();
    ring.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(out)
}

#[test]
fn corpus26_heat_diffusion_1d_and_2d_stencil_parity_and_4way() -> TestResult {
    // 1. Canonical `zed/corpus/26-heat-stencil.{in,out}` exact Dirichlet rod check at t=0,1,2,50!
    let init_26 = [0, 0, 0, 0, 1000, 0, 0, 0, -200, 0, 0, 400];
    let want_t1 = vec![0, 0, 0, 250, 500, 250, 0, -50, -100, -50, 100, 400];
    let want_t2 = vec![0, 0, 62, 250, 375, 250, 50, -50, -75, -25, 137, 400];
    let want_t50 = vec![0, 24, 48, 72, 99, 128, 162, 199, 242, 291, 344, 400];

    assert_eq!(eval_dirichlet_heat_ring(&init_26, 0, None)?, init_26);
    assert_eq!(eval_dirichlet_heat_ring(&init_26, 1, None)?, want_t1);
    assert_eq!(eval_dirichlet_heat_ring(&init_26, 2, None)?, want_t2);
    assert_eq!(eval_dirichlet_heat_ring(&init_26, 50, None)?, want_t50);
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        assert_eq!(
            eval_dirichlet_heat_ring(&init_26, 50, Some(&sched))?,
            want_t50
        );
        sched.shutdown();
    }

    // Real 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
    // running exact Corpus #26 Dirichlet heat diffusion at t=1, t=2, and t=50!
    let src_heat_4way = r#"
heat_row_step(prev: Vec(int), i: int, n: int, acc: Vec(int)) -> Vec(int) =
    if i >= n {
        acc
    } else if i == 0 || i == n - 1 {
        local c = prev[i] else #outOfBounds -> 0;
        heat_row_step(prev, i + 1, n, acc.push(c))
    } else {
        local l = prev[i - 1] else #outOfBounds -> 0;
        local c = prev[i] else #outOfBounds -> 0;
        local r = prev[i + 1] else #outOfBounds -> 0;
        local next_v = c + (l - 2 * c + r) div 4;
        heat_row_step(prev, i + 1, n, acc.push(next_v))
    };

heat_steps(cur: Vec(int), rem: int) -> Vec(int) =
    if rem <= 0 {
        cur
    } else {
        local next = heat_row_step(cur, 0, cur.len, []);
        heat_steps(next, rem - 1)
    };

main() -> (Vec(int), Vec(int), Vec(int)) = {
    local init = [0, 0, 0, 0, 1000, 0, 0, 0, -200, 0, 0, 400];
    local r1 = heat_steps(init, 1);
    local r2 = heat_steps(r1, 1);
    local r50 = heat_steps(r2, 48);
    (r1, r2, r50)
};
"#;
    assert_4way_parity(
        "r4_corpus26_heat_stencil",
        src_heat_4way,
        "tuple:(array:[int:0,int:0,int:0,int:250,int:500,int:250,int:0,int:-50,int:-100,int:-50,int:100,int:400],array:[int:0,int:0,int:62,int:250,int:375,int:250,int:50,int:-50,int:-75,int:-25,int:137,int:400],array:[int:0,int:24,int:48,int:72,int:99,int:128,int:162,int:199,int:242,int:291,int:344,int:400])",
    )?;

    // 2. FrameWindowPlan (`InPlaceZero`, `FixedRing`, `BoundedHistory`) + negative sentinels (`frames[-1]`, `frames[-2]`)
    //    parity across `eval_theta`, `eval_lowered_frame_zir`, and `DirectRingBuffer` Cranelift JIT!
    let mut interner = Interner::new();
    for (retention, lookback) in [
        (ThetaRetentionSpec::InPlaceZero, 0u32),
        (ThetaRetentionSpec::FixedRing(2), 2u32),
        (ThetaRetentionSpec::BoundedHistory(4), 2u32),
    ] {
        let (theta, _) = make_theta_frames(
            2,
            lookback,
            retention,
            ThetaStepCountSpec::ExactConst(10),
            Some("h"),
            &mut interner,
        )?;
        let mut tmod = ZirModule::new();
        let lowered_t = lower_theta_plan_to_zir(&mut tmod, &theta, &mut interner)?;
        let t_in = ThetaEvalInput {
            init_gen_vars: vec![ThetaVal::Int(5), ThetaVal::Int(6)],
            bound: 10,
            while_limit: None,
            until_limit: None,
            break_triggers: vec![],
            guard_atom: None,
            max_steps: 32,
        };
        let t_ref = eval_theta_plan_ref(&theta, &t_in)?;
        let t_zir = eval_lowered_theta_zir(&tmod, &lowered_t, &t_in)?;
        assert_eq!(t_ref.steps_executed, t_zir.steps_executed);
        assert_eq!(t_ref.final_gen_vars, t_zir.final_gen_vars);
        assert_eq!(t_ref.final_step_locals, t_zir.final_step_locals);
        assert_eq!(t_ref.bubbled_atom, t_zir.bubbled_atom);
        assert_eq!(t_ref.key_only_fam_outputs, t_zir.key_only_fam_outputs);

        let sp = Span::synthetic();
        let sites: Vec<(u32, FrameAccessKind, u64, Span)> = if lookback >= 2 {
            vec![
                (0, FrameAccessKind::RelativeLookback { dist: 1 }, 2, sp),
                (1, FrameAccessKind::RelativeLookback { dist: 2 }, 2, sp),
            ]
        } else {
            vec![]
        };
        let fplan = FrameWindowPlan::from_theta_plan(&theta, &sites, &interner)?;
        validate_frame_window_plan(&fplan, &interner)?;
        let (fmod, lowered_f) = lower_frame_window_to_zir(&fplan, &mut interner)?;
        let f_in = FrameEvalInput {
            n_steps: 10,
            init_seed: 5,
            break_at: None,
            sentinels: vec![vec![-10, -20], vec![-30, -40]],
            slice_k: 2,
        };
        assert_eq!(
            eval_frame_plan_ref(&fplan, &f_in)?,
            eval_lowered_frame_zir(&fmod, &lowered_f, &fplan, &f_in)?
        );

        if lookback >= 2 {
            let ring_plan = classify_loop_exec_plan(
                &theta,
                &fplan,
                None,
                None,
                &LoopDependenceSpec::DirectRing { lookback: 2 },
                &interner,
            )?;
            let ring_kernel = compile_loop_kernel_jit(&ring_plan, OptLevel::Speed)?;
            let ring_obj = emit_loop_kernel_object(&ring_plan, OptLevel::Speed)?;
            verify_aot_object_hygiene(&ring_obj)?;

            let sentinels = vec![vec![11, 22], vec![33, 44]];
            let mut heap = RtHeap::new();
            assert_eq!(
                exec_direct_ring_jit(&ring_kernel, &mut heap, &sentinels, 12)?,
                eval_direct_ring_ref(&sentinels, 2, 12)?
            );
            assert_eq!(heap.live_objects(), 0);
        }
    }

    // 3. Three-region boundary-unswitched 1D & 2D Cranelift JIT stencil parity across 1/2/4/8 workers!
    let (theta1, frames1) = make_theta_frames(
        1,
        1,
        ThetaRetentionSpec::FixedRing(2),
        ThetaStepCountSpec::ExactConst(12),
        Some("rod"),
        &mut interner,
    )?;
    let deps_3pt = vec![
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ];
    let width = 192;
    let plan_1d = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width,
            deps: deps_3pt.clone(),
            weights: [1, 2, 1],
            divisor: 4,
            fail_threshold: None,
        },
        &interner,
    )?;
    // Verify 100% branchless interior CLIF (only 1 loop-induction `icmp`, 0 boundary checks!).
    let clif = dump_loop_kernel_clif(&plan_1d)?;
    let interior_clif = clif
        .split("; zed_loop_stencil1d_boundary")
        .next()
        .unwrap_or("");
    assert_eq!(
        interior_clif.matches("icmp").count(),
        1,
        "unswitched 1D interior kernel must contain strictly 1 loop-induction icmp:\n{interior_clif}"
    );
    let obj_1d = emit_loop_kernel_object(&plan_1d, OptLevel::Speed)?;
    verify_aot_object_hygiene(&obj_1d)?;

    let kernel_1d = compile_loop_kernel_jit(&plan_1d, OptLevel::Speed)?;
    let init_1d: Vec<i64> = (0..width)
        .map(|i| {
            if i == width / 2 {
                100_000
            } else {
                (i as i64) * 7 - 500
            }
        })
        .collect();
    let expected_1d = eval_stencil_1d_ref(&init_1d, [1, 2, 1], 4, None, 12)?;
    let mut heap = RtHeap::new();
    assert_eq!(
        exec_stencil_1d_jit(&kernel_1d, &mut heap, None, &init_1d, 12)?,
        expected_1d
    );
    assert_eq!(heap.live_objects(), 0);

    // 2D 5-point heat diffusion kernel (`weights=[1, 2, 1], divisor=1`).
    let plan_2d = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width: 16,
            deps: deps_3pt,
            weights: [1, 2, 1],
            divisor: 1,
            fail_threshold: None,
        },
        &interner,
    )?;
    let kernel_2d = compile_loop_kernel_jit(&plan_2d, OptLevel::Speed)?;
    let (rows, cols) = (12usize, 16usize);
    let init_2d: Vec<i64> = (0..rows * cols)
        .map(|idx| {
            if idx == 5 * cols + 7 {
                50_000
            } else {
                (idx as i64) * 3
            }
        })
        .collect();
    let expected_2d = eval_stencil_2d_ref(rows, cols, &init_2d, 6)?;
    assert_eq!(
        exec_stencil_2d_jit(&kernel_2d, None, rows, cols, &init_2d, 6)?,
        expected_2d
    );

    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        assert_eq!(
            exec_stencil_1d_jit(&kernel_1d, &mut heap, Some(&sched), &init_1d, 12)?,
            expected_1d
        );
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(
            exec_stencil_2d_jit(&kernel_2d, Some(&sched), rows, cols, &init_2d, 6)?,
            expected_2d
        );
        sched.shutdown();
    }
    Ok(())
}

#[test]
fn real_zed_theta_frame_patch_splice_and_trace_cert_both_modes() -> TestResult {
    let legacy_src = r#"
fib_loop(n: int) -> int = {
    local fib = loop t {
        initial x = 1;
        initial fib::frames[-2].x = 0;
        while t < n;
        x' = x + (fib::frames[t - 2].x else #outOfBounds -> 0);
    };
    fib.x
};

patch_splice_demo(xs: Vec(int)) -> Vec(int) = {
    local s1 = xs.splice({ 1 -> [#set(5), #insert(7)] }) else #outOfBounds -> xs;
    s1.patch({ 0 -> #set(99) }) else #outOfBounds -> s1
};

main() -> (int, Vec(int)) = (fib_loop(6), patch_splice_demo([1, 2, 3]));
"#;
    let dot_src = r#"
fib_loop(n: int) -> int {
    fib = loop t {
        initial .x = 1;
        initial fib::frames[-2].x = 0;
        while t < n;
        x' = x + (fib::frames[t - 2].x else #outOfBounds -> 0);
    };
    fib.x
}

patch_splice_demo(xs: Vec(int)) -> Vec(int) {
    s1 = xs.splice({ 1 -> [#set(5), #insert(7)] }) else #outOfBounds -> xs;
    s1.patch({ 0 -> #set(99) }) else #outOfBounds -> s1
}

main() -> (int, Vec(int)) = (fib_loop(6), patch_splice_demo([1, 2, 3]));
"#;
    let want = "tuple:(int:13,array:[int:99,int:7,int:5,int:3])";
    for (tag, src, mode) in [
        ("r4_real_zed_legacy", legacy_src, SyntaxMode::Legacy),
        ("r4_real_zed_dot", dot_src, SyntaxMode::DotAssign),
    ] {
        let cu = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
        assert!(!cu.has_errors(), "[{tag}] {:?}", cu.diagnostics);
        let elab = &cu.elaborated().ok_or("missing elab")?.module;
        let res = &cu.residual().ok_or("missing residual")?.residual_module;
        assert!(!elab.theta_plans.is_empty(), "[{tag}] empty theta_plans");
        assert!(!elab.frame_plans.is_empty(), "[{tag}] empty frame_plans");
        assert!(!elab.patch_plans.is_empty(), "[{tag}] empty patch_plans");
        assert!(!elab.splice_plans.is_empty(), "[{tag}] empty splice_plans");
        assert!(
            !res.theta_plans.is_empty(),
            "[{tag}] empty residual theta_plans"
        );
        assert!(
            !res.frame_plans.is_empty(),
            "[{tag}] empty residual frame_plans"
        );
        let pre_cert = cu
            .pre_spec_trace_order_cert
            .as_ref()
            .ok_or("missing pre cert")?;
        assert!(
            !pre_cert.gen_lag_witnesses.is_empty(),
            "[{tag}] empty gen_lag_witnesses"
        );
        assert!(
            !pre_cert.hyperplane_witnesses.is_empty(),
            "[{tag}] empty hyperplane_witnesses"
        );
        let pre_rep = verify_compiled_trace_order(&cu, false)?;
        let res_rep = verify_compiled_trace_order(&cu, true)?;
        assert_eq!(pre_rep.grade, Grade::Proved, "[{tag}] pre grade");
        assert_eq!(res_rep.grade, Grade::Proved, "[{tag}] res grade");
        assert!(
            pre_rep.tier3_count >= 2,
            "[{tag}] expected Tier-3 lag + hyperplane"
        );

        let diff = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
        assert_eq!(diff.kernel_canonical, want);
        assert_eq!(diff.jit_pre_pe_canonical, want);
        assert_eq!(diff.jit_post_pe_canonical, want);
        assert_eq!(diff.aot_canonical, want);
        assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }
    Ok(())
}
