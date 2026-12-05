//! Hardware-PMU `1x -> 8x` scaling verification suite for `R4-01b/gen-parity`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Enforces:
//! 1. `r4_gen_edit_distance_wavefront_jit_on`: Corpus `#3` 2D wavefront Cranelift JIT
//!    (`rows = 16`, `cols = 64 -> 512`, 4 workers: `<= 9.0x` work & bytes),
//! 2. `r4_gen_heat_stencil_1d_frame_ring_steady_zero_alloc`: Corpus `#26` 1D heat stencil
//!    Cranelift JIT steady-state `StencilRing1D` step (`width = 512 -> 4_096`: `<= 9.0x` work,
//!    **`0 -> 0` B `BytesExpectation::ExpectZero`**!),
//! 3. `r4_gen_pipeline_ast_check_zir_hash_on`: full surface `gen-ast` -> `gen-check` ->
//!    `gen-zir` -> `alpha_hash_module` pipeline (`8 -> 64` loop fns: `<= 9.0x` work & bytes),
//! 4. `r4_gen_parent_chain_pointer_jump_on`: Corpus `#27` parent-chain pointer-jumping
//!    convergence waves over `RtHeap` `PVec` via `zed_rt::par_patch_pvec_owned` (`256 -> 2_048`
//!    nodes, 4 workers, bounded depth 8: `<= 9.0x` work & bytes),
//! 5. `r4_gen_bulk_patch_wave_proportional_on`: bulk `patch_pvec_owned` generational wave
//!    (`128 -> 1_024` edits on `2_048`-elem `PVec`: `<= 9.0x` work & bytes),
//! 6. `r4_gen_single_patch_pvec_ologn`: small single-point `patch_pvec_owned` on
//!    `4_096 -> 32_768`-elem `PVec` (`<= 2.0x` `O(log n)` work & bytes),
//! 7. Negative controls proving BOTH quadratic `O(n^2)` regression AND `ExpectZero`
//!    allocation violations fail loudly!

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_with_threads,
};
use zed_check::check_module_source;
use zed_check::elab::lower_gen_checked;
use zed_codegen::{
    CompiledLoopKernel, LoopDependenceSpec, OptLevel, classify_loop_exec_plan,
    compile_loop_kernel_jit, exec_edit_distance_jit, exec_stencil_1d_step_in_ring,
};
use zed_intern::Interner;
use zed_rt::{
    CellOutcome, DpDep2D, EditRank, HeapEditOp, HeapIndexEdit, HeapUpdateFn, HeartbeatConfig,
    HeartbeatScheduler, OwnedWord, PatchAtoms, RankPatchOutcome, RtError, RtHeap, StencilDep1D,
    StencilRing1D, Word, par_patch_pvec_owned, patch_pvec_owned, validate_stencil_deps_1d,
};
use zed_span::{FileId, Span};
use zed_zir::{
    FrameWindowPlan, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ZirType,
    alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy)]
struct NoopHeapOp;

impl HeapUpdateFn for NoopHeapOp {
    fn apply_heap_update(&self, _heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        Ok(OwnedWord::int(old.as_int().unwrap_or(0)))
    }
}

struct RingFixture {
    kernel: CompiledLoopKernel,
    ring: Option<StencilRing1D>,
    heap: RtHeap,
    prev: Vec<i64>,
    next: Vec<i64>,
}

impl Drop for RingFixture {
    fn drop(&mut self) {
        if let Some(r) = self.ring.take() {
            let _ = r.release_into(&mut self.heap);
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

struct PVecFixture {
    tag: usize,
    heap: RtHeap,
    base: Option<OwnedWord>,
    /// Pre-reserved sink for `OwnedWord` handles allocated inside measured
    /// closures; released ONLY in `Drop` outside the PMU measurement window.
    produced: Vec<OwnedWord>,
}

impl Drop for PVecFixture {
    fn drop(&mut self) {
        for w in self.produced.drain(..) {
            let _ = self.heap.release(w);
        }
        if let Some(b) = self.base.take() {
            let _ = self.heap.release(b);
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

struct PointerJumpFixture {
    heap: RtHeap,
    base: Option<OwnedWord>,
    indices: Vec<i64>,
    init_parents: Vec<i64>,
    cur_buf: Vec<i64>,
    /// Pre-reserved sink for `PVec` wave outputs; released ONLY in `Drop`
    /// outside the PMU measurement window.
    produced: Vec<OwnedWord>,
}

impl Drop for PointerJumpFixture {
    fn drop(&mut self) {
        if let Some(last) = self.produced.last() {
            let mut verified = false;
            if let Ok(vref) = last.as_ref(&self.heap)
                && let Ok(items) = self.heap.inspect_pvec_items(vref)
            {
                assert_eq!(items.len(), self.init_parents.len());
                for (i, w) in items.iter().enumerate() {
                    let expected_root = (i - (i % 8)) as i64;
                    assert_eq!(w.as_int(), Some(expected_root));
                }
                verified = true;
            }
            assert!(verified, "final pointer-jump pvec inspection failed");
        }
        for w in self.produced.drain(..) {
            let _ = self.heap.release(w);
        }
        if let Some(b) = self.base.take() {
            let _ = self.heap.release(b);
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

fn make_theta_frames(
    interner: &Interner,
    lookback: u32,
) -> Result<(ThetaLoopPlan, FrameWindowPlan), Box<dyn Error>> {
    let theta = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: lookback,
            retention: ThetaRetentionSpec::FixedRing(lookback.max(2)),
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
        ThetaStepCountSpec::ExactConst(64),
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        Span::synthetic(),
        interner,
    );
    let frames = FrameWindowPlan::from_theta_plan(&theta, &[], interner)?;
    Ok((theta, frames))
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    eprintln!(
        "[r4_generations_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn gen_pipeline_source(n_fns: usize) -> String {
    let mut src = String::with_capacity(n_fns * 160);
    for i in 0..n_fns {
        let _ = writeln!(
            src,
            "walk_{i}(v0: int) -> int = {{\n  local s = loop t {{\n    while t < 8;\n    initial v = v0 + {i};\n    v' = if v > 0 {{ v - 1 }} else {{ 0 }};\n  }};\n  s.v\n}};"
        );
    }
    src
}

fn make_chain_forest(n: usize) -> Vec<i64> {
    (0..n)
        .map(|i| {
            let off = i % 8;
            if off == 0 { i as i64 } else { (i - 1) as i64 }
        })
        .collect()
}

fn make_pointer_jump_fixture(n: usize) -> Result<RefCell<PointerJumpFixture>, Box<dyn Error>> {
    let init_parents = make_chain_forest(n);
    let mut heap = RtHeap::new();
    let init_words: Vec<OwnedWord> = init_parents.iter().copied().map(OwnedWord::int).collect();
    let init_refs: Vec<&OwnedWord> = init_words.iter().collect();
    let base = heap.alloc_pvec_owned(&init_refs)?;
    Ok(RefCell::new(PointerJumpFixture {
        heap,
        base: Some(base),
        indices: (0..n as i64).collect(),
        init_parents,
        cur_buf: vec![0i64; n],
        produced: Vec::with_capacity(16),
    }))
}

#[test]
fn r4_generations_hardware_pmu_scaling_suite() -> TestResult {
    let interner = Interner::new();
    let (theta1, frames1) = make_theta_frames(&interner, 1)?;
    let deps_3pt = vec![
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ];
    let halo_1d = validate_stencil_deps_1d(&deps_3pt)?;

    // 1. Corpus #3 Edit-Distance 2D Wavefront Cranelift JIT (`rows = 16`, `cols = 64 -> 512`, 4 workers).
    let edit_plan = classify_loop_exec_plan(
        &theta1,
        &frames1,
        None,
        None,
        &LoopDependenceSpec::Wavefront2D {
            rows: 17,
            cols: 513,
            deps: vec![
                DpDep2D { di: 1, dj: 0 },
                DpDep2D { di: 0, dj: 1 },
                DpDep2D { di: 1, dj: 1 },
            ],
            tile_rows: 16,
            tile_cols: 16,
        },
        &interner,
    )?;
    let edit_kernel = compile_loop_kernel_jit(&edit_plan, OptLevel::Speed)?;
    let edit_sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 16))?;
    let a_fixed: Vec<u8> = (0..16u8).map(|i| b'a' + (i % 7)).collect();
    let r_edit = check_scaling_with_threads(
        "r4_gen_edit_distance_wavefront_jit_on",
        64,
        3,
        |cols| {
            (0..cols)
                .map(|i| b'a' + ((i * 3) % 7) as u8)
                .collect::<Vec<u8>>()
        },
        |b| {
            let d = exec_edit_distance_jit(&edit_kernel, Some(&edit_sched), &a_fixed, b)
                .expect("edit distance JIT");
            assert!(d >= 0);
            d
        },
    )?;
    assert_report(
        &r_edit,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;
    edit_sched.shutdown();

    // 2. Corpus #26 1D Heat-Diffusion Stencil Steady-State `FrameRing` JIT (`0 -> 0` B `ExpectZero`!).
    let r_heat = check_scaling(
        "r4_gen_heat_stencil_1d_frame_ring_steady_zero_alloc",
        512,
        3,
        |width| {
            let plan = classify_loop_exec_plan(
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
            )
            .expect("valid 1D stencil plan");
            let kernel = compile_loop_kernel_jit(&plan, OptLevel::Speed).expect("compile 1D JIT");
            let mut heap = RtHeap::new();
            let mut ring = StencilRing1D::new(width, 2, halo_1d).expect("alloc stencil ring");
            let init_w: Vec<Word> = (0..width).map(|i| Word::int((i as i64) * 16)).collect();
            ring.push_initial_scalars(&mut heap, &init_w)
                .expect("push initial row");
            RefCell::new(RingFixture {
                kernel,
                ring: Some(ring),
                heap,
                prev: vec![0i64; width],
                next: vec![0i64; width],
            })
        },
        |cell| {
            let mut g = cell.borrow_mut();
            let RingFixture {
                kernel,
                ring,
                heap,
                prev,
                next,
            } = &mut *g;
            let ring_mut = ring.as_mut().expect("active stencil ring");
            for _ in 0..4 {
                exec_stencil_1d_step_in_ring(kernel, ring_mut, heap, None, prev, next)
                    .expect("steady stencil step");
            }
            next[0]
        },
    )?;
    assert_report(
        &r_heat,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 3. Full surface `gen-ast` -> `gen-check` -> `gen-zir` -> `alpha_hash_module` pipeline (`8 -> 64` fns).
    // Returns all owned compilation outputs so `zed-benchkit` drops them AFTER PMU stop.
    let r_pipe = check_scaling(
        "r4_gen_pipeline_ast_check_zir_hash_on",
        8,
        3,
        gen_pipeline_source,
        |src| {
            let mut int = Interner::new();
            let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut int);
            let lowered =
                lower_gen_checked(&parsed.arena, &resolved, &typed, &int).expect("lower gen");
            let h = alpha_hash_module(&lowered.module, &int).expect("alpha hash");
            (h, lowered, typed, resolved, parsed, int)
        },
    )?;
    assert_report(
        &r_pipe,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Corpus #27 Parent-Chain Pointer-Jumping Convergence Waves (`256 -> 2_048` nodes,
    // bounded depth 8) via real `zed_rt::par_patch_pvec_owned` over `RtHeap` `PVec` (4 workers).
    let pj_sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 16))?;
    let r_chain = check_scaling_with_threads(
        "r4_gen_parent_chain_pointer_jump_on",
        256,
        3,
        |n| make_pointer_jump_fixture(n).expect("build pointer-jump fixture"),
        |cell| {
            let mut g = cell.borrow_mut();
            let PointerJumpFixture {
                heap,
                base,
                indices,
                init_parents,
                cur_buf,
                produced,
            } = &mut *g;
            cur_buf.copy_from_slice(init_parents);
            let start_len = produced.len();
            for wave in 0..3usize {
                let base_ref = if wave == 0 {
                    base.as_ref().expect("pointer-jump base")
                } else {
                    produced.last().expect("previous wave pvec")
                };
                let outcome = par_patch_pvec_owned(
                    heap,
                    Some(&pj_sched),
                    base_ref,
                    indices,
                    wave,
                    &|pos, _| {
                        let p = cur_buf[pos] as usize;
                        CellOutcome::Ok(cur_buf[p])
                    },
                )
                .expect("par pointer jump wave");
                let mut applied = false;
                if let RankPatchOutcome::Applied(next_vec) = outcome {
                    if wave < 2 {
                        let vref = next_vec.as_ref(heap).expect("pvec ref");
                        let items = heap.inspect_pvec_items(vref).expect("inspect pvec items");
                        for (dst, w) in cur_buf.iter_mut().zip(items.iter()) {
                            *dst = w.as_int().expect("int parent");
                        }
                    }
                    produced.push(next_vec);
                    applied = true;
                }
                assert!(applied, "expected Applied outcome in pointer jump wave");
            }
            assert_eq!(produced.len(), start_len + 3);
            produced.len()
        },
    )?;
    assert_report(
        &r_chain,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;
    pj_sched.shutdown();

    // 5. Bulk `patch_pvec_owned` generational wave edits (`128 -> 1_024` edits on `2_048`-elem PVec).
    // Produced handles are stored in pre-reserved `produced` and released ONLY in `Drop`.
    let bulk_vals: Vec<OwnedWord> = (0..1_024i64).map(|i| OwnedWord::int(i * 7 + 1)).collect();
    let bulk_edits_1x: Vec<HeapIndexEdit<'_, NoopHeapOp>> = (0..128)
        .map(|i| HeapIndexEdit {
            index: (i * 2) as i64,
            rank: EditRank(i as i64),
            op: HeapEditOp::Set(&bulk_vals[i]),
        })
        .collect();
    let bulk_edits_8x: Vec<HeapIndexEdit<'_, NoopHeapOp>> = (0..1_024)
        .map(|i| HeapIndexEdit {
            index: (i * 2) as i64,
            rank: EditRank(i as i64),
            op: HeapEditOp::Set(&bulk_vals[i]),
        })
        .collect();
    let r_bulk = check_scaling(
        "r4_gen_bulk_patch_wave_proportional_on",
        128,
        3,
        |m| {
            let mut heap = RtHeap::new();
            let init: Vec<OwnedWord> = (0..2_048i64).map(OwnedWord::int).collect();
            let refs: Vec<&OwnedWord> = init.iter().collect();
            let base = heap.alloc_pvec_owned(&refs).expect("alloc bulk pvec");
            RefCell::new(PVecFixture {
                tag: m,
                heap,
                base: Some(base),
                produced: Vec::with_capacity(8),
            })
        },
        |cell| {
            let mut g = cell.borrow_mut();
            let PVecFixture {
                tag,
                heap,
                base,
                produced,
            } = &mut *g;
            let edits = if *tag == 128 {
                &bulk_edits_1x
            } else {
                &bulk_edits_8x
            };
            let b = base.as_ref().expect("base pvec");
            let outcome =
                patch_pvec_owned(heap, b, edits, PatchAtoms::default()).expect("bulk patch");
            let mut applied = false;
            if let RankPatchOutcome::Applied(patched) = outcome {
                produced.push(patched);
                applied = true;
            }
            assert!(applied, "expected Applied outcome in bulk patch");
            produced.len()
        },
    )?;
    assert_report(
        &r_bulk,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 6. Small `O(log n)` single-point `patch_pvec_owned` on `4_096 -> 32_768`-elem PVec (`<= 2.0x`).
    // Produced handles are stored in pre-reserved `produced` and released ONLY in `Drop`.
    let one_val = OwnedWord::int(999_999);
    let one_edit_1x = [HeapIndexEdit::<NoopHeapOp> {
        index: 2_047,
        rank: EditRank(0),
        op: HeapEditOp::Set(&one_val),
    }];
    let one_edit_8x = [HeapIndexEdit::<NoopHeapOp> {
        index: 16_383,
        rank: EditRank(0),
        op: HeapEditOp::Set(&one_val),
    }];
    let r_ologn = check_scaling(
        "r4_gen_single_patch_pvec_ologn",
        4_096,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let ws: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let rs: Vec<&OwnedWord> = ws.iter().collect();
            let base = heap.alloc_pvec_owned(&rs).expect("alloc ologn pvec");
            RefCell::new(PVecFixture {
                tag: n,
                heap,
                base: Some(base),
                produced: Vec::with_capacity(160),
            })
        },
        |cell| {
            let mut g = cell.borrow_mut();
            let PVecFixture {
                tag,
                heap,
                base,
                produced,
            } = &mut *g;
            let edits = if *tag == 4_096 {
                &one_edit_1x
            } else {
                &one_edit_8x
            };
            let b = base.as_ref().expect("base pvec");
            for _ in 0..32 {
                let outcome =
                    patch_pvec_owned(heap, b, edits, PatchAtoms::default()).expect("single patch");
                let mut applied = false;
                if let RankPatchOutcome::Applied(patched) = outcome {
                    produced.push(patched);
                    applied = true;
                }
                assert!(applied, "expected Applied outcome in single patch");
            }
            produced.len()
        },
    )?;
    assert_report(
        &r_ologn,
        WorkExpectation::Sublinear { max_ratio: 2.0 },
        BytesExpectation::MustAllocate,
        2.0,
        2.0,
    )?;

    // 7. Negative controls: prove BOTH quadratic complexity AND `ExpectZero` violations fail loudly!
    let quad_neg = check_scaling(
        "r4_gen_neg_quadratic",
        64,
        3,
        |n| {
            (0..n as u64)
                .map(|i| i.wrapping_mul(31) ^ 0x5A5A)
                .collect::<Vec<u64>>()
        },
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add((x ^ y).wrapping_mul(3));
                }
            }
            acc
        },
    );
    match quad_neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!(
                "[r4_generations_scaling] quadratic negative control rejected at {ratio:.2}x"
            );
            assert!(ratio > 20.0);
        }
        other => {
            return Err(format!("expected WorkLimitExceeded on O(n^2), got {other:?}").into());
        }
    }

    let alloc_rep = check_scaling(
        "r4_gen_neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| (0..n as u64).collect::<Vec<u64>>(),
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!(
                "[r4_generations_scaling] ExpectZero allocation negative control rejected cleanly"
            );
        }
        other => {
            return Err(format!(
                "expected UnexpectedAllocation on ExpectZero violation, got {other:?}"
            )
            .into());
        }
    }
    Ok(())
}
