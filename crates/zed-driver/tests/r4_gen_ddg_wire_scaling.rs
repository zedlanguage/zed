//! Hardware-PMU `1x -> 8x` scaling & negative controls for `R4` gen/frame/patch/wavefront + `R5-03` DDG.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, keep,
};
use zed_codegen::{
    BodyBinOp, BodyInst, JitConfig, JitModule, LoopBodyKind, LoopBodyProgram, OptLevel,
    compile_wavefront_hyperplane_jit, exec_wavefront_hyperplane_jit,
};
use zed_driver::{CompileConfig, MiddleEndLevel, compile_source, emit_module_ddg_ranks};
use zed_intern::{Interner, SymId};
use zed_rt::{
    FrameRetention, FrameRing, OwnedWord, RtContext, RtHeap, Word, plan_wavefront_hyperplane,
};
use zed_verify::verify_trace_order_cert;
use zed_zir::ZirModule;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LOGN_CAP: f64 = 2.0;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r4_gen_ddg_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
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

const PATCH_SPLICE_BENCH_SRC: &str = r#"
apply_patch(xs: Vec(int), d: Map(int, #set(int))) -> Vec(int) =
    xs.patch(d) else #outOfBounds -> xs;

apply_splice(xs: Vec(int), d: Map(int, #insert(int) | #set(int))) -> Vec(int) =
    xs.splice(d) else #outOfBounds -> xs;

main() -> int = 0;
"#;

struct CompiledPatchBench {
    jit: JitModule,
    patch_sym: SymId,
    splice_sym: SymId,
    set_atom: u32,
    insert_atom: u32,
}

impl CompiledPatchBench {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let cu = compile_source(
            "r4_patch_splice_bench.zed",
            PATCH_SPLICE_BENCH_SRC,
            CompileConfig::default(),
        )?;
        assert!(!cu.has_errors(), "{:?}", cu.diagnostics);
        let res = cu.residual().ok_or("missing residual")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: cu.atoms,
            },
        )?;
        let patch_sym = cu.interner.get("apply_patch").ok_or("no apply_patch")?;
        let splice_sym = cu.interner.get("apply_splice").ok_or("no apply_splice")?;
        let set_atom = cu.interner.get("set").ok_or("no set")?.0;
        let insert_atom = cu.interner.get("insert").ok_or("no insert")?.0;
        Ok(Self {
            jit,
            patch_sym,
            splice_sym,
            set_atom,
            insert_atom,
        })
    }

    fn make_inputs(
        &self,
        rt: &mut RtContext,
        n: usize,
        delta_k: usize,
        for_splice: bool,
    ) -> Result<(OwnedWord, OwnedWord), Box<dyn Error>> {
        let items: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
        let refs: Vec<&OwnedWord> = items.iter().collect();
        let pvec = rt.heap.alloc_pvec_owned(&refs)?;
        let stride = (n / delta_k.max(1)).max(1);
        let mut keys = Vec::with_capacity(delta_k);
        let mut vals = Vec::with_capacity(delta_k);
        for i in 0..delta_k {
            let idx = ((i * stride) % n) as i64;
            keys.push(OwnedWord::int(idx));
            let atom_id = if for_splice && i % 2 == 0 {
                self.insert_atom
            } else {
                self.set_atom
            };
            let pay = OwnedWord::int(idx * 3 + 7);
            vals.push(rt.heap.alloc_atom_payload_owned(atom_id, &pay)?);
        }
        let pairs: Vec<(&OwnedWord, &OwnedWord)> = keys.iter().zip(vals.iter()).collect();
        let delta = rt.heap.alloc_pmap_owned(&pairs)?;
        for v in vals {
            rt.heap.release(v)?;
        }
        Ok((pvec, delta))
    }
}

#[test]
fn r4_patch_pvec_fixed_delta_o_log_n_pmu_scaling() -> BenchRes {
    let bench = CompiledPatchBench::compile()?;
    let mut rt_s = RtContext::default();
    let mut rt_l = RtContext::default();
    let (xs_s, d_s) = bench.make_inputs(&mut rt_s, 1024, 16, false)?;
    let (xs_l, d_l) = bench.make_inputs(&mut rt_l, 8192, 16, false)?;
    let rep = check_scaling(
        "r4_compiled_patch_delta16_n1024_to_8192_ologn",
        1024,
        7,
        |n| n == 8192,
        |&is_large| {
            let (rt, xs, d) = if is_large {
                (&mut rt_l, &xs_l, &d_l)
            } else {
                (&mut rt_s, &xs_s, &d_s)
            };
            let out = bench
                .jit
                .call_by_name_owned(bench.patch_sym, rt, &[black_box(xs), black_box(d)])
                .expect("jit apply_patch");
            let tag = out.tag();
            rt.heap.release(out).expect("release patched");
            black_box(tag)
        },
    )?;
    rt_s.heap.release(xs_s)?;
    rt_s.heap.release(d_s)?;
    rt_l.heap.release(xs_l)?;
    rt_l.heap.release(d_l)?;
    assert_eq!((rt_s.heap.live_objects(), rt_l.heap.live_objects()), (0, 0));
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: LOGN_CAP,
        },
        BytesExpectation::MustAllocate,
        LOGN_CAP,
        LOGN_CAP,
    )
}

#[test]
fn r4_splice_pvec_fixed_delta_o_log_n_pmu_scaling() -> BenchRes {
    let bench = CompiledPatchBench::compile()?;
    let mut rt_s = RtContext::default();
    let mut rt_l = RtContext::default();
    let (xs_s, d_s) = bench.make_inputs(&mut rt_s, 1024, 16, true)?;
    let (xs_l, d_l) = bench.make_inputs(&mut rt_l, 8192, 16, true)?;
    let rep = check_scaling(
        "r4_compiled_splice_delta16_n1024_to_8192_ologn",
        1024,
        7,
        |n| n == 8192,
        |&is_large| {
            let (rt, xs, d) = if is_large {
                (&mut rt_l, &xs_l, &d_l)
            } else {
                (&mut rt_s, &xs_s, &d_s)
            };
            let out = bench
                .jit
                .call_by_name_owned(bench.splice_sym, rt, &[black_box(xs), black_box(d)])
                .expect("jit apply_splice");
            let tag = out.tag();
            rt.heap.release(out).expect("release spliced");
            black_box(tag)
        },
    )?;
    rt_s.heap.release(xs_s)?;
    rt_s.heap.release(d_s)?;
    rt_l.heap.release(xs_l)?;
    rt_l.heap.release(d_l)?;
    assert_eq!((rt_s.heap.live_objects(), rt_l.heap.live_objects()), (0, 0));
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: LOGN_CAP,
        },
        BytesExpectation::MustAllocate,
        LOGN_CAP,
        LOGN_CAP,
    )
}

#[test]
fn r4_splice_pvec_growing_delta_linear_pmu_scaling() -> BenchRes {
    let bench = CompiledPatchBench::compile()?;
    let mut rt_s = RtContext::default();
    let mut rt_l = RtContext::default();
    let (xs_s, d_s) = bench.make_inputs(&mut rt_s, 8192, 16, true)?;
    let (xs_l, d_l) = bench.make_inputs(&mut rt_l, 8192, 128, true)?;
    let rep = check_scaling(
        "r4_compiled_splice_n8192_delta16_to_128",
        16,
        5,
        |n| n == 128,
        |&is_large| {
            let (rt, xs, d) = if is_large {
                (&mut rt_l, &xs_l, &d_l)
            } else {
                (&mut rt_s, &xs_s, &d_s)
            };
            let out = bench
                .jit
                .call_by_name_owned(bench.splice_sym, rt, &[black_box(xs), black_box(d)])
                .expect("jit apply_splice");
            let tag = out.tag();
            rt.heap.release(out).expect("release spliced");
            black_box(tag)
        },
    )?;
    rt_s.heap.release(xs_s)?;
    rt_s.heap.release(d_s)?;
    rt_l.heap.release(xs_l)?;
    rt_l.heap.release(d_l)?;
    assert_eq!((rt_s.heap.live_objects(), rt_l.heap.live_objects()), (0, 0));
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 2.5 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

fn build_ring(cap: u32) -> Result<FrameRing, Box<dyn Error>> {
    let mut heap = RtHeap::new();
    let mut ring = FrameRing::new(FrameRetention::FixedRing(cap), 2)?;
    for step in 0..i64::from(cap) * 2 {
        ring.push_scalars(&mut heap, &[Word::int(step), Word::int(step * 3)])?;
    }
    Ok(ring)
}

#[test]
fn r4_frame_ring_get_rel_o1_zero_alloc_pmu_scaling() -> BenchRes {
    let small = build_ring(64)?;
    let large = build_ring(512)?;
    let rep = check_scaling(
        "r4_frame_ring_get_rel_cap64_to_512_o1",
        64,
        9,
        |n| n == 512,
        |&is_large| {
            let ring = if is_large { &large } else { &small };
            let mut acc = 0i64;
            for j in 0..256u64 {
                let w = ring.get_relative_or_oob(black_box((j % 32) + 1), 1);
                acc = acc.wrapping_add(w.as_int().unwrap_or(0));
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear { max_ratio: O1_CAP },
        BytesExpectation::ExpectZero,
        O1_CAP,
        O1_CAP,
    )
}

fn make_loop_body(
    kind: LoopBodyKind,
    param_count: u32,
    insts: Vec<BodyInst>,
    result_slot: u32,
) -> LoopBodyProgram {
    let module_alpha_digest = zed_hash::Digest::ZERO;
    let digest = zed_codegen::compute_loop_body_digest(
        kind,
        param_count,
        &insts,
        result_slot,
        false,
        module_alpha_digest,
    );
    LoopBodyProgram {
        kind,
        param_count,
        insts,
        result_slot,
        has_guard_fail: false,
        module_alpha_digest,
        digest,
    }
}

#[test]
fn r4_wavefront_hyperplane_linear_pmu_scaling() -> BenchRes {
    let deps: [&[i32]; 2] = [&[1, 0], &[0, 1]];
    let sched = plan_wavefront_hyperplane(&[1, 1], &deps)?;
    let body = make_loop_body(
        LoopBodyKind::Wavefront2D,
        3,
        vec![
            BodyInst::Param(0),
            BodyInst::Param(1),
            BodyInst::Bin(BodyBinOp::Add, 0, 1),
            BodyInst::Param(2),
            BodyInst::Bin(BodyBinOp::BitXor, 2, 3),
        ],
        4,
    );
    let kernel = compile_wavefront_hyperplane_jit(sched, &body, OptLevel::Speed)?;
    let mut small_grid = vec![0i64; 16 * 32];
    let mut large_grid = vec![0i64; 16 * 256];
    let rep = check_scaling(
        "r4_wavefront_hyperplane_512_to_4096_cells",
        32,
        5,
        |n| n == 256,
        |&is_large| {
            let (cols, grid) = if is_large {
                (256usize, &mut large_grid)
            } else {
                (32usize, &mut small_grid)
            };
            let res = exec_wavefront_hyperplane_jit(&kernel, &[16, cols], &deps, grid, 1);
            assert!(res.is_ok());
            keep(&grid.len());
            black_box(grid[grid.len() - 1])
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

fn prepare_loop_module(n_loops: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut src = String::new();
    for i in 0..n_loops {
        let _ = writeln!(
            src,
            "f{i}(n: int) -> int = {{ local w = loop t {{ initial x = {i}; initial w::frames[-2].x = 0; while t < n; x' = x + (w::frames[t - 2].x else #outOfBounds -> 0) + 1; }}; w.x }};"
        );
    }
    src.push_str("main() -> int = f0(4);\n");
    let cu = compile_source(
        "ddg_loop_bench.zed",
        &src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(!cu.has_errors(), "{:?}", cu.diagnostics);
    let mut m = cu.elaborated().ok_or("no elab")?.module.clone();
    m.ddg_ranks.clear();
    assert!(m.theta_plans.len() >= n_loops);
    assert!(m.frame_plans.len() >= n_loops);
    Ok((m, cu.interner))
}

#[test]
fn r4_ddg_trace_cert_emit_linear_pmu_scaling() -> BenchRes {
    let (small_m, small_i) = prepare_loop_module(8)?;
    let (large_m, large_i) = prepare_loop_module(64)?;
    let rep = check_scaling(
        "r4_ddg_trace_cert_emit_8_to_64_loops",
        8,
        3,
        |n| n == 64,
        |&is_large| {
            let (base, interner) = if is_large {
                (&large_m, &large_i)
            } else {
                (&small_m, &small_i)
            };
            let mut m = base.clone();
            let cert = emit_module_ddg_ranks(&mut m, interner).expect("emit ddg");
            let vrep = verify_trace_order_cert(&m, &cert, interner).expect("verify cert");
            black_box((cert.gen_lag_witnesses.len(), vrep.tier3_count))
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r4_gen_ddg_negative_controls_3_of_3() -> BenchRes {
    let quad = check_scaling(
        "r4_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r4_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r4_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
