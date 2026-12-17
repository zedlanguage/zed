//! Hardware-PMU `1x -> 8x` scaling & zero-allocation benchmarks for `crates/zed-codegen` Slice C3.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::analyze_module_opts;
use zed_codegen::intrinsics::target_intrinsic_lowering;
use zed_codegen::static_syscall_elf::{
    MinimalStaticPlan, StaticElfArch, StaticWrite, emit_minimal_static_elf,
};
use zed_codegen::wavefront_affine::{AffineSimdStripKernelSpec, AffineStripElem};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::intrinsics::{IntrinsicId, cpu_feat};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    TargetArch, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn build_proof_opts_module(n_funcs: usize) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = bounded_i64(0, 100_000);
    let mut b = ModuleBuilder::new();
    for i in 0..n_funcs {
        let name = interner.intern(&format!("fn_{i}"));
        let (fid, root, ps) = b.begin_function(
            name,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (_, one) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        let (_, s1) = b.emit_prim(root, PrimOp::Add, &[ps[0], ps[1]], int_f.clone(), sp)?;
        let (_, s2) = b.emit_prim(root, PrimOp::Add, &[s1, one], int_f.clone(), sp)?;
        b.set_region_results(root, &[s2])?;
    }
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    Ok((zir, rc))
}

fn assert_linear_alloc(rep: &ScalingReport) {
    assert!(
        rep.work_ratio <= HARD_LIMIT_RATIO,
        "{} exceeded {:.1}x hard work cap: {rep:?}",
        rep.name,
        HARD_LIMIT_RATIO
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded {:.1}x preferred work target: {rep:?}",
        rep.name,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} fell outside linear work bounds: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok()
            && rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "{} bytes scaling violated <= 9.0x: {rep:?}",
        rep.name
    );
}

#[test]
fn zed_codegen_slice_c3_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. `static_syscall_elf::emit_minimal_static_elf` (1x -> 8x writes: 64 -> 512).
    let elf_rep = check_scaling_allocating(
        "c3_static_syscall_elf_emit_x64",
        64,
        3,
        |n| MinimalStaticPlan {
            writes: (0..n)
                .map(|i| StaticWrite {
                    fd: if i % 2 == 0 { 1 } else { 2 },
                    bytes: format!("line-{i:04}\n").into_bytes(),
                })
                .collect(),
            exit_code: 0,
        },
        |plan| {
            let elf = emit_minimal_static_elf(plan, StaticElfArch::X86_64);
            assert!(elf.starts_with(b"\x7fELF"));
            black_box(elf.len())
        },
    )?;
    eprintln!("PMU[1] {elf_rep:?}");
    assert_linear_alloc(&elf_rep);

    // 2. `proof_opts::analyze_module_opts` (1x -> 8x functions: 16 -> 128).
    let opts_rep = check_scaling_allocating(
        "c3_proof_opts_analyze_module",
        16,
        3,
        |n| build_proof_opts_module(n).expect("valid proof_opts module"),
        |(zir, rc)| {
            let plan = analyze_module_opts(zir, rc, true);
            black_box(plan.stats.unboxed_scalars)
        },
    )?;
    eprintln!("PMU[2] {opts_rep:?}");
    assert_linear_alloc(&opts_rep);

    // 3. `intrinsics::target_intrinsic_lowering` (1x -> 8x zero-alloc linear scan).
    let intr_rep = check_scaling(
        "c3_intrinsics_lowering_zero_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let mask = cpu_feat::POPCNT | cpu_feat::SSE41 | cpu_feat::AVX2 | cpu_feat::FMA;
            let mut hits = 0usize;
            for i in 0..n {
                let id = IntrinsicId::ALL[i % IntrinsicId::ALL.len()];
                if target_intrinsic_lowering(TargetArch::X86_64, mask, id).is_native() {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    eprintln!("PMU[3] {intr_rep:?}");
    assert!(intr_rep.work_ratio <= PREFERRED_RATIO, "{intr_rep:?}");
    assert!(intr_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok());

    // 4. `wavefront_affine::eval_cell_ref` O(1) per-cell lookup across 1x -> 8x grid size (ExpectZero).
    let cell_rep = check_scaling(
        "c3_wavefront_affine_eval_cell_o1",
        64,
        3,
        |n| {
            let spec = AffineSimdStripKernelSpec::levenshtein(n, n, AffineStripElem::I64X2);
            let vol = (n + 1) * (n + 1);
            let grid: Vec<i64> = (0..vol).map(|i| (i % 17) as i64).collect();
            let cost = vec![1i64; vol];
            (spec, n, grid, cost)
        },
        |(spec, n, grid, cost)| {
            let mut acc = 0i64;
            let stride = n + 1;
            for rep in 0..512 {
                let r = 1 + (rep % (*n - 1));
                let c = 1 + ((rep * 7) % (*n - 1));
                acc = acc.wrapping_add(spec.eval_cell_ref(&[r, c], r * stride + c, grid, cost));
            }
            black_box(acc)
        },
    )?;
    eprintln!("PMU[4] {cell_rep:?}");
    assert!(
        cell_rep.work_ratio <= 1.5,
        "O(1) eval_cell_ref exceeded 1.5x: {cell_rep:?}"
    );
    assert!(cell_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok());

    // 5. Negative control A: quadratic O(n^2) work MUST trigger `WorkLimitExceeded`.
    let quad = check_scaling(
        "c3_neg_control_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 6. Negative control B: unexpected heap allocation under `ExpectZero` MUST trigger `UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "c3_neg_control_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
