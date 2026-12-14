//! `Wave O22B` driver-level verification of the `d`-D affine wavefront codegen:
//! - `decide_affine_wavefront_dispatch` certificates (`mode`, unimodular shear, tile
//!   extents, SIMD step `v in ker(n)`, strip width, frontier ring width) on 2D
//!   Levenshtein, 2D skewed, 3D LCS, 3D skewed, and 4D hypergrid shapes plus every
//!   serial fallback reason (`--no-threads`, thread-less targets, single worker,
//!   sub-quantum, single tile wave),
//! - CLIF proof that the Cranelift strip kernel emits real `i32x4` / `i64x2` vector ops
//!   (`iadd`, `smin`, `icmp`, `bitselect`, `insertlane`, `extractlane`),
//! - native JIT SIMD strip kernels plugged into `zed_rt_wf_affine_nd_run` producing
//!   grids bit-identical to the scalar point-level reference across `1..=8` workers,
//!   scalar one-lane dispatch, and `--no-threads`,
//! - the self-hosted `rt/wavefront_affine.zed` mirror matching the Rust oracle.

#[path = "r10_wave_o22b_nd_wavefront/selfhost.rs"]
mod selfhost;

use std::error::Error;

use zed_codegen::strategy::TargetKind;
use zed_codegen::{
    AffineSerialReason, AffineSimdStripKernelSpec, AffineStripCombine, AffineStripElem,
    AffineWavefrontDispatchPolicy, OptLevel, affine_simd_for_target,
    compile_affine_wavefront_simd_strip_jit, decide_affine_wavefront_dispatch,
    dump_affine_wavefront_simd_clif, emit_affine_wavefront_simd_object,
};
use zed_rt::{AffineDispatchMode, AffineSimdTarget};

type TestResult = Result<(), Box<dyn Error>>;

const LEV: [&[i32]; 3] = [&[1, 0], &[0, 1], &[1, 1]];
const SKEW2: [&[i32]; 2] = [&[1, 0], &[1, -1]];
const LCS3: [&[i32]; 4] = [&[1, 0, 0], &[0, 1, 0], &[0, 0, 1], &[1, 1, 1]];
const SKEW3: [&[i32]; 3] = [&[1, 0, -1], &[0, 1, 0], &[0, 0, 1]];
const GRID4: [&[i32]; 4] = [&[1, 0, 0, 0], &[0, 1, 0, 0], &[0, 0, 1, 0], &[0, 0, 0, 1]];

fn cpu(threads: usize) -> AffineWavefrontDispatchPolicy {
    AffineWavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, false, threads)
}

fn bytes(len: usize, seed: u64) -> Vec<u8> {
    let mut s = seed;
    (0..len)
        .map(|_| {
            s = s
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            b"ACGT"[(s >> 62) as usize]
        })
        .collect()
}

#[test]
fn dispatch_certificates_for_all_shapes() -> TestResult {
    let lev = decide_affine_wavefront_dispatch(&[320, 320], &[1, 1], &LEV, &cpu(8))?;
    assert_eq!(
        (lev.mode, lev.serial_reason),
        (AffineDispatchMode::ParallelTiled, None)
    );
    assert_eq!(
        (
            lev.unimodular_shear.as_slice(),
            lev.shear_inverse.as_slice()
        ),
        (&[1i64, 0, 0, 1][..], &[1i64, 0, 0, 1][..])
    );
    assert_eq!(
        (lev.simd_step_vec.as_deref(), lev.simd_lane_stride),
        (Some(&[1i64, -1][..]), 319)
    );
    assert_eq!(
        (lev.simd_lanes, lev.frontier_ring_width, lev.workers),
        (8, 3, 8)
    );
    assert!(lev.p_max >= 16 && lev.tile_extents.iter().product::<usize>() <= 65_536);
    let sk2 = decide_affine_wavefront_dispatch(&[256, 256], &[2, 1], &SKEW2, &cpu(8))?;
    assert_eq!(
        (sk2.mode, sk2.unimodular_shear.as_slice()),
        (AffineDispatchMode::ParallelTiled, &[1i64, 0, 1, 1][..])
    );
    assert_eq!(
        (sk2.shear_inverse.as_slice(), sk2.simd_step_vec.as_deref()),
        (&[1i64, 0, -1, 1][..], Some(&[1i64, -2][..]))
    );
    let lcs = decide_affine_wavefront_dispatch(&[48, 48, 48], &[1, 1, 1], &LCS3, &cpu(8))?;
    assert_eq!(
        (lcs.mode, lcs.simd_step_vec.as_deref(), lcs.simd_lane_stride),
        (
            AffineDispatchMode::ParallelTiled,
            Some(&[0i64, 1, -1][..]),
            47
        )
    );
    assert_eq!(lcs.frontier_ring_width, 4);
    let sk3 = decide_affine_wavefront_dispatch(&[32, 32, 32], &[2, 1, 1], &SKEW3, &cpu(8))?;
    assert_eq!(
        (sk3.mode, sk3.serial_reason),
        (
            AffineDispatchMode::Serial,
            Some(AffineSerialReason::SubQuantumDomain)
        )
    );
    assert_eq!(sk3.unimodular_shear, vec![1, 0, 0, 0, 1, 0, 1, 0, 1]);
    let sk3p = decide_affine_wavefront_dispatch(
        &[32, 32, 32],
        &[2, 1, 1],
        &SKEW3,
        &cpu(8).with_min_work_quantum(4096),
    )?;
    assert_eq!(sk3p.mode, AffineDispatchMode::ParallelTiled);
    let g4 = decide_affine_wavefront_dispatch(&[10; 4], &[1; 4], &GRID4, &cpu(8))?;
    assert_eq!(
        (g4.simd_step_vec.as_deref(), g4.serial_reason),
        (
            Some(&[0i64, 0, 1, -1][..]),
            Some(AffineSerialReason::SubQuantumDomain)
        )
    );
    Ok(())
}

#[test]
fn dispatch_serial_fallbacks_and_simd_targets() -> TestResult {
    let no_thr = AffineWavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, true, 8);
    let s0 = decide_affine_wavefront_dispatch(&[320, 320], &[1, 1], &LEV, &no_thr)?;
    assert_eq!(
        (s0.mode, s0.serial_reason, s0.workers),
        (
            AffineDispatchMode::Serial,
            Some(AffineSerialReason::NoThreadsFlag),
            1
        )
    );
    let wasm = AffineWavefrontDispatchPolicy::for_target(TargetKind::WasmScalar, false, 8);
    let w = decide_affine_wavefront_dispatch(&[320, 320], &[1, 1], &LEV, &wasm)?;
    assert_eq!(
        (w.serial_reason, w.simd_lanes),
        (Some(AffineSerialReason::TargetNoThreads), 1)
    );
    let one = decide_affine_wavefront_dispatch(&[320, 320], &[1, 1], &LEV, &cpu(1))?;
    assert_eq!(one.serial_reason, Some(AffineSerialReason::SingleWorker));
    let line = decide_affine_wavefront_dispatch(&[100_000], &[1], &[&[1]], &cpu(8))?;
    assert_eq!(
        (line.serial_reason, line.simd_step_vec, line.simd_lanes),
        (Some(AffineSerialReason::SingleTileWave), None, 1)
    );
    assert!(decide_affine_wavefront_dispatch(&[8, 8], &[1, 1], &[&[1, -1]], &cpu(8)).is_err());
    assert_eq!(
        affine_simd_for_target(TargetKind::Arm64Neon),
        AffineSimdTarget::I32X4
    );
    assert_eq!(affine_simd_for_target(TargetKind::X86_64Avx512).lanes(), 8);
    assert_eq!(affine_simd_for_target(TargetKind::McuCortexM).lanes(), 1);
    assert!(cpu(8).allows_parallel() && !no_thr.allows_parallel() && !wasm.allows_parallel());
    Ok(())
}

fn lev_spec(m: usize, n: usize, elem: AffineStripElem) -> AffineSimdStripKernelSpec {
    AffineSimdStripKernelSpec::levenshtein(m, n, elem)
}

#[test]
fn simd_strip_clif_emits_real_vector_ops() -> TestResult {
    let clif4 = dump_affine_wavefront_simd_clif(&lev_spec(63, 63, AffineStripElem::I32X4))?;
    for op in [
        "i32x4",
        "iadd",
        "smin",
        "icmp",
        "bitselect",
        "insertlane",
        "extractlane",
        "splat",
    ] {
        assert!(
            clif4.contains(op),
            "I32X4 strip CLIF must contain `{op}`:\n{clif4}"
        );
    }
    assert!(!clif4.contains("i64x2"));
    let clif2 = dump_affine_wavefront_simd_clif(&lev_spec(63, 63, AffineStripElem::I64X2))?;
    for op in [
        "i64x2",
        "iadd",
        "icmp",
        "bitselect",
        "insertlane",
        "extractlane",
    ] {
        assert!(
            clif2.contains(op),
            "I64X2 strip CLIF must contain `{op}`:\n{clif2}"
        );
    }
    assert!(!clif2.contains("i32x4"));
    assert!(
        !emit_affine_wavefront_simd_object(
            &lev_spec(15, 15, AffineStripElem::I64X2),
            OptLevel::Speed
        )?
        .is_empty()
    );
    let mut bad = lev_spec(8, 8, AffineStripElem::I32X4);
    bad.combine = AffineStripCombine::SumWrap;
    assert!(
        dump_affine_wavefront_simd_clif(&bad).is_err(),
        "I32X4 wrapping sums are rejected"
    );
    let mut bad_w = lev_spec(8, 8, AffineStripElem::I64X2);
    bad_w.weights.pop();
    assert!(compile_affine_wavefront_simd_strip_jit(&bad_w, OptLevel::Speed).is_err());
    let mut bad_cost = lev_spec(8, 8, AffineStripElem::I64X2);
    bad_cost.cost_dep = Some(9);
    assert!(dump_affine_wavefront_simd_clif(&bad_cost).is_err());
    let one_d = AffineSimdStripKernelSpec {
        dims: vec![16],
        normal: vec![1],
        deps: vec![vec![1]],
        weights: vec![1],
        cost_dep: None,
        ..lev_spec(1, 1, AffineStripElem::I64X2)
    };
    assert!(
        dump_affine_wavefront_simd_clif(&one_d).is_err(),
        "SIMD strips need d >= 2"
    );
    let mut cyclic = lev_spec(8, 8, AffineStripElem::I64X2);
    cyclic.deps[0] = vec![-1, 0];
    assert!(dump_affine_wavefront_simd_clif(&cyclic).is_err());
    Ok(())
}

fn lev_cost(a: &[u8], b: &[u8]) -> Vec<i64> {
    let cols = b.len() + 1;
    (0..(a.len() + 1) * cols)
        .map(|f| {
            let (r, c) = (f / cols, f % cols);
            if r == 0 || c == 0 {
                0
            } else {
                i64::from(a[r - 1] != b[c - 1])
            }
        })
        .collect()
}

fn check_jit_parity(spec: &AffineSimdStripKernelSpec, cost: &[i64]) -> TestResult {
    let want = spec.reference_grid(cost)?;
    let kernel = compile_affine_wavefront_simd_strip_jit(spec, OptLevel::Speed)?;
    assert_eq!(kernel.spec(), spec);
    assert_ne!(kernel.strip_fn() as usize, 0);
    for workers in 1..=8usize {
        let got = kernel.run(workers, true, false, 4_096, cost)?;
        assert_eq!(got, want, "{}: SIMD strips, workers={workers}", spec.symbol);
    }
    assert_eq!(
        kernel.run(4, false, false, 4_096, cost)?,
        want,
        "{}: scalar lanes",
        spec.symbol
    );
    assert_eq!(
        kernel.run(8, true, true, 4_096, cost)?,
        want,
        "{}: --no-threads",
        spec.symbol
    );
    Ok(())
}

fn shape(
    symbol: &str,
    dims: &[usize],
    normal: &[i64],
    deps: &[&[i32]],
    combine: AffineStripCombine,
    elem: AffineStripElem,
) -> AffineSimdStripKernelSpec {
    AffineSimdStripKernelSpec {
        symbol: symbol.to_owned(),
        dims: dims.to_vec(),
        normal: normal.to_vec(),
        deps: deps.iter().map(|d| d.to_vec()).collect(),
        weights: (1..=deps.len() as i64).collect(),
        cost_dep: None,
        combine,
        elem,
    }
}

#[test]
fn jit_simd_strips_bit_identical_across_threads() -> TestResult {
    let (a, b) = (bytes(319, 21), bytes(319, 22));
    let cost = lev_cost(&a, &b);
    for elem in [AffineStripElem::I64X2, AffineStripElem::I32X4] {
        check_jit_parity(&lev_spec(319, 319, elem), &cost)?;
    }
    let none: &[i64] = &[];
    let min = AffineStripCombine::MinPlus;
    let sum = AffineStripCombine::SumWrap;
    check_jit_parity(
        &shape(
            "wf_skew2",
            &[256, 256],
            &[2, 1],
            &SKEW2,
            sum,
            AffineStripElem::I64X2,
        ),
        none,
    )?;
    check_jit_parity(
        &shape(
            "wf_lcs3",
            &[48, 48, 48],
            &[1, 1, 1],
            &LCS3,
            min,
            AffineStripElem::I32X4,
        ),
        none,
    )?;
    check_jit_parity(
        &shape(
            "wf_skew3",
            &[32, 32, 32],
            &[2, 1, 1],
            &SKEW3,
            sum,
            AffineStripElem::I64X2,
        ),
        none,
    )?;
    check_jit_parity(
        &shape(
            "wf_grid4",
            &[10; 4],
            &[1; 4],
            &GRID4,
            min,
            AffineStripElem::I64X2,
        ),
        none,
    )?;
    let fallback = shape(
        "wf_fallback",
        &[24, 24],
        &[1, 2],
        &[&[-1, 1], &[0, 1]],
        sum,
        AffineStripElem::I64X2,
    );
    check_jit_parity(&fallback, none)?;
    let short = compile_affine_wavefront_simd_strip_jit(
        &lev_spec(4, 4, AffineStripElem::I64X2),
        OptLevel::Fast,
    )?;
    assert!(
        short.run(2, true, false, 1, &cost[..3]).is_err(),
        "cost length is validated"
    );
    Ok(())
}

#[test]
fn selfhost_wavefront_affine_mirror_matches_rust_oracle() -> TestResult {
    selfhost::selfhost_affine_probe_matches_rust_oracle()
}
