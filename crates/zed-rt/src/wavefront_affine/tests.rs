//! Unit tests for the `d`-D tiled integer-affine wavefront engine: shape validation,
//! unimodular skew construction and verification, SIMD step solving, tile planning,
//! and dispatch-mode selection (execution parity lives in `tests_exec.rs`).

use super::*;

pub(super) type TestResult = Result<(), Box<dyn std::error::Error>>;

pub(super) const LEV_DEPS: [&[i32]; 3] = [&[1, 0], &[0, 1], &[1, 1]];

pub(super) fn lev_plan(m: usize, n: usize, policy: &AffineTilePolicy) -> AffineTilePlan {
    plan_affine_wavefront(&[m + 1, n + 1], &[1, 1], &LEV_DEPS, policy).expect("lev plan")
}

#[test]
fn spec_validation_lag_and_bounds() -> TestResult {
    let spec = AffineWavefrontSpec::new(&[320, 320], &[1, 1], &LEV_DEPS)?;
    assert_eq!(
        (spec.lag(), spec.frontier_ring_width(), spec.min_step()),
        (2, 3, 1)
    );
    assert_eq!(spec.wave_bounds(), (0, 638));
    assert_eq!(
        (spec.strides(), spec.volume()),
        (&[320usize, 1][..], 102_400)
    );
    assert_eq!(
        (spec.dims(), spec.normal()),
        (&[320usize, 320][..], &[1i64, 1][..])
    );
    assert_eq!(spec.deps().len(), 3);
    assert_eq!(spec.wave_of(&[3, 4]), Some(7));
    assert_eq!(
        (spec.wave_of(&[320, 0]), spec.flat_index(&[1])),
        (None, None)
    );
    let skewed = AffineWavefrontSpec::new(&[8, 8], &[-1, 2], &[&[-1, 0], &[0, 1]])?;
    assert_eq!(skewed.wave_bounds(), (-7, 14));
    let bad = [
        AffineWavefrontSpec::new(&[], &[], &LEV_DEPS),
        AffineWavefrontSpec::new(&[4], &[1, 1], &LEV_DEPS),
        AffineWavefrontSpec::new(&[4, 4], &[1, 1], &[]),
        AffineWavefrontSpec::new(&[4, 4], &[1, 1], &[&[1, 0, 0]]),
        AffineWavefrontSpec::new(&[4, 4], &[1, 1], &[&[1, -1]]),
        AffineWavefrontSpec::new(&[4, 0], &[1, 1], &LEV_DEPS),
        AffineWavefrontSpec::new(&[1 << 32, 1 << 32], &[1, 1], &LEV_DEPS),
    ];
    assert!(bad.iter().all(Result::is_err));
    assert!(matches!(
        bad[4],
        Err(WavefrontError::NonPositiveHyperplaneStep { .. })
    ));
    Ok(())
}

#[test]
fn simd_targets_policies_and_strip_plans() -> TestResult {
    let lanes = [
        AffineSimdTarget::SCALAR,
        AffineSimdTarget::I64X2,
        AffineSimdTarget::I32X4,
        AffineSimdTarget::AVX2_I64X4,
        AffineSimdTarget::AVX2_I32X8,
        AffineSimdTarget::new(128, 0),
        AffineSimdTarget::new(96, 32),
    ]
    .map(AffineSimdTarget::lanes);
    assert_eq!(lanes, [1, 2, 4, 4, 8, 1, 1]);
    let p = AffineTilePolicy::default()
        .with_exec(AffineExecMode::Scalar)
        .with_simd(AffineSimdTarget::I64X2)
        .with_min_work_quantum(9);
    assert_eq!(
        (p.threads, p.exec, p.simd.lanes(), p.min_work_quantum),
        (0, AffineExecMode::Scalar, 2, 9)
    );
    assert!(AffineTilePolicy::single_core().no_threads);
    let sp = WavefrontSimdStripPlan::new(&[1, 1], &[10, 1], &[1, -1], 4)?;
    assert_eq!(
        (sp.step(), sp.linear_stride(), sp.lanes()),
        (&[1i64, -1][..], 9, 4)
    );
    assert_eq!(sp.partition_line(11), (2, 3));
    assert!(WavefrontSimdStripPlan::new(&[1, 1], &[10, 1], &[1, -1], 3).is_err());
    assert!(WavefrontSimdStripPlan::new(&[1, 1], &[10, 1], &[1, 1], 4).is_err());
    assert_eq!(WavefrontSimdStripPlan::solve(&[1], &[1], 4)?, None);
    let strip = AffineStrip {
        wave: 5,
        base: &[2, 3],
        step: &[1, -1],
        base_flat: 23,
        lane_stride: 9,
        lanes: 2,
    };
    let mut c = [0usize; 2];
    strip.lane_coords(1, &mut c);
    assert_eq!((c, strip.lane_flat(1)), ([3, 2], 32));
    Ok(())
}

#[test]
fn unimodular_skews_and_verification() -> TestResult {
    let lev: Vec<Vec<i32>> = LEV_DEPS.iter().map(|d| d.to_vec()).collect();
    assert!(deps_nonnegative(&lev) && plan_unimodular_skew(&[1, 1], &lev)?.is_identity());
    let sk2 = plan_unimodular_skew(&[2, 1], &[vec![1, 0], vec![1, -1]])?;
    assert_eq!(
        (sk2.matrix(), sk2.inverse()),
        (&[1i64, 0, 1, 1][..], &[1i64, 0, -1, 1][..])
    );
    let d3 = [vec![1, 0, -1], vec![0, 1, 0], vec![0, 0, 1]];
    let sk3 = plan_unimodular_skew(&[2, 1, 1], &d3)?;
    assert_eq!(sk3.matrix(), &[1, 0, 0, 0, 1, 0, 1, 0, 1]);
    assert!(!sk3.is_identity() && sk3.dim() == 3);
    let fb = plan_unimodular_skew(&[1, 2], &[vec![-1, 1], vec![0, 1]])?;
    assert_eq!(fb.matrix(), &[1, 2, 0, 1]);
    let swapped = plan_unimodular_skew(&[2, 1], &[vec![-1, 3], vec![1, 0]])?;
    assert_eq!(&swapped.matrix()[..2], &[2, 1]);
    let negated = plan_unimodular_skew(&[-1, 2], &[vec![-1, 0], vec![0, 1]])?;
    assert_eq!(&negated.matrix()[..2], &[-1, 2]);
    let mut y = [0i64; 2];
    fb.apply(&[3, 4], &mut y)?;
    let mut back = [0i64; 2];
    fb.apply_inverse(&y, &mut back)?;
    assert_eq!((y, back), ([11, 4], [3, 4]));
    assert!(fb.apply(&[1], &mut y).is_err());
    let huge = plan_unimodular_skew(
        &[1, 1 << 33, 1],
        &[
            vec![-1, 0, 2],
            vec![0, 0, 1],
            vec![i32::MAX, 0, -(i32::MAX - 1)],
        ],
    );
    assert_eq!(huge, Err(WavefrontError::HyperplaneOverflow));
    let big = 1i64 << 40;
    let shear = UnimodularSkew::from_parts(2, &[1, big, 0, 1], &[1, -big, 0, 1])?;
    assert_eq!(
        shear.apply(&[0, big], &mut y),
        Err(WavefrontError::HyperplaneOverflow)
    );
    assert!(UnimodularSkew::from_parts(2, &[2, 0, 0, 1], &[1, 0, 0, 1]).is_err());
    assert!(UnimodularSkew::from_parts(0, &[], &[]).is_err());
    assert!(UnimodularSkew::from_parts(2, &[1, 0, 0], &[1, 0, 0, 1]).is_err());
    let min = [i64::MIN; 16];
    assert_eq!(
        UnimodularSkew::from_parts(4, &min, &min),
        Err(WavefrontError::HyperplaneOverflow)
    );
    assert!(plan_unimodular_skew(&[0, 0], &[vec![-1, 1]]).is_err());
    assert!(plan_unimodular_skew(&[0, -1], &[vec![1, -1]]).is_ok());
    assert!(plan_unimodular_skew(&[1, 1], &[vec![-1, 0], vec![1, -1]]).is_err());
    assert!(plan_unimodular_skew(&[-2, -1], &[vec![-1, 1]]).is_ok());
    Ok(())
}

#[test]
fn simd_step_solver_minimal_stride() -> TestResult {
    let solve = |n: &[i64], s: &[usize]| solve_simd_step(n, s).map(|o| o.map(|v| v.step));
    assert_eq!(solve(&[1, 1], &[320, 1])?, Some(vec![1, -1]));
    assert_eq!(solve(&[2, 1], &[256, 1])?, Some(vec![1, -2]));
    assert_eq!(solve(&[1, 1, 1], &[2304, 48, 1])?, Some(vec![0, 1, -1]));
    assert_eq!(solve(&[1, 1, 0], &[64, 8, 1])?, Some(vec![0, 0, 1]));
    assert_eq!(solve(&[-2, 4], &[9, 1])?, Some(vec![2, 1]));
    assert_eq!(solve(&[3], &[1])?, None);
    assert!(solve_simd_step(&[1, 1], &[1]).is_err());
    assert!(verify_step_in_kernel(&[1, 1], &[1]).is_err());
    assert!(verify_step_in_kernel(&[1, 1], &[0, 0]).is_err());
    assert!(linear_stride_of(&[1], &[1, 1]).is_err());
    assert_eq!(
        linear_stride_of(&[4], &[usize::MAX / 2]),
        Err(WavefrontError::HyperplaneOverflow)
    );
    let v = solve_simd_step(&[1, 1, 1, 1], &[1000, 100, 10, 1])?.expect("4D step");
    assert_eq!((v.step, v.linear_stride), (vec![0, 0, 1, -1], 9));
    Ok(())
}

#[test]
fn tile_planning_modes_and_accessors() -> TestResult {
    let par = lev_plan(319, 319, &AffineTilePolicy::for_threads(8));
    assert_eq!(
        (par.mode(), par.workers(), par.lanes()),
        (AffineDispatchMode::ParallelTiled, 8, 4)
    );
    assert!(
        par.p_max() >= 16 && par.tile_extents().iter().product::<usize>() <= AFFINE_MAX_TILE_CELLS
    );
    assert_eq!(
        par.strip_plan().map(WavefrontSimdStripPlan::step),
        Some(&[1i64, -1][..])
    );
    assert!(
        par.tile_wave_count() > 1 && par.tile_count() >= par.p_max() && par.template_lines() > 0
    );
    assert_eq!(par.tile_counts().len(), 2);
    let ser = lev_plan(
        319,
        319,
        &AffineTilePolicy::single_core().with_exec(AffineExecMode::Scalar),
    );
    assert_eq!(
        (ser.mode(), ser.lanes(), ser.exec_mode()),
        (AffineDispatchMode::Serial, 1, AffineExecMode::Scalar)
    );
    assert_eq!(ser.tile_extents(), &[256, 256]);
    let sub = lev_plan(20, 20, &AffineTilePolicy::for_threads(8));
    assert_eq!(sub.mode(), AffineDispatchMode::Serial);
    let one = plan_affine_wavefront(&[3], &[1], &[&[1]], &AffineTilePolicy::for_threads(1))?;
    assert!(one.strip_plan().is_none() && one.lanes() == 1 && one.spec().volume() == 3);
    let mut zero = AffineTilePolicy::for_threads(1);
    zero.max_tile_cells = 0;
    assert!(plan_affine_wavefront(&[3], &[1], &[&[1]], &zero).is_err());
    let tiny = plan_affine_wavefront(
        &[4, 4],
        &[1, 1],
        &LEV_DEPS,
        &AffineTilePolicy::for_threads(8).with_min_work_quantum(1),
    )?;
    assert_eq!(tiny.tile_extents(), &[2, 2]);
    assert_eq!(tiles::side_for_cells(3, 65_536), 40);
    Ok(())
}

#[test]
fn skew_error_and_overflow_edges() -> TestResult {
    assert!(UnimodularSkew::from_parts(usize::MAX, &[], &[]).is_err());
    assert!(UnimodularSkew::from_parts(0, &[], &[]).is_err());
    assert!(UnimodularSkew::from_parts(2, &[1], &[1, 0, 0, 1]).is_err());
    assert!(UnimodularSkew::from_parts(2, &[1, 0, 0, 1], &[1]).is_err());
    let sk = UnimodularSkew::from_parts(2, &[1, 1, 0, 1], &[1, -1, 0, 1])?;
    let mut out = [0i64; 2];
    assert!(sk.apply(&[1], &mut out).is_err());
    assert!(sk.apply(&[1, 2], &mut [0]).is_err());
    assert!(sk.apply(&[i64::MAX, i64::MAX], &mut out).is_err());
    assert!(sk.apply_inverse(&[1, 2], &mut [0]).is_err());
    assert!(skew::plan_unimodular_skew(&[0, 0], &[vec![-1, 0]]).is_err());
    assert!(skew::plan_unimodular_skew(&[1, 0], &[vec![-1, 0]]).is_err());
    let neg_sk = skew::plan_unimodular_skew(&[-2, -3], &[vec![-1, 0], vec![0, -1]])?;
    neg_sk.verify()?;
    assert!(skew::verify_step_in_kernel(&[1], &[1, 2]).is_err());
    assert!(skew::verify_step_in_kernel(&[1, 1], &[0, 0]).is_err());
    assert!(skew::linear_stride_of(&[1], &[1, 2]).is_err());
    assert!(skew::linear_stride_of(&[i64::MAX, 1], &[2, 1]).is_err());
    assert!(skew::solve_simd_step(&[1], &[1, 2]).is_err());
    assert!(skew::solve_simd_step(&[i64::MIN, 1], &[1, 1]).is_err());
    assert!(skew::solve_simd_step(&[1, i64::MIN], &[1, 1]).is_err());
    let st = skew::solve_simd_step(&[2, -3], &[10, 1])?.ok_or("expected step")?;
    assert_eq!(st.step, vec![3, 2]);
    let zero_step = skew::solve_simd_step(&[1, 0], &[8, 1])?.ok_or("unit axis")?;
    assert_eq!(zero_step.step, vec![0, 1]);
    assert!(UnimodularSkew::from_parts(2, &[2, 0, 0, 1], &[1, 0, 0, 1]).is_err());
    assert!(
        skew::plan_unimodular_skew(&[0, -1], &[vec![0, -1]])?
            .verify()
            .is_ok()
    );
    assert!(skew::plan_unimodular_skew(&[1, 1], &[vec![-1, 0]]).is_err());
    assert!(skew::verify_step_in_kernel(&[1, 1], &[1, 1]).is_err());
    Ok(())
}
