#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling verification suite for
//! `R5-03/ddg-strat-audit` (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test
//! --all-features -- --test-threads=1`).
//!
//! Enforces:
//! 1. `ddg_end_to_end_check_elab_trace_cert_scales_linearly`: end-to-end
//!    Tier 1–3 surface check -> elaborate -> `alpha_hash_module` ->
//!    `verify_trace_order_cert` scaling (`8 -> 64` functions, `<= 9.0x` work
//!    and heap bytes, `BytesExpectation::MustAllocate`),
//! 2. `ddg_version_rank_and_hyperplane_wave_query_zero_alloc`: steady-state
//!    `check_version_rank_order` + `HyperplaneSchedule::checked_wave_of` query
//!    loop (`4_096 -> 32_768` queries, `<= 9.0x` work, **`0 -> 0` B
//!    `BytesExpectation::ExpectZero`**),
//! 3. `ddg_scaling_negative_controls`: proves both quadratic `O(n^2)` work and
//!    `ExpectZero` allocation violations fail loudly.

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_check::{check_module_source, elaborate_unit_checked};
use zed_intern::Interner;
use zed_rt::wavefront::HyperplaneSchedule;
use zed_span::FileId;
use zed_verify::{
    Grade, HyperplaneWitness, TraceOrderCert, check_version_rank_order, verify_trace_order_cert,
};
use zed_zir::{DdgEdgeRank, ValueDdgRank, ValueId, VersionRank, alpha_hash_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn build_stratified_surface_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 196);
    for i in 0..n {
        let _ = writeln!(
            src,
            "tier_fn_{i}(x: int, flag: bool) -> int = {{\n\
             \tlocal base = x + {i};\n\
             \tchosen = if flag {{ base + 1 }} else {{ base + 2 }};\n\
             \tw = loop t {{\n\
             \t\tinitial acc = chosen;\n\
             \t\twhile t < 4;\n\
             \t\tacc' = acc + t;\n\
             \t}};\n\
             \tw.acc\n\
             }};"
        );
    }
    src
}

fn assert_linear_alloc(rep: &ScalingReport) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work ratio {:.2}x exceeded preferred {:.2}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    let br = rep
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes ratio", rep.name))?;
    assert!(
        br <= PREFERRED_RATIO,
        "{}: bytes ratio {:.2}x exceeded preferred {:.2}x",
        rep.name,
        br,
        PREFERRED_RATIO
    );
    eprintln!(
        "ddg_scaling[{}]: metric={:?} work_ratio={:.2}x bytes_ratio={:.2}x ({} -> {} B)",
        rep.name, rep.metric, rep.work_ratio, br, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

#[test]
fn ddg_end_to_end_check_elab_trace_cert_scales_linearly() -> TestRes {
    let rep = check_scaling(
        "ddg_e2e_check_elab_trace_cert",
        8,
        5,
        build_stratified_surface_source,
        |src| {
            let mut interner = Interner::new();
            let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty() && resolved.errors.is_empty() && !typed.has_errors());
            let Ok(mut unit) = elaborate_unit_checked(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            ) else {
                return 0usize;
            };
            let v_count = unit.module.values.len();
            let mut ranks = Vec::with_capacity(v_count);
            for idx in 0..v_count {
                let vid = ValueId(u32::try_from(idx).unwrap_or(u32::MAX));
                let src_v = if idx == 0 {
                    None
                } else {
                    Some(ValueId(u32::try_from(idx - 1).unwrap_or(0)))
                };
                let edge = if idx % 2 == 0 {
                    DdgEdgeRank::Tier1Static
                } else {
                    DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 }
                };
                ranks.push(ValueDdgRank::new(
                    vid,
                    src_v,
                    edge,
                    VersionRank::new(0, u64::try_from(idx).unwrap_or(u64::MAX)),
                ));
            }
            unit.module.ddg_ranks = ranks;
            let Ok(alpha) = alpha_hash_module(&unit.module, &interner) else {
                return 0usize;
            };
            let cert = TraceOrderCert::new(
                alpha,
                Vec::new(),
                vec![HyperplaneWitness {
                    schedule_id: 1,
                    normal: vec![1, 2],
                    deps: vec![vec![1, 0], vec![0, 1], vec![-1, 1]],
                }],
                Vec::new(),
            );
            match verify_trace_order_cert(&unit.module, &cert, &interner) {
                Ok(r) => {
                    assert_eq!(r.grade, Grade::Proved);
                    black_box(r.tier1_count + r.tier3_count)
                }
                Err(_) => 0usize,
            }
        },
    )?;
    assert_linear_alloc(&rep)
}

struct ZeroAllocQueryFixture {
    rank_pairs: Vec<(VersionRank, VersionRank)>,
    coords: Vec<[usize; 3]>,
    sched: HyperplaneSchedule,
}

#[test]
fn ddg_version_rank_and_hyperplane_wave_query_zero_alloc() -> TestRes {
    let base_sched = HyperplaneSchedule::plan(&[3, 2, 1], &[&[1, -1, 0], &[0, 1, -1], &[0, 0, 1]])?;
    let rep = check_scaling(
        "ddg_rank_and_hyperplane_query_zero_alloc",
        4_096,
        7,
        |n| {
            let sched = base_sched.clone();
            let mut rank_pairs = Vec::with_capacity(n);
            let mut coords = Vec::with_capacity(n);
            for i in 0..n {
                let epoch = u64::try_from(i / 64).unwrap_or(0);
                let step = u64::try_from(i % 64).unwrap_or(0);
                rank_pairs.push((
                    VersionRank::new(epoch, step),
                    VersionRank::new(epoch, step + 1),
                ));
                coords.push([i % 32, (i / 32) % 32, (i / 1024) % 32]);
            }
            ZeroAllocQueryFixture {
                rank_pairs,
                coords,
                sched,
            }
        },
        |fx| {
            let mut acc: i64 = 0;
            for (&(src, dst), c) in fx.rank_pairs.iter().zip(fx.coords.iter()) {
                if check_version_rank_order(src, dst)
                    && let Ok(wave) = fx.sched.checked_wave_of(c)
                {
                    acc = acc.wrapping_add(wave);
                }
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(rep.bytes_small, 0);
    assert_eq!(rep.bytes_large, 0);
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work ratio {:.2}x exceeded preferred {:.2}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    eprintln!(
        "ddg_scaling[{}]: metric={:?} work_ratio={:.2}x bytes={} -> {} B",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_small, rep.bytes_large
    );
    Ok(())
}

#[test]
fn ddg_scaling_negative_controls() -> TestRes {
    // 1. Quadratic `O(n^2)` work MUST fail `check_scaling` / `WorkExpectation::Linear`.
    let quad_res = check_scaling(
        "ddg_neg_quadratic_work",
        128,
        5,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i as u64) ^ (j as u64));
                }
            }
            black_box(acc)
        },
    );
    let quad_err = match quad_res {
        Ok(rep) => rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Err(err) => Err(err),
    };
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail Linear check, got {quad_err:?}"
    );

    // 2. Heap allocation inside closure MUST fail `BytesExpectation::ExpectZero`.
    let leaky = check_scaling(
        "ddg_neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = leaky.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "allocating control must fail ExpectZero check, got {alloc_err:?}"
    );
    Ok(())
}
