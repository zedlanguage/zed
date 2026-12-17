#![forbid(unsafe_code)]

use std::hint::black_box;

use zed_benchkit::{BenchError, BytesExpectation, PREFERRED_RATIO, WorkExpectation, check_scaling};
use zed_intern::SymId;
use zed_opt::ad_opt::{AdOptConfig, optimize_ad_module, plan_revolve, simulate_revolve_plan};
use zed_zir::{
    ForkMode, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, WorkQuantum,
    ZirError, ZirModule, ZirType,
};

use super::{PMU_LOCK, SP, TestRes, cf, ef, pr};

fn build_scaled_ad_module(n_blocks: usize) -> Result<ZirModule, ZirError> {
    let mut b = ModuleBuilder::new();
    let f64_t = ef(ZirType::F64);
    let pair_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let (fid, body, ps) = b.begin_function(
        SymId(1),
        &[ParamSpec::new(f64_t.clone()), ParamSpec::new(f64_t.clone())],
        true,
        SP,
    )?;
    let mut acc = ps[0];
    let one = cf(&mut b, body, 1.0)?;
    let nz = cf(&mut b, body, -0.0)?;
    for i in 0..n_blocks {
        let p = pr(
            &mut b,
            body,
            PrimOp::TupleMake,
            &[acc, ps[1]],
            pair_ty.clone(),
        )?;
        let g0 = pr(&mut b, body, PrimOp::TupleGet(0), &[p], ZirType::F64)?;
        let m1 = pr(&mut b, body, PrimOp::Mul, &[g0, one], ZirType::F64)?;
        let a0 = pr(&mut b, body, PrimOp::Add, &[m1, nz], ZirType::F64)?;
        if i % 8 == 0 {
            let (pf0, pfp0) =
                b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(f64_t.clone())])?;
            b.set_region_results(pf0, &[pfp0[0]])?;
            let (pf1, pfp1) =
                b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(f64_t.clone())])?;
            b.set_region_results(pf1, &[pfp1[0]])?;
            let (_, outs) = b.emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Always,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[a0],
                    branches: &[pf0, pf1],
                    branch_quanta: vec![WorkQuantum::ZERO, WorkQuantum::ZERO],
                    out_facts: &[f64_t.clone(), f64_t.clone()],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                SP,
            )?;
            acc = pr(&mut b, body, PrimOp::Add, &[outs[0], outs[1]], ZirType::F64)?;
        } else {
            acc = a0;
        }
    }
    b.set_region_results(body, &[acc])?;
    b.set_entry(fid);
    Ok(b.finish())
}

#[test]
fn ad_opt_pmu_1x_to_8x_scaling_determinism_and_negative_controls() -> TestRes {
    let _guard = PMU_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let opt_rep = check_scaling(
        "ad_opt_cleanup_64_to_512",
        64,
        512,
        |n| build_scaled_ad_module(n).expect("build"),
        |m| {
            if let Ok(res) = optimize_ad_module(m, &AdOptConfig::strict_ieee()) {
                black_box(res.stats.nodes_after);
            }
        },
    )?;
    eprintln!(
        "AD_OPT_CLEANUP_SCALING metric={:?} ratio={:.2}x ({}->{})",
        opt_rep.metric, opt_rep.work_ratio, opt_rep.work_small, opt_rep.work_large
    );
    opt_rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert!(
        opt_rep.work_ratio <= PREFERRED_RATIO,
        "cleanup {:.2}x",
        opt_rep.work_ratio
    );

    let rev_rep = check_scaling(
        "ad_opt_revolve_256_to_2048",
        256,
        2048,
        |n| n,
        |&n| {
            if let Ok(plan) = plan_revolve(n, 16)
                && let Ok(sim) = simulate_revolve_plan(&plan)
            {
                black_box(sim.forward_steps_executed);
            }
        },
    )?;
    eprintln!(
        "AD_OPT_REVOLVE_SCALING metric={:?} ratio={:.2}x ({}->{})",
        rev_rep.metric, rev_rep.work_ratio, rev_rep.work_small, rev_rep.work_large
    );
    rev_rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert!(
        rev_rep.work_ratio <= PREFERRED_RATIO,
        "revolve {:.2}x",
        rev_rep.work_ratio
    );

    // 1-core == N-core determinism check.
    let base_plan = plan_revolve(256, 12)?;
    let handles: Vec<_> = (0..4)
        .map(|_| {
            std::thread::spawn(move || {
                let p = plan_revolve(256, 12).expect("revolve");
                let s = simulate_revolve_plan(&p).expect("sim");
                (p, s)
            })
        })
        .collect();
    for h in handles {
        let (p, s) = h.join().expect("thread join");
        assert_eq!(p, base_plan, "Revolve 1-core != N-core plan");
        assert_eq!(s.steps_differentiated, 256);
    }

    // Negative control 1: deliberate O(N^2) MUST fail Linear / PREFERRED_RATIO.
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = black_box(s.wrapping_add(i.wrapping_mul(j)));
                }
            }
            black_box(s);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "{quad:?}"
    );

    // Negative control 2: deliberate heap allocation MUST fail ExpectZero.
    let leak = check_scaling(
        "neg_ctrl_expect_zero",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v);
        },
    )?;
    assert!(matches!(
        leak.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
