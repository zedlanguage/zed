//! Hardware-PMU `1x -> 8x` scaling benchmark for Phase C `zed-codegen` audit fix:
//! `compute_live_top_funcs` + `TierVariantIndex` + multi-tier `@intrinsic` lowering
//! (`O(N + F + T)` vs the prior `O(K * N + F * T)` quadratic blowup).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::{AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, CpuTierSpec, DomainSummary, EdgeFact, IntInterval, IntrinsicId, IntrinsicTag,
    ModuleBuilder, ModuleRcPlan, ParamSpec, TargetArch, TierVariantEntry, ZirModule, ZirType,
    cpu_feat, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_i64() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100_000),
    )))
}

/// Builds a multi-tier module with `count` independent `@intrinsic` bindings and
/// `count` multi-tier wrapper dispatchers (`2 * count` tier variants -> `O(N^2)`
/// under the old `compute_live_top_funcs` / `func_tier_index` scans).
fn build_multitier_intrinsic_module(
    count: usize,
) -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let i_f = bounded_i64();
    let f_f = EdgeFact::typed(ZirType::F64);
    let mut b = ModuleBuilder::new();
    let mut intr_fids = Vec::with_capacity(count);
    let mut tier_entries = Vec::with_capacity(count * 2);

    for k in 0..count {
        let is_math = (k & 1) == 0;
        let pf = if is_math { &f_f } else { &i_f };
        let (ifid, ir, ips) = b.begin_function(
            interner.intern(&format!("intr_{k}")),
            &[ParamSpec::new(pf.clone())],
            false,
            sp,
        )?;
        b.set_region_results(ir, &[ips[0]])?;
        intr_fids.push((ifid, is_math));

        let (base, br, bps) = b.begin_function(
            interner.intern(&format!("wrap_{k}")),
            &[ParamSpec::new(pf.clone())],
            true,
            sp,
        )?;
        let (_, bc) = b.emit_apply(
            br,
            ApplyTarget::Direct(ifid),
            &[bps[0]],
            std::slice::from_ref(pf),
            sp,
        )?;
        b.set_region_results(br, &[bc[0]])?;
        if k == 0 {
            b.set_entry(base);
        }

        let (t0, r0, p0) = b.begin_function(
            interner.intern(&format!("wrap_{k}__t0")),
            &[ParamSpec::new(pf.clone())],
            false,
            sp,
        )?;
        let (_, c0) = b.emit_apply(
            r0,
            ApplyTarget::Direct(ifid),
            &[p0[0]],
            std::slice::from_ref(pf),
            sp,
        )?;
        b.set_region_results(r0, &[c0[0]])?;

        let (t1, r1, p1) = b.begin_function(
            interner.intern(&format!("wrap_{k}__t1")),
            &[ParamSpec::new(pf.clone())],
            false,
            sp,
        )?;
        let (_, c1) = b.emit_apply(
            r1,
            ApplyTarget::Direct(ifid),
            &[p1[0]],
            std::slice::from_ref(pf),
            sp,
        )?;
        b.set_region_results(r1, &[c1[0]])?;

        tier_entries.push(TierVariantEntry {
            base_func: base,
            tier_idx: 0,
            variant_func: t0,
        });
        tier_entries.push(TierVariantEntry {
            base_func: base,
            tier_idx: 1,
            variant_func: t1,
        });
    }

    let mut zir = b.finish();
    for (fid, is_math) in intr_fids {
        zir.intrinsics.push(IntrinsicTag {
            func: fid,
            id: if is_math {
                IntrinsicId::MathSqrt
            } else {
                IntrinsicId::BitPopcount
            },
        });
    }
    zir.cpu_tiers = vec![
        CpuTierSpec::baseline(TargetArch::X86_64),
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::POPCNT),
    ];
    zir.tier_variants = tier_entries;
    let rc = plan_module_rc(&zir)?;
    Ok((zir, rc, atoms))
}

fn assert_linear(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > preferred {:.1}x",
        rep.name,
        rep.work_ratio,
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
        "{} bytes scaling violated <= {:.1}x: {rep:?}",
        rep.name,
        PREFERRED_RATIO
    );
}

#[test]
fn multitier_intrinsic_codegen_scales_linearly_1x_to_8x_pmu() -> TestRes {
    let cfg = InspectConfig {
        opt_level: OptLevel::Fast,
        emit: EmitKind::Clif,
        enable_proof_opts: true,
    };
    let rep = check_scaling_allocating(
        "multitier_intrinsic_codegen_16_to_128",
        16,
        3,
        |n| build_multitier_intrinsic_module(n).ok(),
        |built| {
            let Some((zir, rc, atoms)) = built.as_ref() else {
                return 0;
            };
            let count = inspect_module_codegen(black_box(zir), rc, *atoms, None, cfg)
                .map_or(0, |items| items.len());
            assert!(count > 0);
            black_box(count)
        },
    )?;
    assert_linear(&rep);
    Ok(())
}

#[test]
fn multitier_intrinsic_scaling_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio >= HARD_LIMIT_RATIO),
        "quadratic work negative control must fail closed, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        16,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..black_box(n)).collect();
            black_box(v)
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero allocation negative control must fail closed"
    );
    Ok(())
}
