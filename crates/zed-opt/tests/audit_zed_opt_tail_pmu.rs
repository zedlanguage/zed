//! Core-0 Hardware-PMU (`RetiredInstructions`) & heap-allocation `1x -> 8x` scaling
//! benchmarks (`<= 9.0x` preferred / `< 10.5x` hard cap, `<= 1.5x` for `O(1)`) for the
//! remaining `crates/zed-opt/src/` subset (`laws/**`, `fuse/**`, `purity_cache.rs`,
//! `certify_inline_sroa.rs`) plus fail-closed quadratic and allocation negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    FuseConfig, InlineSmallConfig, LawConfig, apply_law, fuse_module,
    inline_small_helpers_certified, sroa_loop_records_certified,
};
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn assert_scaling(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
    max_work: f64,
) -> BenchRes {
    eprintln!(
        "[audit_zed_opt_tail_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        "{} work {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_work,
            "{} bytes {:.2}x > {:.2}x",
            rep.name,
            br,
            max_work
        );
    }
    Ok(())
}

fn build_singleton_scan_batch(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let fi = EdgeFact::typed(ZirType::Int);
    let fa = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let fu = EdgeFact::typed(ZirType::Unit);
    let mut b = ModuleBuilder::new();
    let Ok((fid, root, ps)) = b.begin_function(
        interner.intern("scan_batch"),
        &[ParamSpec::new(fi.clone())],
        true,
        SP,
    ) else {
        return (ZirModule::new(), interner);
    };
    b.set_entry(fid);
    let Ok((_, fl)) = b.emit_const(
        root,
        ConstVal::Int(Int::from((1_i64 << 5) | 16)),
        fi.clone(),
        SP,
    ) else {
        return (ZirModule::new(), interner);
    };
    let Ok((_, u)) = b.emit_const(root, ConstVal::Unit, fu, SP) else {
        return (ZirModule::new(), interner);
    };
    let Ok((_, z)) = b.emit_const(root, ConstVal::Int(Int::from(0_i64)), fi.clone(), SP) else {
        return (ZirModule::new(), interner);
    };
    let mut outs = Vec::with_capacity(n);
    for _ in 0..n {
        let Ok((_, arr)) = b.emit_prim(root, PrimOp::ArrayMake, &[ps[0]], fa.clone(), SP) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, sc)) = b.emit_prim(root, PrimOp::PrefixScan, &[arr, fl, u, z], fa.clone(), SP)
        else {
            return (ZirModule::new(), interner);
        };
        outs.push(sc);
    }
    let Ok((_, tup)) = b.emit_prim(root, PrimOp::TupleMake, &outs, EdgeFact::default(), SP) else {
        return (ZirModule::new(), interner);
    };
    let _ = b.set_region_results(root, &[tup]);
    (b.finish(), interner)
}

fn build_fuse_loop_batch(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let fa = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let Ok((fid, root, ps)) = b.begin_function(
        interner.intern("fuse_batch"),
        &[ParamSpec::new(fa.clone())],
        true,
        SP,
    ) else {
        return (ZirModule::new(), interner);
    };
    b.set_entry(fid);
    let Ok((_, len)) = b.emit_prim(root, PrimOp::ArrayLen, &[ps[0]], fi.clone(), SP) else {
        return (ZirModule::new(), interner);
    };
    let Ok((_, z)) = b.emit_const(root, ConstVal::Int(Int::from(0_i64)), fi.clone(), SP) else {
        return (ZirModule::new(), interner);
    };
    let Ok((_, has)) = b.emit_prim(root, PrimOp::Gt, &[len, z], fb.clone(), SP) else {
        return (ZirModule::new(), interner);
    };
    let mut acc_outs = Vec::with_capacity(n);
    for _ in 0..n {
        let Ok((tb, tp)) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi.clone()), ParamSpec::new(fi.clone())],
        ) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, x)) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], fi.clone(), SP) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, s)) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], fi.clone(), SP) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, one)) = b.emit_const(tb, ConstVal::Int(Int::from(1_i64)), fi.clone(), SP) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, ni)) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], fi.clone(), SP) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, c)) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], fb.clone(), SP) else {
            return (ZirModule::new(), interner);
        };
        let _ = b.set_region_results(tb, &[c, ni, s]);
        let Ok((eb, _)) = b.create_region(RegionKind::GammaBranch, &[]) else {
            return (ZirModule::new(), interner);
        };
        let _ = b.set_region_results(eb, &[z]);
        let Ok((lb, _)) = b.create_region(RegionKind::GammaBranch, &[]) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, tv)) = b.emit_theta(lb, tb, &[z, z], &[fi.clone(), fi.clone()], SP) else {
            return (ZirModule::new(), interner);
        };
        let _ = b.set_region_results(lb, &[tv[1]]);
        let Ok((_, gv)) = b.emit_gamma(root, has, &[], &[eb, lb], std::slice::from_ref(&fi), SP)
        else {
            return (ZirModule::new(), interner);
        };
        acc_outs.push(gv[0]);
    }
    let Ok((_, tup)) = b.emit_prim(root, PrimOp::TupleMake, &acc_outs, EdgeFact::default(), SP)
    else {
        return (ZirModule::new(), interner);
    };
    let _ = b.set_region_results(root, &[tup]);
    (b.finish(), interner)
}

fn build_inline_sroa_batch(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    for i in 0..n {
        let Ok((fid, r, ps)) = b.begin_function(
            interner.intern(&format!("fn_{i}")),
            &[ParamSpec::new(fi.clone())],
            true,
            SP,
        ) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, c1)) = b.emit_const(r, ConstVal::Int(Int::from(1_i64)), fi.clone(), SP) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, s)) = b.emit_prim(r, PrimOp::Add, &[ps[0], c1], fi.clone(), SP) else {
            return (ZirModule::new(), interner);
        };
        let _ = b.set_region_results(r, &[s]);
        if i == 0 {
            b.set_entry(fid);
        }
    }
    (b.finish(), interner)
}

#[test]
fn audit_zed_opt_tail_hardware_pmu_scaling_suite() -> BenchRes {
    let law_cfg = LawConfig::release();
    let fuse_cfg = FuseConfig::release();
    let inline_cfg = InlineSmallConfig::default();

    // 1. Algebraic law rewrite (`apply_law` + `purity_cache`) `1x -> 8x` (`16 -> 128` scans).
    let rep_law = check_scaling_fresh(
        "apply_law_singleton_fold_16_to_128",
        16,
        3,
        build_singleton_scan_batch,
        |(m, interner)| {
            let r = apply_law(&m, &interner, AlgebraLawId::SingletonFold, &law_cfg);
            assert!(r.is_ok());
            black_box((r, m, interner))
        },
    )?;
    assert_scaling(
        &rep_law,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.5 },
        PREFERRED_RATIO,
    )?;

    // 2. Fusion pass (`fuse_module`) `1x -> 8x` (`8 -> 64` loop nests).
    let rep_fuse = check_scaling_fresh(
        "fuse_module_loop_batch_8_to_64",
        8,
        3,
        build_fuse_loop_batch,
        |(m, interner)| {
            let r = fuse_module(&m, &interner, &fuse_cfg);
            assert!(r.is_ok());
            black_box((r, m, interner))
        },
    )?;
    assert_scaling(
        &rep_fuse,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.5 },
        PREFERRED_RATIO,
    )?;

    // 3. Certified inline + SROA (`certify_inline_sroa.rs`) `1x -> 8x` (`16 -> 128` functions).
    let rep_cert = check_scaling_fresh(
        "certify_inline_sroa_16_to_128",
        16,
        3,
        build_inline_sroa_batch,
        |(mut m, interner)| {
            let r1 = inline_small_helpers_certified(&mut m, &inline_cfg, &interner);
            let r2 = sroa_loop_records_certified(&mut m, &interner);
            black_box((r1, r2, m, interner))
        },
    )?;
    assert_scaling(
        &rep_cert,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
        PREFERRED_RATIO,
    )?;

    // 4. O(1) zero-allocation lookup (`ZirModule::functions` / `nodes` index) `1x -> 8x`.
    let rep_o1 = check_scaling(
        "zir_module_o1_index_lookup_64_to_512",
        64,
        3,
        |n| build_inline_sroa_batch(n).0,
        |m| {
            let mut acc = 0_usize;
            for _ in 0..256 {
                acc = acc.wrapping_add(m.regions.len().wrapping_add(m.nodes.len()));
            }
            black_box(acc)
        },
    )?;
    assert_scaling(
        &rep_o1,
        BytesExpectation::ExpectZero,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        1.5,
    )?;

    // 5. Fail-closed negative controls: quadratic work + unexpected allocation.
    let quad = check_scaling(
        "negative_control_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[audit_zed_opt_tail_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc = check_scaling(
        "negative_control_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1_u8; n.saturating_mul(64)];
            black_box(v)
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    Ok(())
}
