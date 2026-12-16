//! Hardware-PMU (`RetiredInstructions`) & heap-allocation `1x -> 8x` scaling
//! benchmarks (`<= 9.0x` preferred / `< 10.5x` hard cap, `<= 1.5x` for `O(1)`)
//! for `crates/zed-opt` deep audit passes plus fail-closed quadratic and
//! unexpected-allocation negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::egraph::{
    BackoffScheduler, DefaultCostModel, EAcOp, EGraph, ENode, ExtractConfig, SchedulerConfig,
    compute_canonical_digests, extract_acyclic, standard_algebraic_rules,
};
use zed_opt::{
    ContifySccConfig, Determinism, apply_fold_plans, contify_scc_module, refine_gamma_predicates,
};
use zed_span::Span;
use zed_zir::par_fold_flags::{self as pf, ParFoldFlags};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_scaling(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
    max_work: f64,
) -> BenchRes {
    eprintln!(
        "[audit_zed_opt_deep_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn build_egraph_chain(n: usize) -> (EGraph, Vec<zed_opt::EClassId>) {
    let mut eg = EGraph::new();
    let Ok(zero) = eg.add(ENode::ConstInt(Int::from(0_i64))) else {
        return (eg, Vec::new());
    };
    let Ok(one) = eg.add(ENode::ConstInt(Int::from(1_i64))) else {
        return (eg, Vec::new());
    };
    let mut roots = Vec::with_capacity(n);
    for i in 0..n {
        let Ok(v) = eg.add(ENode::Var(u32::try_from(i).unwrap_or(u32::MAX))) else {
            return (eg, Vec::new());
        };
        let Ok(a) = eg.add(ENode::AcMulti(EAcOp::Add, vec![v, zero])) else {
            return (eg, Vec::new());
        };
        let Ok(m) = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, one])) else {
            return (eg, Vec::new());
        };
        roots.push(m);
    }
    (eg, roots)
}

fn build_linear_zir_dag(n: usize) -> ZirModule {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let fname = interner.intern("dag_n");
    let Ok((fid, body, p)) = mb.begin_function(fname, &[ParamSpec::new(int_f.clone())], true, sp)
    else {
        return ZirModule::new();
    };
    let Ok((_, c1)) = mb.emit_const(body, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)
    else {
        return ZirModule::new();
    };
    let mut cur = p[0];
    for i in 0..n {
        let op = if i % 2 == 0 { PrimOp::Add } else { PrimOp::Sub };
        let Ok((_, next)) = mb.emit_prim(body, op, &[cur, c1], int_f.clone(), sp) else {
            return ZirModule::new();
        };
        cur = next;
    }
    let _ = mb.set_region_results(body, &[cur]);
    mb.set_entry(fid);
    mb.finish()
}

fn build_par_fold_batch(n: usize) -> ZirModule {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_int = ZirType::Array(Box::new(ZirType::Int));
    let mut mb = ModuleBuilder::new();
    let fname = interner.intern("par_fold_batch");
    let Ok((fid, body, p)) =
        mb.begin_function(fname, &[ParamSpec::new(EdgeFact::typed(arr_int))], true, sp)
    else {
        return ZirModule::new();
    };
    let flags = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::INT,
        empty_returns_atom: false,
    };
    let Ok((_, fc)) = mb.emit_const(
        body,
        ConstVal::Int(Int::from(flags.encode())),
        int_f.clone(),
        sp,
    ) else {
        return ZirModule::new();
    };
    let mut acc = fc;
    for _ in 0..n {
        let Ok((_, pf_out)) = mb.emit_prim(body, PrimOp::ParFold, &[p[0], fc], int_f.clone(), sp)
        else {
            return ZirModule::new();
        };
        let Ok((_, sum)) = mb.emit_prim(body, PrimOp::Add, &[acc, pf_out], int_f.clone(), sp)
        else {
            return ZirModule::new();
        };
        acc = sum;
    }
    let _ = mb.set_region_results(body, &[acc]);
    mb.set_entry(fid);
    mb.finish()
}

fn build_contify_module(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    for i in 0..n {
        let sym = interner.intern(&format!("fn_{i}"));
        let Ok((fid, body, p)) = mb.begin_function(sym, &[ParamSpec::new(int_f.clone())], true, sp)
        else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, c1)) = mb.emit_const(body, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)
        else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, sum)) = mb.emit_prim(body, PrimOp::Add, &[p[0], c1], int_f.clone(), sp) else {
            return (ZirModule::new(), interner);
        };
        let _ = mb.set_region_results(body, &[sum]);
        if i == 0 {
            mb.set_entry(fid);
        }
    }
    (mb.finish(), interner)
}

#[test]
fn audit_zed_opt_deep_hardware_pmu_scaling_suite() -> BenchRes {
    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let cost_model = DefaultCostModel::default();

    // 1. E-graph saturate + extract_acyclic `1x -> 8x` (`32 -> 256` roots).
    let rep_eg = check_scaling_fresh(
        "egraph_saturate_extract_32_to_256",
        32,
        3,
        build_egraph_chain,
        |(mut eg, roots)| {
            let s = sched.saturate(&mut eg, &rules);
            let ex = extract_acyclic(&eg, roots[0], &cost_model, ExtractConfig::default());
            assert!(s.is_ok() && ex.is_ok());
            black_box((s, ex, eg, roots))
        },
    )?;
    assert_scaling(
        &rep_eg,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;

    // 2. gamma_refine `1x -> 8x` (`64 -> 512` ZIR nodes).
    let rep_prop = check_scaling_fresh(
        "gamma_refine_64_to_512",
        64,
        3,
        build_linear_zir_dag,
        |mut m| {
            let r = refine_gamma_predicates(&mut m);
            assert!(r.is_ok());
            black_box((r, m))
        },
    )?;
    assert_scaling(
        &rep_prop,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;

    // 3. apply_fold_plans `1x -> 8x` (`32 -> 256` ParFold nodes).
    let rep_fold = check_scaling_fresh(
        "apply_fold_plans_32_to_256",
        32,
        3,
        build_par_fold_batch,
        |mut m| {
            let r = apply_fold_plans(&mut m, Determinism::BitIdentical);
            assert!(r.is_ok());
            black_box((r, m))
        },
    )?;
    assert_scaling(
        &rep_fold,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;

    // 4. contify_scc_module `1x -> 8x` (`16 -> 128` functions).
    let cfg_scc = ContifySccConfig::release();
    let rep_scc = check_scaling(
        "contify_scc_module_16_to_128",
        16,
        3,
        build_contify_module,
        |(m, interner)| {
            let r = contify_scc_module(m, interner, &cfg_scc);
            assert!(r.is_ok());
            black_box(r)
        },
    )?;
    assert_scaling(
        &rep_scc,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;

    // 5. O(1) zero-alloc query on pre-saturated e-graph (`128 -> 1024` classes, ExpectZero).
    let rep_o1 = check_scaling(
        "egraph_digest_lookup_o1_128_to_1024",
        128,
        3,
        |n| {
            let (eg, roots) = build_egraph_chain(n);
            let digests = compute_canonical_digests(&eg);
            (eg, digests, roots[0])
        },
        |(eg, digests, r0)| {
            let d = digests.class_digest(eg, *r0);
            assert!(d.is_ok());
            black_box(d)
        },
    )?;
    assert_scaling(
        &rep_o1,
        BytesExpectation::ExpectZero,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        1.5,
    )?;

    // 6. Fail-closed negative control A: quadratic O(n^2) -> WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[audit_zed_opt_deep_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 7. Fail-closed negative control B: unexpected heap alloc under ExpectZero.
    let rep_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![black_box(1u8); n];
            black_box(v)
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    eprintln!("[audit_zed_opt_deep_pmu] neg_ctrl_unexpected_alloc: rejected UnexpectedAllocation");
    Ok(())
}
