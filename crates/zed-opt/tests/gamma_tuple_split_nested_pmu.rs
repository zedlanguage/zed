//! Core-0 Hardware-PMU (`RetiredInstructions`) & heap-allocation `1x -> 8x` scaling
//! benchmarks (`<= 9.0x` preferred / `< 10.5x` hard cap) for nested `Gamma` tree
//! tuple scalarization plus fail-closed negative controls (`Wave P1`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::split_gamma_tuples_validated;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn assert_scaling(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
    max_work: f64,
) -> BenchRes {
    eprintln!(
        "[gamma_tuple_split_nested_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

/// Builds a `depth`-level nested `if / else if / else` `Gamma` chain returning
/// an `arity`-tuple of `Int`s consumed by `arity` `TupleGet` projections.
fn emit_chain(
    b: &mut ModuleBuilder,
    parent: RegionId,
    cond: ValueId,
    vars: &[ValueId],
    tup_f: &EdgeFact,
    level: usize,
    depth: usize,
) -> ValueId {
    let arity = vars.len();
    let Ok((br_t, _)) = b.create_region(RegionKind::GammaBranch, &[]) else {
        return ValueId(0);
    };
    let mut t_elems = vars.to_vec();
    let Ok((_, kv)) = b.emit_const(
        br_t,
        ConstVal::Int(Int::from(level as i64)),
        iv(level as i64, level as i64),
        sp(),
    ) else {
        return ValueId(0);
    };
    t_elems[level % arity] = kv;
    let Ok((_, mk_t)) = b.emit_prim(br_t, PrimOp::TupleMake, &t_elems, tup_f.clone(), sp()) else {
        return ValueId(0);
    };
    let _ = b.set_region_results(br_t, &[mk_t]);

    let Ok((br_f, _)) = b.create_region(RegionKind::GammaBranch, &[]) else {
        return ValueId(0);
    };
    if level + 1 < depth {
        let child = emit_chain(b, br_f, cond, vars, tup_f, level + 1, depth);
        let _ = b.set_region_results(br_f, &[child]);
    } else {
        let Ok((_, mk_f)) = b.emit_prim(br_f, PrimOp::TupleMake, vars, tup_f.clone(), sp()) else {
            return ValueId(0);
        };
        let _ = b.set_region_results(br_f, &[mk_f]);
    }
    let Ok((_, go)) = b.emit_gamma(
        parent,
        cond,
        &[],
        &[br_f, br_t],
        std::slice::from_ref(tup_f),
        sp(),
    ) else {
        return ValueId(0);
    };
    go[0]
}

fn build_nested_gamma_module(depth: usize, arity: usize) -> ZirModule {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut params = Vec::with_capacity(arity + 1);
    params.push(ParamSpec::new(EdgeFact::typed(ZirType::Bool)));
    for _ in 0..arity {
        params.push(ParamSpec::new(iv(0, 100)));
    }
    let Ok((fid, root, pv)) = b.begin_function(it.intern("nested_pmu"), &params, true, sp()) else {
        return ZirModule::new();
    };
    b.set_entry(fid);
    let cond = pv[0];
    let vars = &pv[1..];
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int; arity]));

    let tup = emit_chain(&mut b, root, cond, vars, &tup_f, 0, depth);
    let int_f = EdgeFact::typed(ZirType::Int);
    let Ok((_, mut acc)) = b.emit_prim(root, PrimOp::TupleGet(0), &[tup], int_f.clone(), sp())
    else {
        return ZirModule::new();
    };
    for slot in 1..arity {
        let Ok((_, g)) = b.emit_prim(
            root,
            PrimOp::TupleGet(u32::try_from(slot).unwrap_or(0)),
            &[tup],
            int_f.clone(),
            sp(),
        ) else {
            return ZirModule::new();
        };
        let Ok((_, next)) = b.emit_prim(root, PrimOp::Add, &[acc, g], int_f.clone(), sp()) else {
            return ZirModule::new();
        };
        acc = next;
    }
    let _ = b.set_region_results(root, &[acc]);
    b.finish()
}

#[test]
fn pmu_scaling_nested_23_var_chain_1x_to_8x() -> BenchRes {
    let rep = check_scaling_fresh(
        "gamma_tuple_split_nested_23var_16_to_128",
        16,
        5,
        |depth| build_nested_gamma_module(depth, 23),
        |mut m| {
            let r = split_gamma_tuples_validated(&mut m);
            assert!(r.gammas_split >= 16);
            black_box((r, m))
        },
    )?;
    assert_scaling(
        &rep,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )
}

#[test]
fn pmu_scaling_high_arity_64_nested_chain_1x_to_8x() -> BenchRes {
    let rep = check_scaling_fresh(
        "gamma_tuple_split_arity64_16_to_128",
        16,
        5,
        |depth| build_nested_gamma_module(depth, 64),
        |mut m| {
            let r = split_gamma_tuples_validated(&mut m);
            assert!(r.gammas_split >= 16);
            black_box((r, m))
        },
    )?;
    assert_scaling(
        &rep,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )
}

#[test]
fn pmu_negative_control_quadratic_fails_closed() -> BenchRes {
    let res = check_scaling(
        "neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i as u64) ^ (j as u64));
                }
            }
            black_box(acc)
        },
    );
    match res {
        Err(BenchError::WorkLimitExceeded { .. }) => Ok(()),
        other => Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
}

#[test]
fn pmu_negative_control_unexpected_alloc_fails_closed() -> BenchRes {
    let rep = check_scaling(
        "neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    match rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => Ok(()),
        other => Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
}
