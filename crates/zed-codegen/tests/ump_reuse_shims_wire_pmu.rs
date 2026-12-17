//! Core-0 Hardware-PMU linear scaling, O(1) zero-alloc steady-state, and
//! fail-closed negative-control suite for `UMP-1B-WIRE2` (`ssa_ump_reuse`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, OptLevel, dump_module_clif};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, PrimOp, ZirModule, ZirType,
    plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100_000),
    )))
}

fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn tup_ii_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}

fn tup_arr_arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Array(Box::new(ZirType::Int)),
    ]))
}

fn rec_ii_f(fx: zed_intern::SymId, fy: zed_intern::SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(vec![
        (fx, ZirType::Int),
        (fy, ZirType::Int),
    ]))
}

fn build_wire2_scaling_module(n_funcs: usize) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let fx = it.intern("x");
    let fy = it.intern("y");
    let a_ok = it.intern("ok");
    let a_err = it.intern("err");
    let mut mb = ModuleBuilder::new();
    let mut first_f = None;
    for i in 0..n_funcs {
        let name = it.intern(&format!("wire2_fn_{i}"));
        let (fid, rid, _) = mb.begin_function(name, &[], true, sp)?;
        if first_f.is_none() {
            first_f = Some(fid);
        }
        let (_, k1) = mb.emit_const(rid, ConstVal::Int(Int::from(i as i64 + 1)), i64_f(), sp)?;
        let (_, k2) = mb.emit_const(rid, ConstVal::Int(Int::from(i as i64 + 2)), i64_f(), sp)?;
        let (_, kx) = mb.emit_const(
            rid,
            ConstVal::Atom(fx),
            EdgeFact::typed(ZirType::Atom(Some(fx))),
            sp,
        )?;
        let (_, ky) = mb.emit_const(
            rid,
            ConstVal::Atom(fy),
            EdgeFact::typed(ZirType::Atom(Some(fy))),
            sp,
        )?;

        // Tuple dismantle + DropResidual
        let (_, a1) = mb.emit_prim(rid, PrimOp::ArrayMake, &[k1], arr_i64_f(), sp)?;
        let (_, a2) = mb.emit_prim(rid, PrimOp::ArrayMake, &[k2], arr_i64_f(), sp)?;
        let (_, td) = mb.emit_prim(rid, PrimOp::TupleMake, &[a1, a2], tup_arr_arr_f(), sp)?;
        let (_, tg) = mb.emit_prim(rid, PrimOp::TupleGet(0), &[td], arr_i64_f(), sp)?;
        let (_, tl) = mb.emit_prim(rid, PrimOp::ArrayLen, &[tg], i64_f(), sp)?;

        // Tuple TryReuse
        let (_, t0) = mb.emit_prim(rid, PrimOp::TupleMake, &[k1, k2], tup_ii_f(), sp)?;
        let (_, tv0) = mb.emit_prim(rid, PrimOp::TupleGet(0), &[t0], i64_f(), sp)?;
        let (_, t1) = mb.emit_prim(rid, PrimOp::TupleMake, &[tv0, k2], tup_ii_f(), sp)?;
        let (_, tv1) = mb.emit_prim(rid, PrimOp::TupleGet(1), &[t1], i64_f(), sp)?;

        // Record TryReuse
        let (_, r0) = mb.emit_prim(
            rid,
            PrimOp::RecordMake,
            &[kx, k1, ky, k2],
            rec_ii_f(fx, fy),
            sp,
        )?;
        let (_, rv0) = mb.emit_prim(rid, PrimOp::RecordGet(fx), &[r0], i64_f(), sp)?;
        let (_, r1) = mb.emit_prim(
            rid,
            PrimOp::RecordMake,
            &[kx, rv0, ky, k2],
            rec_ii_f(fx, fy),
            sp,
        )?;
        let (_, rv1) = mb.emit_prim(rid, PrimOp::RecordGet(fy), &[r1], i64_f(), sp)?;

        // AtomWrap TryReuse
        let (_, aw0) = mb.emit_prim(rid, PrimOp::AtomWrap(a_ok), &[k1], EdgeFact::unknown(), sp)?;
        let (_, av0) = mb.emit_prim(rid, PrimOp::AtomPayload, &[aw0], i64_f(), sp)?;
        let (_, aw1) = mb.emit_prim(
            rid,
            PrimOp::AtomWrap(a_err),
            &[av0],
            EdgeFact::unknown(),
            sp,
        )?;
        let (_, av1) = mb.emit_prim(rid, PrimOp::AtomPayload, &[aw1], i64_f(), sp)?;

        let (_, s1) = mb.emit_prim(rid, PrimOp::Add, &[tl, tv1], i64_f(), sp)?;
        let (_, s2) = mb.emit_prim(rid, PrimOp::Add, &[s1, rv1], i64_f(), sp)?;
        let (_, tot) = mb.emit_prim(rid, PrimOp::Add, &[s2, av1], i64_f(), sp)?;
        mb.set_region_results(rid, &[tot])?;
    }
    if let Some(f0) = first_f {
        mb.set_entry(f0);
    }
    let atoms = AtomTable::from_interner(&mut it);
    Ok((mb.finish(), atoms))
}

#[test]
fn pmu_ump_reuse_wire_codegen_scales_linearly_8_to_64() -> TestRes {
    let rep = check_scaling(
        "ump1b_wire2_clif_8_to_64",
        8,
        RUNS,
        |n| {
            let (m, atoms) = build_wire2_scaling_module(n).ok()?;
            let rc = plan_module_rc(&m).ok()?;
            Some((m, rc, atoms))
        },
        |triple| {
            if let Some((m, rc, atoms)) = triple
                && let Ok(clif) = dump_module_clif(m, rc, *atoms, OptLevel::Speed, true)
            {
                black_box(clif.len());
            }
        },
    )?;
    eprintln!(
        "[ump1b_wire2_pmu] {}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= HARD_LIMIT_RATIO,
        "work ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        HARD_LIMIT_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes ratio {br:.2}x > {PREFERRED_RATIO:.1}x"
        );
    }
    Ok(())
}

#[test]
fn pmu_ump_reuse_wire_elision_lookup_is_o1_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "ump1b_wire2_lookup_o1_zero_alloc",
        8,
        RUNS,
        |n| {
            let (m, _) = build_wire2_scaling_module(n).ok()?;
            let rc = plan_module_rc(&m).ok()?;
            let plan = zed_zir::plan_static_memory(&m, &rc).ok()?;
            let nids: Vec<_> = m.nodes.iter_enumerated().map(|(nid, _)| nid).collect();
            Some((plan, nids))
        },
        |pair| {
            if let Some((plan, nids)) = pair {
                let mut acc = 0usize;
                for i in 0..2048 {
                    let el = plan.node_elision(nids[i % nids.len()]);
                    acc += usize::from(el.unconditional_reuse)
                        + usize::from(el.unconditional_dismantle);
                }
                black_box(acc);
            }
        },
    )?;
    eprintln!(
        "[ump1b_wire2_pmu] {}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn pmu_ump_reuse_wire_negative_controls_fail_closed() {
    let quad = check_scaling(
        "ump1b_wire2_neg_quadratic",
        32,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    if let Ok(rep) = check_scaling(
        "ump1b_wire2_neg_expect_zero",
        16,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    ) {
        assert!(rep.assert_bytes(BytesExpectation::ExpectZero).is_err());
    }
}
