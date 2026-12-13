//! `ZED_BENCH_REQUIRE_PMU=1` `1x -> 8x` scaling benchmarks proving `O(1)` (`1.00x`)
//! heap-byte allocation on:
//! 1. `PVec` `else #outOfBounds -> xs` tail loop (§2.4.1 built-in restitution),
//! 2. `PMap` user `update_checked(m, k, v) else #notFound -> m` tail loop (§2.4.1 user fn),
//! 3. Record-nested `state with { xs = ... }` Version 1 & Version 2 tail loops (§2.4.2 + §2.4.1).
//!
//! Also verifies 100% persistence on dynamically shared (`rc == 2`) inputs.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    ModuleRcPlan, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
    verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type BenchModule = (ZirModule, ModuleRcPlan, AtomTable, FuncId, FuncId);
type RecordBenchModule = (
    ZirModule,
    ModuleRcPlan,
    AtomTable,
    FuncId,
    FuncId,
    SymId,
    SymId,
);

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn assert_o1_bytes(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: n={}..{} metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded {:.1}x work ratio: {:.2}x",
        rep.name,
        PREFERRED_RATIO,
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_some(),
        "{} must report a non-zero baseline bytes_ratio (got None): {rep:?}",
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= 1.25,
            "{} allocated O(N) heap bytes instead of O(1): bytes_ratio={:.2}x ({}->{})",
            rep.name,
            br,
            rep.bytes_small,
            rep.bytes_large
        );
    }
}

fn build_pvec_restitute_loop() -> Result<BenchModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let int_f = bounded(0, 1_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let set_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("loop_vec"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, k16) = b.emit_const(root, ConstVal::Int(Int::from(16)), bounded(16, 16), sp)?;
    let (_, done) = b.emit_prim(root, PrimOp::Le, &[ps[0], z], bool_f, sp)?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[ps[1]])?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, idx) = b.emit_prim(br_rec, PrimOp::Mod, &[ps[0], k16], bounded(0, 15), sp)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, set_r) = b.emit_prim(eb, PrimOp::ArraySet, &[ps[1], idx, ps[0]], set_f, sp)?;
    b.set_region_results(eb, &[set_r])?;
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    b.set_region_results(ha, &[ps[1]])?;
    let (_, xs2) = b.emit_else_handle(
        br_rec,
        eb,
        &[ElseArm {
            atom: oob,
            handler: ha,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, n1) = b.emit_prim(br_rec, PrimOp::Sub, &[ps[0], o], int_f.clone(), sp)?;
    let (_, tr) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[n1, xs2[0]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tr[0]])?;

    let (_, g) = b.emit_gamma(
        root,
        done,
        &[],
        &[br_rec, br_base],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(root, &[g[0]])?;

    // Unique-input entry harness: builds 8-element PVec at rc == 1 and runs loop_vec(n, xs).
    let (fid_run, r_run, p_run) = b.begin_function(
        interner.intern("run_vec"),
        &[ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    b.set_entry(fid_run);
    let mut elems = Vec::with_capacity(8);
    for i in 0..8_i64 {
        elems.push(
            b.emit_const(r_run, ConstVal::Int(Int::from(i)), bounded(i, i), sp)?
                .1,
        );
    }
    let (_, init_v) = b.emit_prim(r_run, PrimOp::ArrayMake, &elems, arr_f.clone(), sp)?;
    let (_, out) = b.emit_apply(
        r_run,
        ApplyTarget::Direct(fid),
        &[p_run[0], init_v],
        &[arr_f],
        sp,
    )?;
    b.set_region_results(r_run, &[out[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    assert_eq!(rc.restitute_count(), 1);
    assert_eq!(rc.rc_stats().dups, 0);
    Ok((m, rc, atoms, fid_run, fid))
}

fn build_pmap_checked_loop() -> Result<BenchModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let nf = interner.intern("notFound");
    let sp = Span::synthetic();
    let int_f = bounded(0, 1_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let map_f = EdgeFact::typed(map_t.clone());
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let ret_f = EdgeFact::typed(ZirType::Union(vec![map_t, ZirType::Atom(Some(nf))]));

    let mut b = ModuleBuilder::new();
    let (fid_u, ru, pu) = b.begin_function(
        interner.intern("update_checked"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, has) = b.emit_prim(ru, PrimOp::MapContains, &[pu[0], pu[1]], bool_f.clone(), sp)?;
    let (br_miss, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_nf) = b.emit_const(br_miss, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(br_miss, &[c_nf])?;
    let (br_hit, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, m2) = b.emit_prim(
        br_hit,
        PrimOp::MapSet,
        &[pu[0], pu[1], pu[2]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(br_hit, &[m2])?;
    let (_, gu) = b.emit_gamma(
        ru,
        has,
        &[],
        &[br_miss, br_hit],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(ru, &[gu[0]])?;

    let (fid, root, ps) = b.begin_function(
        interner.intern("loop_map"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(map_f.clone())],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, k16) = b.emit_const(root, ConstVal::Int(Int::from(16)), bounded(16, 16), sp)?;
    let (_, done) = b.emit_prim(root, PrimOp::Le, &[ps[0], z], bool_f, sp)?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[ps[1]])?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, key) = b.emit_prim(br_rec, PrimOp::Mod, &[ps[0], k16], bounded(0, 15), sp)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, cu) = b.emit_apply(
        eb,
        ApplyTarget::Direct(fid_u),
        &[ps[1], key, ps[0]],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(eb, &[cu[0]])?;
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f)])?;
    b.set_region_results(ha, &[ps[1]])?;
    let (_, m_next) = b.emit_else_handle(
        br_rec,
        eb,
        &[ElseArm {
            atom: nf,
            handler: ha,
        }],
        None,
        &[],
        std::slice::from_ref(&map_f),
        sp,
    )?;
    let (_, n1) = b.emit_prim(br_rec, PrimOp::Sub, &[ps[0], o], int_f.clone(), sp)?;
    let (_, tr) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[n1, m_next[0]],
        std::slice::from_ref(&map_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tr[0]])?;

    let (_, g) = b.emit_gamma(
        root,
        done,
        &[],
        &[br_rec, br_base],
        std::slice::from_ref(&map_f),
        sp,
    )?;
    b.set_region_results(root, &[g[0]])?;

    // Unique-input entry harness: builds 8-entry PMap at rc == 1 and runs loop_map(n, m).
    let (fid_run, r_run, p_run) = b.begin_function(
        interner.intern("run_map"),
        &[ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    b.set_entry(fid_run);
    let mut kvs = Vec::with_capacity(16);
    for i in 0..8_i64 {
        let (_, kv) = b.emit_const(r_run, ConstVal::Int(Int::from(i)), bounded(i, i), sp)?;
        kvs.push(kv);
        kvs.push(kv);
    }
    let (_, init_m) = b.emit_prim(r_run, PrimOp::MapMake, &kvs, map_f.clone(), sp)?;
    let (_, out) = b.emit_apply(
        r_run,
        ApplyTarget::Direct(fid),
        &[p_run[0], init_m],
        &[map_f],
        sp,
    )?;
    b.set_region_results(r_run, &[out[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    assert_eq!(rc.restitute_count(), 1);
    assert_eq!(rc.rc_stats().dups, 0);
    Ok((m, rc, atoms, fid_run, fid))
}

fn build_record_nested_loop(version2: bool) -> Result<RecordBenchModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f_xs = interner.intern("xs");
    let f_cnt = interner.intern("count");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let int_f = bounded(0, 1_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let rec_t = ZirType::Record(vec![(f_cnt, ZirType::Int), (f_xs, arr_t.clone())]);
    let rec_f = EdgeFact::typed(rec_t);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let set_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern(if version2 {
            "loop_rec_v2"
        } else {
            "loop_rec_v1"
        }),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(rec_f.clone())],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, k16) = b.emit_const(root, ConstVal::Int(Int::from(16)), bounded(16, 16), sp)?;
    let (_, done) = b.emit_prim(root, PrimOp::Le, &[ps[0], z], bool_f, sp)?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[ps[1]])?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, idx) = b.emit_prim(br_rec, PrimOp::Mod, &[ps[0], k16], bounded(0, 15), sp)?;
    let (_, cur_c) = b.emit_prim(
        br_rec,
        PrimOp::RecordGet(f_cnt),
        &[ps[1]],
        int_f.clone(),
        sp,
    )?;
    let (_, next_c) = b.emit_prim(br_rec, PrimOp::Add, &[cur_c, o], int_f.clone(), sp)?;

    let xs2 = if version2 {
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, b_xs) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[ps[1]], arr_f.clone(), sp)?;
        let (_, set_r) = b.emit_prim(eb, PrimOp::ArraySet, &[b_xs, idx, ps[0]], set_f, sp)?;
        b.set_region_results(eb, &[set_r])?;
        let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
        let (_, h_xs) = b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[ps[1]], arr_f.clone(), sp)?;
        b.set_region_results(ha, &[h_xs])?;
        b.emit_else_handle(
            br_rec,
            eb,
            &[ElseArm {
                atom: oob,
                handler: ha,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?
        .1[0]
    } else {
        let (_, xs) = b.emit_prim(br_rec, PrimOp::RecordGet(f_xs), &[ps[1]], arr_f.clone(), sp)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, set_r) = b.emit_prim(eb, PrimOp::ArraySet, &[xs, idx, ps[0]], set_f, sp)?;
        b.set_region_results(eb, &[set_r])?;
        let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
        b.set_region_results(ha, &[xs])?;
        b.emit_else_handle(
            br_rec,
            eb,
            &[ElseArm {
                atom: oob,
                handler: ha,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?
        .1[0]
    };

    let (_, s1) = b.emit_prim(
        br_rec,
        PrimOp::RecordWith(f_xs),
        &[ps[1], xs2],
        rec_f.clone(),
        sp,
    )?;
    let (_, s2) = b.emit_prim(
        br_rec,
        PrimOp::RecordWith(f_cnt),
        &[s1, next_c],
        rec_f.clone(),
        sp,
    )?;
    let (_, n1) = b.emit_prim(br_rec, PrimOp::Sub, &[ps[0], o], int_f.clone(), sp)?;
    let (_, tr) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[n1, s2],
        std::slice::from_ref(&rec_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tr[0]])?;

    let (_, g) = b.emit_gamma(
        root,
        done,
        &[],
        &[br_rec, br_base],
        std::slice::from_ref(&rec_f),
        sp,
    )?;
    b.set_region_results(root, &[g[0]])?;

    // Unique-input entry harness: builds { count: 0, xs: [0..8] } at rc == 1 and runs loop.
    let (fid_run, r_run, p_run) = b.begin_function(
        interner.intern("run_rec"),
        &[ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    b.set_entry(fid_run);
    let mut elems = Vec::with_capacity(8);
    for i in 0..8_i64 {
        elems.push(
            b.emit_const(r_run, ConstVal::Int(Int::from(i)), bounded(i, i), sp)?
                .1,
        );
    }
    let (_, init_xs) = b.emit_prim(r_run, PrimOp::ArrayMake, &elems, arr_f, sp)?;
    let (_, k_c) = b.emit_const(
        r_run,
        ConstVal::Atom(f_cnt),
        EdgeFact::typed(ZirType::Atom(Some(f_cnt))),
        sp,
    )?;
    let (_, k_x) = b.emit_const(
        r_run,
        ConstVal::Atom(f_xs),
        EdgeFact::typed(ZirType::Atom(Some(f_xs))),
        sp,
    )?;
    let (_, z0) = b.emit_const(r_run, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, init_r) = b.emit_prim(
        r_run,
        PrimOp::RecordMake,
        &[k_c, z0, k_x, init_xs],
        rec_f.clone(),
        sp,
    )?;
    let (_, out) = b.emit_apply(
        r_run,
        ApplyTarget::Direct(fid),
        &[p_run[0], init_r],
        &[rec_f],
        sp,
    )?;
    b.set_region_results(r_run, &[out[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    assert_eq!(rc.restitute_count(), 1);
    assert!(rc.dismantle_take_count() >= 1);
    assert_eq!(rc.rc_stats().dups, 0);
    Ok((m, rc, atoms, fid_run, fid, f_xs, f_cnt))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn rc_restitute_and_dismantle_o1_heap_bytes_and_shared_persistence() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        // 1. PVec else #outOfBounds -> xs loop: O(1) heap bytes + shared persistence.
        let (mv, rcv, av, fid_vrun, fid_v) = build_pvec_restitute_loop()?;
        let jit_v = JitModule::compile(
            &mv,
            &rcv,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: av,
                enable_proof_opts: true,
            },
        )?;
        assert_eq!(jit_v.opt_stats().tail_calls_lowered, 1);
        let rep_v = check_scaling(
            "pvec_else_restitute_o1_bytes",
            4_000,
            5,
            |n| n as i64,
            |&steps| {
                let mut rt = RtContext::new(32);
                let res = jit_v
                    .call_func(fid_vrun, &mut rt, &[Word::int(steps)])
                    .expect("PVec restitute call must succeed");
                let allocs = rt.heap.stats().total_allocs;
                assert!(allocs <= 4, "PVec restitute loop allocated O(N): {allocs}");
                let is_flat = rt.heap.header(res).is_ok_and(|h| {
                    matches!(h.tag, zed_rt::ObjTag::FlatI64 | zed_rt::ObjTag::FlatF64)
                });
                assert!(
                    is_flat || rt.heap.stats().total_reuses >= (steps as u64) / 4,
                    "expected in-place reuse or inline FlatI64 mutation"
                );
                assert_eq!(rt.heap.pvec_get(res, 1).expect("pvec_get"), Word::int(1));
                rt.heap.dec_rc(res).expect("dec_rc");
                assert_eq!(rt.heap.live_objects(), 0);
                black_box(allocs);
            },
        )?;
        assert_o1_bytes(&rep_v);

        // Shared (rc == 2) PVec persistence check.
        let mut rt_sv = RtContext::new(32);
        let pv_orig = rt_sv.heap.alloc_pvec(&[
            Word::int(10),
            Word::int(20),
            Word::int(30),
            Word::int(40),
            Word::int(50),
            Word::int(60),
            Word::int(70),
            Word::int(80),
        ])?;
        let pv_upd = jit_v.call_func(fid_v, &mut rt_sv, &[Word::int(32), pv_orig])?;
        assert_eq!(rt_sv.heap.pvec_get(pv_orig, 1)?, Word::int(20));
        assert_eq!(rt_sv.heap.pvec_get(pv_upd, 1)?, Word::int(1));
        rt_sv.heap.dec_rc(pv_upd)?;
        rt_sv.heap.dec_rc(pv_orig)?;
        assert_eq!(rt_sv.heap.live_objects(), 0);

        // 2. PMap user update_checked(m, k, v) else #notFound -> m loop: O(1) heap bytes + shared persistence.
        let (mm, rcm, am, fid_mrun, fid_m) = build_pmap_checked_loop()?;
        let jit_m = JitModule::compile(
            &mm,
            &rcm,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: am,
                enable_proof_opts: true,
            },
        )?;
        assert_eq!(jit_m.opt_stats().tail_calls_lowered, 1);
        let rep_m = check_scaling(
            "pmap_user_checked_restitute_o1_bytes",
            2_000,
            5,
            |n| n as i64,
            |&steps| {
                let mut rt = RtContext::new(32);
                let res = jit_m
                    .call_func(fid_mrun, &mut rt, &[Word::int(steps)])
                    .expect("PMap restitute call must succeed");
                let allocs = rt.heap.stats().total_allocs;
                assert!(
                    allocs <= 20,
                    "PMap checked restitute loop allocated O(N): {allocs}"
                );
                assert_eq!(
                    rt.heap.pmap_get(res, Word::int(1)).expect("pmap_get"),
                    Some(Word::int(1))
                );
                rt.heap.dec_rc(res).expect("dec_rc");
                assert_eq!(rt.heap.live_objects(), 0);
                black_box(allocs);
            },
        )?;
        assert_o1_bytes(&rep_m);

        // Shared (rc == 2) PMap persistence check.
        let mut rt_sm = RtContext::new(32);
        let pairs: Vec<(Word, Word)> = (0..8).map(|i| (Word::int(i), Word::int(100 + i))).collect();
        let pm_orig = rt_sm.heap.alloc_pmap(&pairs)?;
        let pm_upd = jit_m.call_func(fid_m, &mut rt_sm, &[Word::int(32), pm_orig])?;
        assert_eq!(
            rt_sm.heap.pmap_get(pm_orig, Word::int(3))?,
            Some(Word::int(103))
        );
        assert_eq!(
            rt_sm.heap.pmap_get(pm_upd, Word::int(3))?,
            Some(Word::int(3))
        );
        rt_sm.heap.dec_rc(pm_upd)?;
        rt_sm.heap.dec_rc(pm_orig)?;
        assert_eq!(rt_sm.heap.live_objects(), 0);

        // 3. Record-nested PVec + else #outOfBounds -> ... Version 1 & Version 2: O(1) heap bytes!
        for version2 in [false, true] {
            let (mr, rcr, ar, fid_rrun, fid_r, f_xs, f_cnt) = build_record_nested_loop(version2)?;
            let jit_r = JitModule::compile(
                &mr,
                &rcr,
                JitConfig {
                    opt_level: OptLevel::Speed,
                    atoms: ar,
                    enable_proof_opts: true,
                },
            )?;
            assert_eq!(jit_r.opt_stats().tail_calls_lowered, 1);
            let label = if version2 {
                "record_dismantle_else_v2_o1_bytes"
            } else {
                "record_dismantle_else_v1_o1_bytes"
            };
            let rep_r = check_scaling(
                label,
                2_000,
                5,
                |n| n as i64,
                |&steps| {
                    let mut rt = RtContext::new(32);
                    let res = jit_r
                        .call_func(fid_rrun, &mut rt, &[Word::int(steps)])
                        .expect("record restitute call must succeed");
                    let allocs = rt.heap.stats().total_allocs;
                    assert!(allocs <= 6, "{label} allocated O(N): {allocs}");
                    assert_eq!(
                        rt.heap.record_get(res, f_cnt.0).expect("record_get cnt"),
                        Word::int(steps)
                    );
                    let xs_w = rt.heap.record_get(res, f_xs.0).expect("record_get xs");
                    assert_eq!(rt.heap.pvec_get(xs_w, 1).expect("pvec_get"), Word::int(1));
                    rt.heap.dec_rc(res).expect("dec_rc");
                    assert_eq!(rt.heap.live_objects(), 0);
                    black_box(allocs);
                },
            )?;
            assert_o1_bytes(&rep_r);

            // Shared (rc == 2) Record persistence check.
            let mut rt_sr = RtContext::new(32);
            let pv = rt_sr.heap.alloc_pvec(&[
                Word::int(10),
                Word::int(20),
                Word::int(30),
                Word::int(40),
                Word::int(50),
                Word::int(60),
                Word::int(70),
                Word::int(80),
            ])?;
            let r_orig = rt_sr
                .heap
                .alloc_record(&[(f_cnt.0, Word::int(0)), (f_xs.0, pv)])?;
            rt_sr.heap.dec_rc(pv)?;
            let r_upd = jit_r.call_func(fid_r, &mut rt_sr, &[Word::int(32), r_orig])?;
            assert_eq!(rt_sr.heap.record_get(r_orig, f_cnt.0)?, Word::int(0));
            assert_eq!(
                rt_sr
                    .heap
                    .pvec_get(rt_sr.heap.record_get(r_orig, f_xs.0)?, 5)?,
                Word::int(60)
            );
            assert_eq!(rt_sr.heap.record_get(r_upd, f_cnt.0)?, Word::int(32));
            assert_eq!(
                rt_sr
                    .heap
                    .pvec_get(rt_sr.heap.record_get(r_upd, f_xs.0)?, 5)?,
                Word::int(5)
            );
            rt_sr.heap.dec_rc(r_upd)?;
            rt_sr.heap.dec_rc(r_orig)?;
            assert_eq!(rt_sr.heap.live_objects(), 0);
        }
        Ok(())
    }
}
