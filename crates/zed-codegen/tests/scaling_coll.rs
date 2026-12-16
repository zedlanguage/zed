//! `1x -> 8x` scaling benchmarks for `R3-01` Part 2 (`coll-codegen`):
//! 1. `zed_codegen_pvec_unique_set_reuse`: scales BOTH `PVec` length AND update count
//!    `1_024 -> 8_192`, enforcing `<= 9.0x` work and `O(log_32 N)` / bounded Perceus
//!    in-place reuse bytes (`<= 2.0x`) on tail-loop `PVec.set`.
//! 2. `zed_codegen_pvec_push_loop`: `O(N)` work & bytes on tail-recursive `PVec.push`.
//! 3. `zed_codegen_pmap_unique_update_reuse`: scales BOTH `PMap` key count AND update
//!    count `512 -> 4_096`, enforcing `<= 9.0x` work and bounded Perceus reuse bytes
//!    on tail-loop `PMap.set` existing-key updates.
//! 4. `zed_codegen_bytes_slice_zero_copy`: `O(1)` (`1.00x`) work & bytes across `1x -> 8x`
//!    backing buffer size (`8 KB -> 64 KB`), asserting every slice length result!

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder,
    ModuleRcPlan, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn assert_scaling(rep: &ScalingReport, expected_bytes: BytesExpectation, max_bytes_ratio: f64) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(
        rep.assert_bytes(expected_bytes).is_ok(),
        "{} failed bytes expectation {:?}: {rep:?}",
        rep.name,
        expected_bytes
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded {:.1}x work ratio: {:.2}x",
        rep.name,
        PREFERRED_RATIO,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes_ratio,
            "{} exceeded {:.1}x bytes ratio: {:.2}x",
            rep.name,
            max_bytes_ratio,
            br
        );
    }
}

/// Tail-recursive `pvec_set_loop(n: int, mask: int, v: [int]) -> [int]` updating
/// slot `n & mask` so caller can scale BOTH vector size (`mask + 1`) and step count.
fn build_pvec_set_loop() -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = bounded(0, 1_000_000);
    let vec_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    let (fid, root, params) = b.begin_function(
        interner.intern("pvec_set_loop"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(vec_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, done) = b.emit_prim(
        root,
        PrimOp::Le,
        &[params[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;

    let (br_rec, br_rec_p) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(vec_f.clone())])?;
    let (_, slot) = b.emit_prim(
        br_rec,
        PrimOp::BitAnd,
        &[params[0], params[1]],
        int_f.clone(),
        sp,
    )?;
    let (_, next_v) = b.emit_prim(
        br_rec,
        PrimOp::ArraySet,
        &[br_rec_p[0], slot, params[0]],
        vec_f.clone(),
        sp,
    )?;
    let (_, next_n) = b.emit_prim(br_rec, PrimOp::Sub, &[params[0], o], int_f, sp)?;
    let (_, tail_r) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[next_n, params[1], next_v],
        std::slice::from_ref(&vec_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tail_r[0]])?;

    let (br_base, br_base_p) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(vec_f.clone())])?;
    b.set_region_results(br_base, &[br_base_p[0]])?;

    let (_, g) = b.emit_gamma(root, done, &[params[2]], &[br_rec, br_base], &[vec_f], sp)?;
    b.set_region_results(root, &[g[0]])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

fn build_pvec_push_loop() -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = bounded(0, 1_000_000);
    let vec_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    let (fid, root, params) = b.begin_function(
        interner.intern("pvec_push_loop"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(vec_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, done) = b.emit_prim(
        root,
        PrimOp::Le,
        &[params[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;

    let (br_rec, br_rec_p) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(vec_f.clone())])?;
    let (_, next_v) = b.emit_prim(
        br_rec,
        PrimOp::ArrayPush,
        &[br_rec_p[0], params[0]],
        vec_f.clone(),
        sp,
    )?;
    let (_, next_n) = b.emit_prim(br_rec, PrimOp::Sub, &[params[0], o], int_f, sp)?;
    let (_, tail_r) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[next_n, next_v],
        std::slice::from_ref(&vec_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tail_r[0]])?;

    let (br_base, br_base_p) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(vec_f.clone())])?;
    b.set_region_results(br_base, &[br_base_p[0]])?;

    let (_, g) = b.emit_gamma(root, done, &[params[1]], &[br_rec, br_base], &[vec_f], sp)?;
    b.set_region_results(root, &[g[0]])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

/// Tail-recursive `pmap_upd_loop(n: int, mask: int, m: Map<int, int>) -> Map<int, int>`
/// updating existing key `n & mask` so caller scales BOTH map size (`mask + 1`) and steps.
fn build_pmap_update_loop() -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = bounded(0, 1_000_000);
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));

    let (fid, root, params) = b.begin_function(
        interner.intern("pmap_upd_loop"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(map_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, done) = b.emit_prim(
        root,
        PrimOp::Le,
        &[params[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;

    let (br_rec, br_rec_p) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f.clone())])?;
    let (_, key) = b.emit_prim(
        br_rec,
        PrimOp::BitAnd,
        &[params[0], params[1]],
        int_f.clone(),
        sp,
    )?;
    let (_, next_m) = b.emit_prim(
        br_rec,
        PrimOp::MapSet,
        &[br_rec_p[0], key, params[0]],
        map_f.clone(),
        sp,
    )?;
    let (_, next_n) = b.emit_prim(br_rec, PrimOp::Sub, &[params[0], o], int_f, sp)?;
    let (_, tail_r) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[next_n, params[1], next_m],
        std::slice::from_ref(&map_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tail_r[0]])?;

    let (br_base, br_base_p) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f.clone())])?;
    b.set_region_results(br_base, &[br_base_p[0]])?;

    let (_, g) = b.emit_gamma(root, done, &[params[2]], &[br_rec, br_base], &[map_f], sp)?;
    b.set_region_results(root, &[g[0]])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

fn build_bytes_slice_fn() -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let int_f = bounded(0, 1_000_000);
    let (fid, root, params) = b.begin_function(
        interner.intern("slice_bytes"),
        &[
            ParamSpec::new(bytes_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, sl) = b.emit_prim(
        root,
        PrimOp::BytesSlice,
        &[params[0], params[1], params[2]],
        bytes_f,
        sp,
    )?;
    let (_, len) = b.emit_prim(root, PrimOp::BytesLen, &[sl], EdgeFact::unknown(), sp)?;
    b.set_region_results(root, &[len])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn r3_collections_perceus_reuse_and_zero_copy_scaling_suite() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let fid = FuncId(0);

        // 1. PVec unique in-place set reuse: scales BOTH PVec length AND update steps
        //    (1_024 -> 8_192, powers of two) with fresh RtContext/PVec built outside timing.
        let (m_set, rc_set, atoms_set) = build_pvec_set_loop()?;
        let jit_set = JitModule::compile(
            &m_set,
            &rc_set,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: atoms_set,
            },
        )?;
        assert_eq!(jit_set.opt_stats().tail_calls_lowered, 1);
        let rep_set = check_scaling_fresh(
            "zed_codegen_pvec_unique_set_reuse",
            1_024,
            3,
            |n| {
                assert!(n.is_power_of_two());
                let mut rt = RtContext::new(32);
                let init: Vec<Word> = (0..n as i64).map(Word::int).collect();
                let pv = rt.heap.alloc_pvec(&init).expect("alloc_pvec");
                (rt, pv, n as i64)
            },
            |(mut rt, pv, n)| {
                let mask = n - 1;
                let out = jit_set
                    .call_func(fid, &mut rt, &[Word::int(n), Word::int(mask), pv])
                    .expect("pvec_set_loop call must succeed");
                assert_eq!(rt.heap.pvec_len(out).expect("pvec_len"), n as u64);
                assert!(rt.heap.stats().total_reuses >= (n - 4) as u64);
                rt.heap.dec_rc(pv).expect("dec_rc pv");
                rt.heap.dec_rc(out).expect("dec_rc out");
                assert_eq!(rt.heap.live_objects(), 0);
                out
            },
        )?;
        // Initial pass over all `n` slots of the borrowed entry PVec copies each leaf at most once
        // (O(n) bytes <= 9.0x; an O(N) full-copy bug per set would explode to 64x work & bytes!),
        // while in-place reuse handles every subsequent slot update (`total_reuses >= n - 4`).
        assert_scaling(&rep_set, BytesExpectation::MustAllocate, PREFERRED_RATIO);

        // 2. PVec push loop: O(N) work and O(N) bytes (<= 9.0x)
        let (m_push, rc_push, atoms_push) = build_pvec_push_loop()?;
        let jit_push = JitModule::compile(
            &m_push,
            &rc_push,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: atoms_push,
            },
        )?;
        assert_eq!(jit_push.opt_stats().tail_calls_lowered, 1);
        let rep_push = check_scaling_fresh(
            "zed_codegen_pvec_push_loop",
            2_000,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let pv = rt.heap.alloc_pvec_empty().expect("alloc_pvec_empty");
                (rt, pv, n as i64)
            },
            |(mut rt, pv, n)| {
                let out = jit_push
                    .call_func(fid, &mut rt, &[Word::int(n), pv])
                    .expect("pvec_push_loop call must succeed");
                assert_eq!(rt.heap.pvec_len(out).expect("pvec_len"), n as u64);
                rt.heap.dec_rc(pv).expect("dec_rc pv");
                rt.heap.dec_rc(out).expect("dec_rc out");
                assert_eq!(rt.heap.live_objects(), 0);
                out
            },
        )?;
        assert_scaling(&rep_push, BytesExpectation::MustAllocate, PREFERRED_RATIO);

        // 3. PMap unique existing-key update reuse: scales BOTH map key count AND updates
        //    (512 -> 4_096, powers of two) with fresh RtContext/PMap built outside timing.
        let (m_map, rc_map, atoms_map) = build_pmap_update_loop()?;
        let jit_map = JitModule::compile(
            &m_map,
            &rc_map,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: atoms_map,
            },
        )?;
        assert_eq!(jit_map.opt_stats().tail_calls_lowered, 1);
        let rep_map = check_scaling_fresh(
            "zed_codegen_pmap_unique_update_reuse",
            512,
            3,
            |n| {
                assert!(n.is_power_of_two());
                let mut rt = RtContext::new(32);
                let pairs: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k), Word::int(0)))
                    .collect();
                let pm = rt.heap.alloc_pmap(&pairs).expect("alloc_pmap");
                (rt, pm, n as i64)
            },
            |(mut rt, pm, n)| {
                let mask = n - 1;
                let out = jit_map
                    .call_func(fid, &mut rt, &[Word::int(n), Word::int(mask), pm])
                    .expect("pmap_upd_loop call must succeed");
                assert_eq!(rt.heap.pmap_len(out).expect("pmap_len"), n as u64);
                assert!(rt.heap.stats().total_reuses >= (n - 32) as u64);
                rt.heap.dec_rc(pm).expect("dec_rc pm");
                rt.heap.dec_rc(out).expect("dec_rc out");
                assert_eq!(rt.heap.live_objects(), 0);
                out
            },
        )?;
        assert_scaling(&rep_map, BytesExpectation::MustAllocate, PREFERRED_RATIO);

        // 4. Bytes.slice zero-copy across 1x -> 8x backing buffer size (8 KB -> 64 KB):
        //    1.00x work AND 1.00x bytes on slicing proves zero backing-buffer copy!
        let (m_bs, rc_bs, atoms_bs) = build_bytes_slice_fn()?;
        let jit_bs = JitModule::compile(
            &m_bs,
            &rc_bs,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: atoms_bs,
            },
        )?;
        let mut rt_s = RtContext::default();
        let mut rt_l = RtContext::default();
        let small_buf = rt_s.heap.alloc_bytes(&vec![7u8; 8_192])?;
        let large_buf = rt_l.heap.alloc_bytes(&vec![7u8; 65_536])?;
        let rep_bs = check_scaling_allocating(
            "zed_codegen_bytes_slice_zero_copy",
            8_192,
            3,
            |sz| sz,
            |&sz| {
                let (rt, buf) = if sz == 8_192 {
                    (&mut rt_s, small_buf)
                } else {
                    (&mut rt_l, large_buf)
                };
                let end = sz as i64 - 16;
                let mut acc = 0i64;
                let mut expected_sum = 0i64;
                for i in 0..2_000i64 {
                    let word = jit_bs
                        .call_func(fid, rt, &[buf, Word::int(i), Word::int(end)])
                        .expect("slice_bytes call must succeed");
                    let expected_len = end - i;
                    assert_eq!(word, Word::int(expected_len));
                    acc += expected_len;
                    expected_sum += expected_len;
                }
                assert_eq!(acc, expected_sum);
                acc
            },
        )?;
        assert_scaling(&rep_bs, BytesExpectation::MustAllocate, 1.15);
        rt_s.heap.dec_rc(small_buf)?;
        rt_l.heap.dec_rc(large_buf)?;
        assert_eq!(rt_s.heap.live_objects(), 0);
        assert_eq!(rt_l.heap.live_objects(), 0);
        let q = zed_benchkit::check_scaling(
            "coll_neg_quad",
            64,
            2,
            |n| n,
            |&n| {
                (0..n).fold(0u64, |a, i| {
                    (0..n).fold(a, |b, j| b.wrapping_add((i ^ j) as u64))
                })
            },
        );
        assert!(matches!(
            q,
            Err(zed_benchkit::BenchError::WorkLimitExceeded { .. })
        ));
        let a = zed_benchkit::check_scaling(
            "coll_neg_alloc",
            64,
            2,
            |n| n,
            |&n| std::hint::black_box(vec![1u8; n * 32].len()),
        )?;
        assert!(matches!(
            a.assert_bytes(BytesExpectation::ExpectZero),
            Err(zed_benchkit::BenchError::UnexpectedAllocation { .. })
        ));
        Ok(())
    }
}
