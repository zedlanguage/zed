//! Hardware-PMU (`ZED_BENCH_REQUIRE_PMU=1`) `1x -> 8x` scaling benchmarks for
//! `R3-02b2` (`join-codegen`):
//! 1. `O(1)` (`<= 1.5x` work, 0 allocs) on static-order-pruned `sortBy` (`ElideNoOp`).
//! 2. `O(1)` / `O(log n)` (`<= 1.5x` work & bytes) on shared-subtree persistent `diff`.
//! 3. `O(log n)` (`<= 2.0x` work) on `PamSeq` positional `slice`.
//! 4. `O(log n)` (`<= 2.0x` work, 0 allocs) on `PamSeq` augmented `rangeSummary`.
//! 5. `<= 9.0x` work & heap bytes on `Seq` `chunkBy`, Blelloch `#parallel` prefix scan,
//!    binary 3-region join, 3-way Leapfrog join, and `MaxEnd` interval overlap join.

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp, ZirModule, ZirType,
    plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SORT_FLAG_ELIDE_NOOP: i64 = 8;
const SCAN_PAR_INT_ADD_FLAGS: i64 = (2 << 2) | (1 << 5);
const JOIN3_OUTER_FLAGS: i64 = 1 | (1 << 2) | (1 << 4) | (1 << 6) | (1 << 8);
const NWAY_JOIN_INNER: i64 = 0;
const NWAY_INTERVAL_HALF_OPEN: i64 = 3;

fn assert_ratio(
    rep: &ScalingReport,
    max_work: f64,
    expected_bytes: BytesExpectation,
    max_bytes: f64,
) {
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
        rep.work_ratio <= max_work,
        "{} exceeded {:.2}x work ratio: {:.2}x",
        rep.name,
        max_work,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} exceeded {:.2}x bytes ratio: {:.2}x",
            rep.name,
            max_bytes,
            br
        );
    }
}

fn compile_zir(
    m: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
) -> Result<JitModule, Box<dyn Error>> {
    Ok(JitModule::compile(
        m,
        rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?)
}

fn build_prim_wrapper(
    name: &str,
    op: PrimOp,
    param_tys: &[ZirType],
    const_args: &[(usize, ConstVal, ZirType)],
    ret_ty: ZirType,
) -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let specs: Vec<ParamSpec> = param_tys
        .iter()
        .cloned()
        .map(|t| ParamSpec::new(EdgeFact::typed(t)))
        .collect();
    let (fid, root, params) = b.begin_function(interner.intern(name), &specs, true, sp)?;
    b.set_entry(fid);
    let total = params.len() + const_args.len();
    let mut inputs = vec![zed_zir::ValueId(0); total];
    let mut p_idx = 0usize;
    for (slot, dst) in inputs.iter_mut().enumerate() {
        if let Some((_, cv, ty)) = const_args.iter().find(|(pos, _, _)| *pos == slot) {
            let (_, cid) = b.emit_const(root, cv.clone(), EdgeFact::typed(ty.clone()), sp)?;
            *dst = cid;
        } else {
            *dst = params[p_idx];
            p_idx += 1;
        }
    }
    let (_, out) = b.emit_prim(root, op, &inputs, EdgeFact::typed(ret_ty), sp)?;
    b.set_region_results(root, &[out])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

fn build_chunk_by_div16_fn() -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let out_ty = ZirType::Array(Box::new(arr_ty.clone()));
    let (fid, root, params) = b.begin_function(
        interner.intern("chunk_div16"),
        &[ParamSpec::new(EdgeFact::typed(arr_ty))],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (lam_reg, lam_p) = b.create_region(
        zed_zir::RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let (_, c4) = b.emit_const(
        lam_reg,
        ConstVal::Int(Int::from(4)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, k) = b.emit_prim(
        lam_reg,
        PrimOp::Shr,
        &[lam_p[0], c4],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(lam_reg, &[k])?;
    let (_, clo) = b.emit_lambda(root, lam_reg, 1, 1, &[], EdgeFact::unknown(), sp)?;
    let (_, res) = b.emit_prim(
        root,
        PrimOp::SeqChunkBy,
        &[params[0], clo],
        EdgeFact::typed(out_ty),
        sp,
    )?;
    b.set_region_results(root, &[res])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

#[test]
fn r3_joins_full_pmu_scaling_suite() -> TestRes {
    run_o1_and_ologn_scaling()?;
    run_linear_work_scaling()
}

#[expect(
    unsafe_code,
    reason = "PMU scaling harness invokes raw-Word RtHeap and JIT APIs"
)]
#[expect(
    clippy::expect_used,
    reason = "integration scaling helper panics on unexpected test harness error"
)]
fn run_o1_and_ologn_scaling() -> TestRes {
    // SAFETY: Every Word passed to JIT belongs to the test's own live RtHeap.
    unsafe {
        let fid = FuncId(0);
        let arr_int = ZirType::Array(Box::new(ZirType::Int));
        let map_ii = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));

        // 1. O(1) order-pruned sortBy (ElideNoOp): 1_024 -> 8_192, <= 1.5x work, 0 bytes
        let (m, rc, at) = build_prim_wrapper(
            "sort_noop",
            PrimOp::SeqSort,
            std::slice::from_ref(&arr_int),
            &[(
                1,
                ConstVal::Int(Int::from(SORT_FLAG_ELIDE_NOOP)),
                ZirType::Int,
            )],
            arr_int.clone(),
        )?;
        let jit = compile_zir(&m, &rc, at)?;
        let mut rt_s = RtContext::new(32);
        let mut rt_l = RtContext::new(32);
        let seq_s = rt_s
            .heap
            .alloc_pam_seq(&(0..1_024i64).map(Word::int).collect::<Vec<_>>())?;
        let seq_l = rt_l
            .heap
            .alloc_pam_seq(&(0..8_192i64).map(Word::int).collect::<Vec<_>>())?;
        let rep = check_scaling(
            "r3_sort_elide_noop_o1",
            1_024,
            3,
            |n| n,
            |&n| {
                let (rt, seq) = if n == 1_024 {
                    (&mut rt_s, seq_s)
                } else {
                    (&mut rt_l, seq_l)
                };
                let mut total = 0u64;
                for _ in 0..4_000 {
                    let out = jit.call_func(fid, rt, &[seq]).expect("sort_noop");
                    total += rt.heap.pam_seq_len(out).expect("len");
                    rt.heap.dec_rc(out).expect("dec");
                }
                total
            },
        )?;
        assert_ratio(&rep, 1.5, BytesExpectation::ExpectZero, 1.5);
        rt_s.heap.dec_rc(seq_s)?;
        rt_l.heap.dec_rc(seq_l)?;
        assert_eq!(rt_s.heap.live_objects(), 0);
        assert_eq!(rt_l.heap.live_objects(), 0);

        // 2. O(1)/O(log n) shared-subtree persistent diff: 2_048 -> 16_384, <= 1.5x work
        let (m, rc, at) = build_prim_wrapper(
            "diff_sym",
            PrimOp::JoinDiff,
            &[map_ii.clone(), map_ii.clone()],
            &[(2, ConstVal::Int(Int::from(0)), ZirType::Int)],
            map_ii,
        )?;
        let jit_d = compile_zir(&m, &rc, at)?;
        let mut rt_s = RtContext::new(32);
        let mut rt_l = RtContext::new(32);
        let build_pair = |rt: &mut RtContext, n: i64| -> Result<(Word, Word), Box<dyn Error>> {
            let pairs: Vec<(Word, Word)> =
                (0..n).map(|k| (Word::int(k), Word::int(k * 2))).collect();
            let m0 = rt.heap.alloc_pmap(&pairs)?;
            rt.heap.inc_rc(m0)?;
            let m1 = rt.heap.pmap_insert(m0, Word::int(42), Word::int(999))?;
            Ok((m0, m1))
        };
        let (ms0, ms1) = build_pair(&mut rt_s, 2_048)?;
        let (ml0, ml1) = build_pair(&mut rt_l, 16_384)?;
        let rep = check_scaling_allocating(
            "r3_shared_subtree_diff_o1",
            2_048,
            3,
            |n| n,
            |&n| {
                let (rt, a, b) = if n == 2_048 {
                    (&mut rt_s, ms0, ms1)
                } else {
                    (&mut rt_l, ml0, ml1)
                };
                let mut acc = 0u64;
                for _ in 0..800 {
                    let out = jit_d.call_func(fid, rt, &[a, b]).expect("diff");
                    let len = rt.heap.pmap_len(out).expect("len");
                    assert_eq!(len, 1);
                    acc += len;
                    rt.heap.dec_rc(out).expect("dec");
                }
                acc
            },
        )?;
        assert_ratio(&rep, 1.5, BytesExpectation::MustAllocate, 1.5);
        for (rt, a, b) in [(&mut rt_s, ms0, ms1), (&mut rt_l, ml0, ml1)] {
            rt.heap.dec_rc(a)?;
            rt.heap.dec_rc(b)?;
            assert_eq!(rt.heap.live_objects(), 0);
        }

        // 3 & 4. O(log n) PamSeq slice (<= 2.0x) and zero-alloc rangeSummary (<= 2.0x, 0 bytes)
        let (m_sl, rc_sl, at_sl) = build_prim_wrapper(
            "seq_slice",
            PrimOp::SeqSlice,
            &[arr_int.clone(), ZirType::Int, ZirType::Int],
            &[],
            arr_int.clone(),
        )?;
        let jit_sl = compile_zir(&m_sl, &rc_sl, at_sl)?;
        let (m_rs, rc_rs, at_rs) = build_prim_wrapper(
            "seq_rsum",
            PrimOp::SeqRangeSummary,
            &[arr_int, ZirType::Int, ZirType::Int],
            &[],
            ZirType::Int,
        )?;
        let jit_rs = compile_zir(&m_rs, &rc_rs, at_rs)?;
        let mut rt_s = RtContext::new(32);
        let mut rt_l = RtContext::new(32);
        let seq_s = rt_s
            .heap
            .alloc_pam_seq(&(0..2_048i64).map(Word::int).collect::<Vec<_>>())?;
        let seq_l = rt_l
            .heap
            .alloc_pam_seq(&(0..16_384i64).map(Word::int).collect::<Vec<_>>())?;

        let rep_sl = check_scaling_allocating(
            "r3_pam_seq_slice_ologn",
            2_048,
            3,
            |n| n,
            |&n| {
                let (rt, seq) = if n == 2_048 {
                    (&mut rt_s, seq_s)
                } else {
                    (&mut rt_l, seq_l)
                };
                let lo = Word::int((n / 4) as i64);
                let hi = Word::int((3 * n / 4) as i64);
                let mut total = 0u64;
                for _ in 0..800 {
                    let out = jit_sl.call_func(fid, rt, &[seq, lo, hi]).expect("slice");
                    let len = rt.heap.pam_seq_len(out).expect("len");
                    assert_eq!(len, (n / 2) as u64);
                    total += len;
                    rt.heap.dec_rc(out).expect("dec");
                }
                total
            },
        )?;
        assert_ratio(&rep_sl, 2.0, BytesExpectation::MustAllocate, 2.0);

        let rep_rs = check_scaling(
            "r3_pam_seq_range_summary_ologn",
            2_048,
            3,
            |n| n,
            |&n| {
                let (rt, seq) = if n == 2_048 {
                    (&mut rt_s, seq_s)
                } else {
                    (&mut rt_l, seq_l)
                };
                let lo = Word::int((n / 4) as i64);
                let hi = Word::int((3 * n / 4) as i64);
                let mut acc = 0i64;
                for _ in 0..2_000 {
                    let w = jit_rs.call_func(fid, rt, &[seq, lo, hi]).expect("rsum");
                    acc = acc.wrapping_add(w.as_int().expect("i64"));
                }
                acc
            },
        )?;
        assert_ratio(&rep_rs, 2.0, BytesExpectation::ExpectZero, 2.0);
        rt_s.heap.dec_rc(seq_s)?;
        rt_l.heap.dec_rc(seq_l)?;
        assert_eq!(rt_s.heap.live_objects(), 0);
        assert_eq!(rt_l.heap.live_objects(), 0);
        Ok(())
    }
}

#[expect(
    unsafe_code,
    reason = "PMU scaling harness invokes raw-Word RtHeap and JIT APIs"
)]
#[expect(
    clippy::expect_used,
    reason = "integration scaling helper panics on unexpected test harness error"
)]
fn run_linear_work_scaling() -> TestRes {
    // SAFETY: Every Word passed to JIT belongs to the test's own live RtHeap.
    unsafe {
        let fid = FuncId(0);
        let arr_int = ZirType::Array(Box::new(ZirType::Int));
        let map_ii = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));

        // 5. Seq chunkBy: 1_024 -> 8_192, <= 9.0x work & bytes
        let (m, rc, at) = build_chunk_by_div16_fn()?;
        let jit_cb = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_seq_chunk_by_linear",
            1_024,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let xs: Vec<Word> = (0..n as i64).map(Word::int).collect();
                let seq = rt.heap.alloc_pam_seq(&xs).expect("alloc_pam_seq");
                (rt, seq, n)
            },
            |(mut rt, seq, n)| {
                let out = jit_cb.call_func(fid, &mut rt, &[seq]).expect("chunkBy");
                assert_eq!(rt.heap.pam_seq_len(out).expect("len"), (n / 16) as u64);
                rt.heap.dec_rc(seq).expect("dec");
                rt.heap.dec_rc(out).expect("dec");
                assert_eq!(rt.heap.live_objects(), 0);
                n
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );

        // 6. Blelloch #parallel prefix scan: 2_048 -> 16_384, <= 9.0x work & bytes
        let (m, rc, at) = build_prim_wrapper(
            "scan_par",
            PrimOp::PrefixScan,
            std::slice::from_ref(&arr_int),
            &[
                (
                    1,
                    ConstVal::Int(Int::from(SCAN_PAR_INT_ADD_FLAGS)),
                    ZirType::Int,
                ),
                (2, ConstVal::Unit, ZirType::Unit),
            ],
            arr_int.clone(),
        )?;
        let jit_sc = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_blelloch_parallel_scan_linear",
            2_048,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let xs: Vec<Word> = (1..=n as i64).map(Word::int).collect();
                let seq = rt.heap.alloc_pam_seq(&xs).expect("alloc_pam_seq");
                (rt, seq, n)
            },
            |(mut rt, seq, n)| {
                let out = jit_sc.call_func(fid, &mut rt, &[seq]).expect("scan_par");
                assert_eq!(rt.heap.pam_seq_len(out).expect("len"), n as u64);
                let last = rt.heap.pam_seq_get(out, (n - 1) as u64).expect("last");
                assert_eq!(last, Word::int((n as i64) * (n as i64 + 1) / 2));
                rt.heap.dec_rc(seq).expect("dec");
                rt.heap.dec_rc(out).expect("dec");
                assert_eq!(rt.heap.live_objects(), 0);
                last
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );

        // 7. Binary 3-region outer join: 512 -> 4_096, <= 9.0x work & bytes
        let (m, rc, at) = build_prim_wrapper(
            "join3_outer",
            PrimOp::Join3,
            &[map_ii.clone(), map_ii.clone()],
            &[(2, ConstVal::Int(Int::from(JOIN3_OUTER_FLAGS)), ZirType::Int)],
            map_ii.clone(),
        )?;
        let jit_j3 = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_binary_join3_linear",
            512,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let pa: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k), Word::int(k)))
                    .collect();
                let pb: Vec<(Word, Word)> = ((n / 2) as i64..(3 * n / 2) as i64)
                    .map(|k| (Word::int(k), Word::int(k * 10)))
                    .collect();
                let a = rt.heap.alloc_pmap(&pa).expect("a");
                let b = rt.heap.alloc_pmap(&pb).expect("b");
                (rt, a, b, n)
            },
            |(mut rt, a, b, n)| {
                let out = jit_j3.call_func(fid, &mut rt, &[a, b]).expect("join3");
                assert_eq!(rt.heap.pmap_len(out).expect("len"), (3 * n / 2) as u64);
                rt.heap.dec_rc(a).expect("dec");
                rt.heap.dec_rc(b).expect("dec");
                rt.heap.dec_rc(out).expect("dec");
                assert_eq!(rt.heap.live_objects(), 0);
                n
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );

        // 8. 3-way Leapfrog joinN: 512 -> 4_096, <= 9.0x work & bytes
        let (m, rc, at) = build_prim_wrapper(
            "join_nway3",
            PrimOp::JoinNWay,
            &[map_ii.clone(), map_ii.clone(), map_ii.clone()],
            &[(0, ConstVal::Int(Int::from(NWAY_JOIN_INNER)), ZirType::Int)],
            map_ii,
        )?;
        let jit_nw = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_nway_leapfrog_join_linear",
            512,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let p0: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k), Word::int(k)))
                    .collect();
                let p1: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k * 2), Word::int(k * 20)))
                    .collect();
                let p2: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k), Word::int(k * 3)))
                    .collect();
                let m0 = rt.heap.alloc_pmap(&p0).expect("m0");
                let m1 = rt.heap.alloc_pmap(&p1).expect("m1");
                let m2 = rt.heap.alloc_pmap(&p2).expect("m2");
                (rt, m0, m1, m2, n)
            },
            |(mut rt, m0, m1, m2, n)| {
                let out = jit_nw
                    .call_func(fid, &mut rt, &[m0, m1, m2])
                    .expect("joinN");
                assert_eq!(rt.heap.pmap_len(out).expect("len"), (n / 2) as u64);
                for w in [m0, m1, m2, out] {
                    rt.heap.dec_rc(w).expect("dec");
                }
                assert_eq!(rt.heap.live_objects(), 0);
                n
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );

        // 9. MaxEnd interval overlap join: 512 -> 4_096 disjoint 1-to-1 overlapping pairs, <= 9.0x
        let (m, rc, at) = build_prim_wrapper(
            "iv_join",
            PrimOp::JoinNWay,
            &[arr_int.clone(), arr_int.clone()],
            &[(
                0,
                ConstVal::Int(Int::from(NWAY_INTERVAL_HALF_OPEN)),
                ZirType::Int,
            )],
            arr_int,
        )?;
        let jit_iv = compile_zir(&m, &rc, at)?;
        let rep = check_scaling_fresh(
            "r3_interval_overlap_join_linear",
            512,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let mut la = Vec::with_capacity(n);
                let mut rb = Vec::with_capacity(n);
                for i in 0..n as i64 {
                    let base = i * 4;
                    la.push(
                        rt.heap
                            .alloc_tuple(&[Word::int(base), Word::int(base + 3), Word::int(i)])
                            .expect("tup"),
                    );
                    rb.push(
                        rt.heap
                            .alloc_tuple(&[Word::int(base + 1), Word::int(base + 4), Word::int(i)])
                            .expect("tup"),
                    );
                }
                let sa = rt.heap.alloc_pam_seq(&la).expect("sa");
                let sb = rt.heap.alloc_pam_seq(&rb).expect("sb");
                for w in la.into_iter().chain(rb) {
                    rt.heap.dec_rc(w).expect("dec");
                }
                (rt, sa, sb, n)
            },
            |(mut rt, sa, sb, n)| {
                let out = jit_iv.call_func(fid, &mut rt, &[sa, sb]).expect("iv_join");
                assert_eq!(rt.heap.pam_seq_len(out).expect("len"), n as u64);
                for w in [sa, sb, out] {
                    rt.heap.dec_rc(w).expect("dec");
                }
                assert_eq!(rt.heap.live_objects(), 0);
                n
            },
        )?;
        assert_ratio(
            &rep,
            PREFERRED_RATIO,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        );
        Ok(())
    }
}
