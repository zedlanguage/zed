//! 1x-vs-8x scaling verification (`<= 9.0x` work and bytes) for `R2-02`
//! `switch-gen`: dense jump-table switch compile time, `O(1)` jump-table
//! runtime dispatch (`~1.00x` at 8x arms), and Perceus record update ops.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec,
    PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn assert_scaling(rep: &ScalingReport, expected_bytes: BytesExpectation) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
        rep.assert_bytes(expected_bytes).is_ok(),
        "{} failed bytes expectation {:?}: {rep:?}",
        rep.name,
        expected_bytes
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

fn try_build_dense_switch_module(
    arm_count: usize,
) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, root, params) = b.begin_function(
        interner.intern("dense_sw"),
        &[ParamSpec::new(bounded_int(0, 10_000))],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut cur = root;
    let mut pending = Vec::with_capacity(arm_count);
    for i in 0..arm_count {
        let k = i as i64;
        let (_, ck) = b.emit_const(cur, ConstVal::Int(Int::from(k)), bounded_int(k, k), sp)?;
        let (_, pred) = b.emit_prim(
            cur,
            PrimOp::Eq,
            &[params[0], ck],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (th, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (el, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rv) = b.emit_const(
            th,
            ConstVal::Int(Int::from(k * 3 + 1)),
            bounded_int(0, 50_000),
            sp,
        )?;
        b.set_region_results(th, &[rv])?;
        pending.push((cur, pred, el, th));
        cur = el;
    }
    let (_, def_v) = b.emit_const(cur, ConstVal::Int(Int::from(0)), bounded_int(0, 50_000), sp)?;
    b.set_region_results(cur, &[def_v])?;
    let mut cv = def_v;
    while let Some((ow, pr, el, th)) = pending.pop() {
        b.set_region_results(el, &[cv])?;
        cv = b
            .emit_gamma(ow, pr, &[], &[el, th], &[bounded_int(0, 50_000)], sp)?
            .1[0];
    }
    b.set_region_results(root, &[cv])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

fn try_build_record_update_module(updates: usize) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f0 = interner.intern("f0");
    let f1 = interner.intern("f1");
    let f2 = interner.intern("f2");
    let (fid, root, params) = b.begin_function(
        interner.intern("rec_scale"),
        &[ParamSpec::new(EdgeFact::unknown())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, k0) = b.emit_const(
        root,
        ConstVal::Atom(f0),
        EdgeFact::typed(ZirType::Atom(Some(f0))),
        sp,
    )?;
    let (_, k1) = b.emit_const(
        root,
        ConstVal::Atom(f1),
        EdgeFact::typed(ZirType::Atom(Some(f1))),
        sp,
    )?;
    let (_, k2) = b.emit_const(
        root,
        ConstVal::Atom(f2),
        EdgeFact::typed(ZirType::Atom(Some(f2))),
        sp,
    )?;
    let (_, v0) = b.emit_const(root, ConstVal::Int(Int::from(0)), EdgeFact::unknown(), sp)?;
    let (_, mut rec) = b.emit_prim(
        root,
        PrimOp::RecordMake,
        &[k0, params[0], k1, v0, k2, v0],
        EdgeFact::unknown(),
        sp,
    )?;
    for i in 0..updates {
        let (_, val) = b.emit_const(
            root,
            ConstVal::Int(Int::from(i as i64)),
            EdgeFact::unknown(),
            sp,
        )?;
        let field = match i % 3 {
            0 => f0,
            1 => f1,
            _ => f2,
        };
        rec = b
            .emit_prim(
                root,
                PrimOp::RecordWith(field),
                &[rec, val],
                EdgeFact::unknown(),
                sp,
            )?
            .1;
    }
    let (_, out) = b.emit_prim(root, PrimOp::RecordGet(f0), &[rec], EdgeFact::unknown(), sp)?;
    b.set_region_results(root, &[out])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
    Ok((jit, fid))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn r2_switch_compile_dispatch_and_record_ops_scale_cleanly() -> Result<(), Box<dyn Error>> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        // 1. Dense jump-table switch compile time (32 -> 256 arms; avoids tiny-n dilution).
        let sw_compile = check_scaling_allocating(
            "zed_codegen_switch_compile",
            32,
            3,
            |n| try_build_dense_switch_module(n).expect("build dense switch"),
            |(m, rc)| {
                let compiled = JitModule::compile(
                    m,
                    rc,
                    JitConfig {
                        opt_level: OptLevel::Fast,
                        enable_proof_opts: true,
                        atoms: AtomTable::default(),
                    },
                )
                .expect("switch JIT compile must succeed");
                compiled.opt_stats().unboxed_scalars
            },
        )?;
        assert_scaling(&sw_compile, BytesExpectation::MustAllocate);

        // 2. O(1) jump-table runtime dispatch (32 -> 256 arms), asserting every single call result
        //    and constructing RtContext outside the timed window.
        let (sw_m_s, sw_rc_s) = try_build_dense_switch_module(32)?;
        let sw_fid_s = sw_m_s.entry.ok_or("missing switch entry")?;
        let sw_jit_s = JitModule::compile(
            &sw_m_s,
            &sw_rc_s,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: AtomTable::default(),
            },
        )?;
        let (sw_m_l, sw_rc_l) = try_build_dense_switch_module(256)?;
        let sw_fid_l = sw_m_l.entry.ok_or("missing switch entry")?;
        let sw_jit_l = JitModule::compile(
            &sw_m_l,
            &sw_rc_l,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: AtomTable::default(),
            },
        )?;
        let sw_dispatch = check_scaling_fresh(
            "zed_codegen_switch_dispatch",
            32,
            5,
            |n| (n, RtContext::default()),
            |(n, mut rt)| {
                let (jit, fid) = if n == 32 {
                    (&sw_jit_s, sw_fid_s)
                } else {
                    (&sw_jit_l, sw_fid_l)
                };
                let target_key = (n as i64) - 1;
                let expected = target_key * 3 + 1;
                let mut acc = 0_i64;
                for _ in 0..25_000 {
                    let word = jit
                        .call_func(fid, &mut rt, &[Word::int(target_key)])
                        .expect("switch_dispatch call must succeed");
                    assert_eq!(word, Word::int(expected));
                    acc = acc.wrapping_add(expected);
                }
                acc
            },
        )?;
        assert_scaling(&sw_dispatch, BytesExpectation::ExpectZero);
        assert!(
            sw_dispatch.work_ratio <= 1.5,
            "O(1) jump-table switch dispatch scaled super-constantly: {:.2}x > 1.5x",
            sw_dispatch.work_ratio
        );

        // 3. Record update ops (64 -> 512 updates, staying within the inline fast-path
        //    module node cap at both 1x and 8x) with pre-compiled JIT modules and
        //    RtContext built outside the timed window.
        let (rec_jit_s, rec_fid_s) = try_build_record_update_module(64)?;
        let (rec_jit_l, rec_fid_l) = try_build_record_update_module(512)?;
        let rec_ops = check_scaling_fresh(
            "zed_codegen_record_ops",
            64,
            5,
            |n| (n, RtContext::default()),
            |(n, mut rt)| {
                let (jit, fid) = if n == 64 {
                    (&rec_jit_s, rec_fid_s)
                } else {
                    (&rec_jit_l, rec_fid_l)
                };
                let w = jit
                    .call_func(fid, &mut rt, &[Word::int(1)])
                    .expect("record_ops call must succeed");
                // Last `i` with `i % 3 == 0` in `0..n` is `((n - 1) / 3) * 3`.
                let expected = (((n - 1) / 3) * 3) as i64;
                assert_eq!(w, Word::int(expected));
                rt.heap.dec_rc(w).expect("dec_rc");
                assert_eq!(rt.heap.live_objects(), 0);
                w
            },
        )?;
        assert_scaling(&rec_ops, BytesExpectation::MustAllocate);

        // 4. Negative controls proving the harness catches both quadratic work and
        //    unexpected heap allocations on a zero-alloc expectation.
        let neg_quad = check_scaling(
            "zed_codegen_r2_neg_ctrl_quadratic",
            64,
            2,
            |n| n,
            |&n| {
                let mut acc = 0_u64;
                for i in 0..n as u64 {
                    for j in 0..n as u64 {
                        acc = acc.wrapping_add(black_box(i ^ j));
                    }
                }
                black_box(acc)
            },
        );
        assert!(
            matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
            "expected quadratic negative control to fail WorkLimitExceeded, got {neg_quad:?}"
        );
        let neg_alloc = check_scaling(
            "zed_codegen_r2_neg_ctrl_unexpected_alloc",
            64,
            2,
            |n| n,
            |&n| {
                let buf: Vec<u64> = (0..n as u64).collect();
                black_box(buf.len())
            },
        )?;
        assert!(
            matches!(
                neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
                Err(BenchError::UnexpectedAllocation { .. })
            ),
            "expected allocating closure to fail ExpectZero"
        );
        Ok(())
    }
}
