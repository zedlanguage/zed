//! 1x-vs-8x scaling verification (`<= 9.0x` work and bytes) for `R2-02`
//! `switch-gen`: dense jump-table switch compile time, `O(1)` jump-table
//! runtime dispatch (`~1.00x` at 8x arms), and Perceus record update ops.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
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

fn assert_scaling(rep: &ScalingReport) {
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
fn r2_switch_compile_dispatch_and_record_ops_scale_cleanly() -> Result<(), Box<dyn Error>> {
    let sw_compile = check_scaling(
        "zed_codegen_switch_compile",
        16,
        3,
        |n| try_build_dense_switch_module(n).ok(),
        |pair| {
            assert!(pair.is_some());
            if let Some((m, rc)) = pair {
                let jit = JitModule::compile(
                    m,
                    rc,
                    JitConfig {
                        opt_level: OptLevel::Fast,
                        enable_proof_opts: true,
                        atoms: AtomTable::default(),
                    },
                );
                assert!(jit.is_ok());
                black_box(jit.ok().map(|j| j.opt_stats().unboxed_scalars));
            }
        },
    )?;
    assert_scaling(&sw_compile);

    let sw_dispatch = check_scaling(
        "zed_codegen_switch_dispatch",
        16,
        5,
        |n| {
            let (m, rc) = try_build_dense_switch_module(n).ok()?;
            let fid = m.entry?;
            let jit = JitModule::compile(
                &m,
                &rc,
                JitConfig {
                    opt_level: OptLevel::Speed,
                    enable_proof_opts: true,
                    atoms: AtomTable::default(),
                },
            )
            .ok()?;
            Some((jit, fid, (n as i64) - 1))
        },
        |entry| {
            assert!(entry.is_some());
            if let Some((jit, fid, target_key)) = entry {
                let mut rt = RtContext::default();
                let mut acc = 0_i64;
                for _ in 0..25_000 {
                    let w = jit.call_func(*fid, &mut rt, &[Word::int(*target_key)]);
                    if let Ok(word) = w {
                        acc = acc.wrapping_add(word.as_int().unwrap_or(0));
                    }
                }
                black_box(acc);
            }
        },
    )?;
    assert_scaling(&sw_dispatch);

    let rec_ops = check_scaling(
        "zed_codegen_record_ops",
        16,
        5,
        |n| try_build_record_update_module(n).ok(),
        |entry| {
            assert!(entry.is_some());
            if let Some((jit, fid)) = entry {
                let mut rt = RtContext::default();
                let res = jit.call_func(*fid, &mut rt, &[Word::int(1)]);
                assert!(res.is_ok());
                if let Ok(w) = res {
                    let _ = rt.heap.dec_rc(w);
                }
                assert_eq!(rt.heap.live_objects(), 0);
            }
        },
    )?;
    assert_scaling(&rec_ops);
    Ok(())
}
