//! Core-0 Hardware-PMU (`RetiredInstructions`) & heap-allocation `1x -> 8x`
//! scaling benchmarks for UMP-3A (`sroa_interproc_aggregates`,
//! `verify_interproc_sroa_cert`, `compute_interproc_sroa_cert_digest`, and
//! zero-allocation post-SROA JIT execution), plus fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{InterprocSroaConfig, sroa_interproc_aggregates};
use zed_rt::RtContext;
use zed_span::Span;
use zed_verify::{
    InterprocSroaEntry, InterprocSroaEntryKind, SroaAggShape, compute_interproc_sroa_cert_digest,
    verify_interproc_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, plan_module_rc, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_MAX_WORK: f64 = 1.5;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_atom(sym: zed_intern::SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(sym)))
}
fn f_rec(fields: &[(zed_intern::SymId, ZirType)]) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(fields.to_vec()))
}

fn assert_scaling(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
    max_work: f64,
) -> BenchRes {
    eprintln!(
        "[ump_interproc_sroa_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

/// Builds a module with `n` private record-taking helper functions called from `main`.
fn build_n_sroa_funcs(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let sx = interner.intern("x");
    let sy = interner.intern("y");
    let rec_fact = f_rec(&[(sx, ZirType::Int), (sy, ZirType::Int)]);
    let mut b = ModuleBuilder::new();
    let mut fids = Vec::with_capacity(n);

    for i in 0..n {
        let fname = interner.intern(&format!("helper_{i}"));
        let Ok((r, p)) = b.create_region(RegionKind::Function, &[ParamSpec::new(rec_fact.clone())])
        else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, vx)) = b.emit_prim(r, PrimOp::RecordGet(sx), &[p[0]], f_int(), sp()) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, vy)) = b.emit_prim(r, PrimOp::RecordGet(sy), &[p[0]], f_int(), sp()) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, sum)) = b.emit_prim(r, PrimOp::Add, &[vx, vy], f_int(), sp()) else {
            return (ZirModule::new(), interner);
        };
        let _ = b.set_region_results(r, &[sum]);
        if let Ok(fid) = b.add_function(fname, r, false, sp()) {
            fids.push(fid);
        }
    }

    let f_main = interner.intern("main");
    let Ok((mr, _)) = b.create_region(RegionKind::Function, &[]) else {
        return (ZirModule::new(), interner);
    };
    let Ok((_, kx)) = b.emit_const(mr, ConstVal::Atom(sx), f_atom(sx), sp()) else {
        return (ZirModule::new(), interner);
    };
    let Ok((_, ky)) = b.emit_const(mr, ConstVal::Atom(sy), f_atom(sy), sp()) else {
        return (ZirModule::new(), interner);
    };
    let Ok((_, mut acc)) = b.emit_const(mr, ConstVal::Int(Int::from(0_i64)), f_int(), sp()) else {
        return (ZirModule::new(), interner);
    };
    for (i, &fid) in fids.iter().enumerate() {
        let ci = i64::try_from(i).unwrap_or(0);
        let Ok((_, v1)) = b.emit_const(mr, ConstVal::Int(Int::from(ci)), f_int(), sp()) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, rec)) = b.emit_prim(
            mr,
            PrimOp::RecordMake,
            &[kx, acc, ky, v1],
            rec_fact.clone(),
            sp(),
        ) else {
            return (ZirModule::new(), interner);
        };
        let Ok((_, out)) = b.emit_node(
            mr,
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            },
            &[rec],
            &[f_int()],
            sp(),
        ) else {
            return (ZirModule::new(), interner);
        };
        acc = out[0];
    }
    let _ = b.set_region_results(mr, &[acc]);
    if let Ok(main_id) = b.add_function(f_main, mr, true, sp()) {
        b.set_entry(main_id);
    }
    (b.finish(), interner)
}

#[test]
fn pmu_linear_sroa_and_verify_8_to_64_funcs() -> BenchRes {
    let cfg = InterprocSroaConfig::release();
    let rep = check_scaling_fresh(
        "sroa_interproc_aggregates+verify_cert_8_to_64",
        8,
        3,
        build_n_sroa_funcs,
        |(mut module, interner)| {
            let before = module.clone();
            let res = sroa_interproc_aggregates(&mut module, &interner, &cfg);
            assert!(res.is_ok());
            if let Ok(r) = &res
                && let Some(cert) = &r.cert
            {
                let audit = verify_interproc_sroa_cert(&before, &module, &interner, cert);
                assert!(audit.is_ok());
                let _ = black_box(audit);
            }
            black_box((res, module, before))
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
fn pmu_o1_cert_digest_zero_alloc() -> BenchRes {
    let mut interner = Interner::new();
    let sx = interner.intern("x");
    let sy = interner.intern("y");
    let before_d = Digest::from_bytes([0x11; 32]);
    let after_d = Digest::from_bytes([0x22; 32]);
    let entries = vec![
        InterprocSroaEntry {
            func: FuncId(0),
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: SroaAggShape::Record(vec![sx, sy]),
            },
        },
        InterprocSroaEntry {
            func: FuncId(1),
            kind: InterprocSroaEntryKind::Return {
                result_index: 0,
                shape: SroaAggShape::Tuple(2),
            },
        },
    ];
    let rep = check_scaling(
        "compute_interproc_sroa_cert_digest_o1",
        8,
        5,
        |_n| (),
        |()| {
            let d = compute_interproc_sroa_cert_digest(before_d, after_d, &entries, &interner);
            black_box(d)
        },
    )?;
    assert_scaling(
        &rep,
        BytesExpectation::ExpectZero,
        WorkExpectation::Sublinear {
            max_ratio: O1_MAX_WORK,
        },
        O1_MAX_WORK,
    )
}

#[test]
fn pmu_jit_scalarized_hot_loop_zero_heap_alloc() -> BenchRes {
    let (mut module, mut interner) = build_n_sroa_funcs(4);
    let res = sroa_interproc_aggregates(&mut module, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res.stats.params_scalarized, 4);
    validate_module(&module)?;
    let rc = plan_module_rc(&module)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let entry = module.entry.ok_or("missing entry")?;
    let mut ctx = RtContext::default();
    let warm = jit.call_func_owned(entry, &mut ctx, &[])?;
    ctx.heap.release(warm)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let allocs_before = ctx.heap.stats().total_allocs;
    let rep = check_scaling(
        "jit_post_sroa_hot_loop_0B_64_to_512",
        64,
        3,
        |n| n,
        |&iters| {
            let mut count = 0_usize;
            for _ in 0..iters {
                if let Ok(out) = jit.call_func_owned(entry, &mut ctx, &[]) {
                    count = count.wrapping_add(1);
                    let _ = black_box(&out);
                    let _ = ctx.heap.release(out);
                }
            }
            black_box(count)
        },
    )?;
    assert_eq!(
        ctx.heap.stats().total_allocs,
        allocs_before,
        "post-SROA JIT hot loop must perform 0 RtHeap allocations"
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_scaling(
        &rep,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )
}

#[test]
fn pmu_fail_closed_quadratic_and_unexpected_alloc_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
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
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[ump_interproc_sroa_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let rep_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![black_box(1_u8); n];
            black_box(v)
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    eprintln!("[ump_interproc_sroa_pmu] neg_ctrl_unexpected_alloc: rejected UnexpectedAllocation");
    Ok(())
}
