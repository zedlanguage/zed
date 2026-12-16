//! Hardware-PMU `1x -> 8x` scaling verification for `zed_verify::verify_hoist_cert`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, HoistCert, HoistStepCert, HoistStepKind, compute_hoist_cert_digest, verify_hoist_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirError, ZirModule, ZirType, alpha_hash_module, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct CertScaleFixture {
    before: ZirModule,
    after: ZirModule,
    cert: HoistCert,
    interner: Interner,
}

fn try_build_cert_scale_fixture(inv_nodes: usize) -> Result<CertScaleFixture, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (fid, r_fn, fp) = b.begin_function(
        interner.intern("hoist_cert_scale"),
        &[pi.clone(), pi.clone()],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r_fn, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (r_theta, tp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi])?;
    let (_, tc1) = b.emit_const(r_theta, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, tc0) = b.emit_const(r_theta, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;

    let mut hoisted_ids: Vec<(NodeId, usize, Vec<ValueId>)> = Vec::with_capacity(inv_nodes);
    let mut prev = tp[2];
    for idx in 0..inv_nodes {
        let (nid, v) = b.emit_prim(r_theta, PrimOp::Add, &[prev, tp[2]], fi.clone(), sp)?;
        let (remapped, rcnt) = if idx == 0 {
            (vec![fp[1], fp[1]], 2usize)
        } else {
            (vec![prev, fp[1]], 1usize)
        };
        hoisted_ids.push((nid, rcnt, remapped));
        prev = v;
    }
    let (_, v_acc) = b.emit_prim(r_theta, PrimOp::Add, &[tp[1], prev], fi.clone(), sp)?;
    let (_, v_i) = b.emit_prim(r_theta, PrimOp::Sub, &[tp[0], tc1], fi.clone(), sp)?;
    let (_, v_cond) = b.emit_prim(r_theta, PrimOp::Gt, &[v_i, tc0], fb, sp)?;
    b.set_region_results(r_theta, &[v_cond, v_i, v_acc, tp[2]])?;
    let (n_theta, t_outs) = b.emit_theta(
        r_fn,
        r_theta,
        &[fp[0], c0, fp[1]],
        &[fi.clone(), fi.clone(), fi],
        sp,
    )?;
    b.set_region_results(r_fn, &[t_outs[1]])?;
    let before = b.finish();
    validate_module(&before)?;

    let (after, steps) = build_hoisted_after(&before, r_fn, r_theta, n_theta, &hoisted_ids)?;
    let before_hash = alpha_hash_module(&before, &interner)?;
    let after_hash = alpha_hash_module(&after, &interner)?;
    let cert_digest = compute_hoist_cert_digest(before_hash, after_hash, &steps, &[], &[]);
    let cert = HoistCert {
        before_hash,
        after_hash,
        steps,
        known_non_zero_trip_loops: Vec::new(),
        discharged_fallible_nodes: Vec::new(),
        cert_digest,
    };
    Ok(CertScaleFixture {
        before,
        after,
        cert,
        interner,
    })
}

fn build_hoisted_after(
    before: &ZirModule,
    r_fn: RegionId,
    r_theta: RegionId,
    n_theta: NodeId,
    hoisted: &[(NodeId, usize, Vec<ValueId>)],
) -> Result<(ZirModule, Vec<HoistStepCert>), ZirError> {
    let mut after = before.clone();
    let mut removed = vec![false; after.nodes.len()];
    let mut steps = Vec::with_capacity(hoisted.len());
    for (nid, rcnt, ins) in hoisted {
        let start = after.value_pool.len() as u32;
        let len = ins.len() as u32;
        after.value_pool.extend_from_slice(ins);
        let outs: Vec<ValueId> = after.node_outputs(*nid).unwrap_or(&[]).to_vec();
        if let Some(n) = after.nodes.get_mut(*nid) {
            n.region = r_fn;
            n.inputs = IdSpan::new(start, len);
        }
        for v in outs {
            if let Some(d) = after.values.get_mut(v) {
                d.region = r_fn;
            }
        }
        removed[nid.0 as usize] = true;
        steps.push(HoistStepCert {
            node: *nid,
            from_region: r_theta,
            to_region: r_fn,
            from_depth: 1,
            to_depth: 0,
            kind: HoistStepKind::LoopInvariant {
                target_depth: 0,
                lazy_guarded: false,
            },
            remapped_inputs: *rcnt,
        });
    }
    if let Some(r) = after.regions.get_mut(r_theta) {
        r.nodes.retain(|n| !removed[n.0 as usize]);
    }
    if let Some(r) = after.regions.get_mut(r_fn) {
        let mut next = Vec::with_capacity(r.nodes.len() + hoisted.len());
        for &n in &r.nodes {
            if n == n_theta {
                for (hn, _, _) in hoisted {
                    next.push(*hn);
                }
            }
            next.push(n);
        }
        r.nodes = next;
    }
    validate_module(&after)?;
    Ok((after, steps))
}

fn log_and_assert_linear(rep: &ScalingReport, bytes: BytesExpectation) -> BenchRes {
    eprintln!(
        "[bench] {}: {:?} work={:.2}x bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO && !rep.above_preferred,
        "{} work {:.2}x > preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn wave_o30_hoist_cert_verify_linear_64_to_512() -> BenchRes {
    let mut build_ok = true;
    let rep = check_scaling(
        "wave_o30_hoist_cert_verify_64_to_512",
        64,
        5,
        |n| match try_build_cert_scale_fixture(n) {
            Ok(fx) => Some(fx),
            Err(_) => {
                build_ok = false;
                None
            }
        },
        |fx_opt| {
            if let Some(fx) = fx_opt {
                let res = verify_hoist_cert(&fx.before, &fx.after, &fx.cert, &fx.interner);
                assert!(res.is_ok(), "verify_hoist_cert failed in bench: {res:?}");
                if let Ok(ref rep) = res {
                    assert_eq!(rep.grade, Grade::Proved);
                }
                black_box(res.map(|r| r.steps_verified))
            } else {
                Err(zed_verify::HoistCheckError::CertDigestMismatch)
            }
        },
    )?;
    assert!(build_ok, "hoist cert fixture build failed");
    log_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn wave_o30_hoist_cert_scaling_negative_controls_fail_as_expected() -> BenchRes {
    let quad = check_scaling(
        "wave_o30_hoist_cert_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * 31 + j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "wave_o30_hoist_cert_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u32> = (0..n as u32).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        alloc_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
