//! Hardware-PMU `1x -> 8x` scaling verification for `zed_verify::verify_inline_cert`
//! and `zed_verify::verify_sroa_cert`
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
    Grade, InlineCert, InlineSiteCert, SroaCert, SroaFoldedGet, SroaSiteCert, SroaSiteKind,
    SroaSlotMap, build_inline_cert, build_sroa_cert, verify_inline_cert, verify_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct InlineScaleFixture {
    before: ZirModule,
    after: ZirModule,
    cert: InlineCert,
    interner: Interner,
}

struct SroaScaleFixture {
    before: ZirModule,
    after: ZirModule,
    cert: SroaCert,
    interner: Interner,
}

fn build_inline_scale_fixture(n_sites: usize) -> Result<InlineScaleFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let f_cal = interner.intern("leaf_inc");
    let f_main = interner.intern("main");

    // Before module: 1 leaf callee (2 nodes) + caller with 6*n_sites padding ops + n_sites direct calls.
    // Total before nodes = 2 + 1 + 6*n + n = 7*n + 3.
    // After replaces each call (1 node) with 2 spliced nodes -> after nodes = 8*n + 3 (~1.14x <= 1.35x).
    let mut bb = ModuleBuilder::new();
    let (cf, cr, cp) = bb.begin_function(f_cal, std::slice::from_ref(&pi), false, sp)?;
    let (_, c1) = bb.emit_const(cr, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, csum) = bb.emit_prim(cr, PrimOp::Add, &[cp[0], c1], fi.clone(), sp)?;
    bb.set_region_results(cr, &[csum])?;

    let (mf, mr, mp) = bb.begin_function(f_main, std::slice::from_ref(&pi), true, sp)?;
    bb.set_entry(mf);
    let (_, k1) = bb.emit_const(mr, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let mut cur = mp[0];
    let mut b_calls = Vec::with_capacity(n_sites);
    for _ in 0..n_sites {
        for _ in 0..6 {
            let (_, nxt) = bb.emit_prim(mr, PrimOp::Add, &[cur, k1], fi.clone(), sp)?;
            cur = nxt;
        }
        let (cnid, couts) = bb.emit_apply(
            mr,
            ApplyTarget::Direct(cf),
            &[cur],
            std::slice::from_ref(&fi),
            sp,
        )?;
        b_calls.push((cnid, cur));
        cur = couts[0];
    }
    bb.set_region_results(mr, &[cur])?;
    let before = bb.finish();
    validate_module(&before)?;

    // After module: same callee + caller with spliced 2-node bodies in place of calls.
    let mut ba = ModuleBuilder::new();
    let (_, cr2, cp2) = ba.begin_function(f_cal, std::slice::from_ref(&pi), false, sp)?;
    let (_, c1_2) = ba.emit_const(cr2, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, csum_2) = ba.emit_prim(cr2, PrimOp::Add, &[cp2[0], c1_2], fi.clone(), sp)?;
    ba.set_region_results(cr2, &[csum_2])?;

    let (mf2, mr2, mp2) = ba.begin_function(f_main, &[pi], true, sp)?;
    ba.set_entry(mf2);
    let (_, k1_2) = ba.emit_const(mr2, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let mut cur2 = mp2[0];
    let mut sites = Vec::with_capacity(n_sites);
    for &(cnid, b_arg) in &b_calls {
        for _ in 0..6 {
            let (_, nxt) = ba.emit_prim(mr2, PrimOp::Add, &[cur2, k1_2], fi.clone(), sp)?;
            cur2 = nxt;
        }
        let (sn1, sv1) = ba.emit_const(mr2, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
        let (sn2, sv2) = ba.emit_prim(mr2, PrimOp::Add, &[cur2, sv1], fi.clone(), sp)?;
        sites.push(InlineSiteCert {
            caller_func: mf,
            callee_func: cf,
            call_node: cnid,
            caller_region: mr,
            caller_cryptosafe: false,
            callee_cryptosafe: false,
            caller_fuel: None,
            callee_fuel: None,
            callee_noinline: false,
            arg_values: vec![b_arg],
            return_values: vec![sv2],
            spliced_nodes: vec![sn1, sn2],
            value_map: vec![(cp[0], cur2), (c1, sv1), (csum, sv2)],
            region_map: vec![(cr, mr2)],
            preserved_failure_atoms: Vec::new(),
        });
        cur2 = sv2;
    }
    ba.set_region_results(mr2, &[cur2])?;
    let after = ba.finish();
    validate_module(&after)?;

    let cert = build_inline_cert(&before, &after, sites, &interner)?;
    Ok(InlineScaleFixture {
        before,
        after,
        cert,
        interner,
    })
}

fn build_sroa_scale_fixture(n_sites: usize) -> Result<SroaScaleFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let f_main = interner.intern("main");
    let rec_ty = ZirType::Record(vec![(fx, ZirType::Int), (fy, ZirType::Int)]);
    let frec = EdgeFact::typed(rec_ty);
    let pi = ParamSpec::typed(None, ZirType::Int);

    // Before module: n_sites DirectRecordMake + 2 RecordGet + Add chain.
    let mut bb = ModuleBuilder::new();
    let (fid, reg, params) = bb.begin_function(f_main, &[pi.clone(), pi.clone()], true, sp)?;
    bb.set_entry(fid);
    let (_, kx) = bb.emit_const(
        reg,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, ky) = bb.emit_const(
        reg,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;
    let mut acc = params[0];
    let mut raw_sites = Vec::with_capacity(n_sites);
    for _ in 0..n_sites {
        let (mk, rec) = bb.emit_prim(
            reg,
            PrimOp::RecordMake,
            &[kx, acc, ky, params[1]],
            frec.clone(),
            sp,
        )?;
        let (gx_n, gx) = bb.emit_prim(reg, PrimOp::RecordGet(fx), &[rec], fi.clone(), sp)?;
        let (gy_n, gy) = bb.emit_prim(reg, PrimOp::RecordGet(fy), &[rec], fi.clone(), sp)?;
        let (_, nxt) = bb.emit_prim(reg, PrimOp::Add, &[gx, gy], fi.clone(), sp)?;
        raw_sites.push((mk, rec, acc, params[1], gx_n, gy_n));
        acc = nxt;
    }
    bb.set_region_results(reg, &[acc])?;
    let before = bb.finish();
    validate_module(&before)?;

    // After module: scalarized straight-line Add chain.
    let mut ba = ModuleBuilder::new();
    let (afid, areg, aparams) = ba.begin_function(f_main, &[pi.clone(), pi], true, sp)?;
    ba.set_entry(afid);
    let mut aacc = aparams[0];
    let mut sites = Vec::with_capacity(n_sites);
    for (mk, rec, ox, oy, gx_n, gy_n) in raw_sites {
        let (_, anxt) = ba.emit_prim(areg, PrimOp::Add, &[aacc, aparams[1]], fi.clone(), sp)?;
        sites.push(SroaSiteCert {
            kind: SroaSiteKind::DirectRecordMake,
            region: reg,
            source_node: mk,
            record_value: rec,
            slots: vec![
                SroaSlotMap {
                    field_sym: fx,
                    field_index: 0,
                    orig_value: ox,
                    scalar_value: aacc,
                },
                SroaSlotMap {
                    field_sym: fy,
                    field_index: 1,
                    orig_value: oy,
                    scalar_value: aparams[1],
                },
            ],
            folded_gets: vec![
                SroaFoldedGet {
                    get_node: gx_n,
                    folded_value: aacc,
                    slot_index: 0,
                },
                SroaFoldedGet {
                    get_node: gy_n,
                    folded_value: aparams[1],
                    slot_index: 1,
                },
            ],
            preserved_failure_atoms: Vec::new(),
        });
        aacc = anxt;
    }
    ba.set_region_results(areg, &[aacc])?;
    let after = ba.finish();
    validate_module(&after)?;

    let cert = build_sroa_cert(&before, &after, sites, &interner)?;
    Ok(SroaScaleFixture {
        before,
        after,
        cert,
        interner,
    })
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
fn inline_cert_verify_linear_64_to_512() -> BenchRes {
    let mut build_ok = true;
    let rep = check_scaling(
        "inline_cert_verify_64_to_512",
        64,
        5,
        |n| match build_inline_scale_fixture(n) {
            Ok(fx) => Some(fx),
            Err(_) => {
                build_ok = false;
                None
            }
        },
        |fx_opt| {
            if let Some(fx) = fx_opt {
                let res = verify_inline_cert(&fx.before, &fx.after, &fx.cert, &fx.interner);
                assert!(res.is_ok(), "verify_inline_cert failed in bench: {res:?}");
                if let Ok(ref r) = res {
                    assert_eq!(r.grade, Grade::Proved);
                }
                black_box(res.map(|r| r.sites_verified))
            } else {
                Err(zed_verify::InlineCheckError::CertDigestMismatch)
            }
        },
    )?;
    assert!(build_ok, "inline cert fixture build failed");
    log_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn sroa_cert_verify_linear_64_to_512() -> BenchRes {
    let mut build_ok = true;
    let rep = check_scaling(
        "sroa_cert_verify_64_to_512",
        64,
        5,
        |n| match build_sroa_scale_fixture(n) {
            Ok(fx) => Some(fx),
            Err(_) => {
                build_ok = false;
                None
            }
        },
        |fx_opt| {
            if let Some(fx) = fx_opt {
                let res = verify_sroa_cert(&fx.before, &fx.after, &fx.cert, &fx.interner);
                assert!(res.is_ok(), "verify_sroa_cert failed in bench: {res:?}");
                if let Ok(ref r) = res {
                    assert_eq!(r.grade, Grade::Proved);
                }
                black_box(res.map(|r| r.sites_verified))
            } else {
                Err(zed_verify::SroaCheckError::CertDigestMismatch)
            }
        },
    )?;
    assert!(build_ok, "sroa cert fixture build failed");
    log_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn inline_sroa_cert_scaling_negative_controls_fail_as_expected() -> BenchRes {
    let quad = check_scaling(
        "inline_sroa_cert_neg_quad",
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
        "inline_sroa_cert_neg_expect_zero",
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
