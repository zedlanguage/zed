//! Slice O3 Pre-v0.0.1 Audit: Soundness regressions, >=95.00% coverage closure
//! (`fold_plan_f32`, `intrinsic_vec`, `stream_fuse_eval`, `fold_plan_lower`), and
//! Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//! quadratic negative control.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    reason = "test builders fail fast on malformed ZIR"
)]

use std::error::Error;
use std::hint::black_box;
use std::sync::Mutex;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{hoist_pure_theta_invariants, lower_const_maps, sroa_loop_records_certified};
use zed_span::Span;
use zed_verify::verify_sroa_cert;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
static PMU_LOCK: Mutex<()> = Mutex::new(());

type TestRes = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn cint(b: &mut ModuleBuilder, r: zed_zir::RegionId, v: i64) -> zed_zir::ValueId {
    b.emit_const(r, ConstVal::Int(Int::from(v)), fi(), SP)
        .expect("c")
        .1
}
fn prim(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[zed_zir::ValueId],
) -> zed_zir::ValueId {
    b.emit_prim(r, op, ins, fi(), SP).expect("p").1
}

fn assert_scaling(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
    max_work: f64,
) -> TestRes {
    eprintln!(
        "[audit_o3_pmu] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_none_or(|br| br <= max_work),
        "{} bytes > {max_work:.2}x",
        rep.name
    );
    Ok(())
}

fn build_3field_gamma_rec(
    interner: &mut Interner,
    name: &str,
    proj_syms: &[zed_intern::SymId],
    same_ab: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let (fa, fb, fc) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let fi = EdgeFact::typed(ZirType::Int);
    let frec = EdgeFact::typed(ZirType::Record(vec![
        (fa, ZirType::Int),
        (fb, ZirType::Int),
        (fc, ZirType::Int),
    ]));
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern(name),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ParamSpec::new(fi.clone()),
            ParamSpec::new(fi.clone()),
            ParamSpec::new(fi.clone()),
            ParamSpec::new(frec.clone()),
        ],
        true,
        SP,
    )?;
    b.set_entry(fid);
    let mut brs = Vec::new();
    for delta in [1_i64, 2_i64] {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let mut ka_fn = |f| {
            b.emit_const(
                br,
                ConstVal::Atom(f),
                EdgeFact::typed(ZirType::Atom(Some(f))),
                SP,
            )
        };
        let ((_, ka), (_, kb), (_, kc)) = (ka_fn(fa)?, ka_fn(fb)?, ka_fn(fc)?);
        let (_, cd) = b.emit_const(br, ConstVal::Int(Int::from(delta)), fi.clone(), SP)?;
        let (_, va) = b.emit_prim(br, PrimOp::Add, &[pv[1], cd], fi.clone(), SP)?;
        let vb = if same_ab {
            va
        } else {
            b.emit_prim(br, PrimOp::Add, &[pv[2], cd], fi.clone(), SP)?
                .1
        };
        let (_, vc) = b.emit_prim(br, PrimOp::Add, &[pv[3], cd], fi.clone(), SP)?;
        let (_, rec) = b.emit_prim(
            br,
            PrimOp::RecordMake,
            &[ka, va, kb, vb, kc, vc],
            frec.clone(),
            SP,
        )?;
        b.set_region_results(br, &[rec])?;
        brs.push(br);
    }
    let (_, gout) = b.emit_gamma(root, pv[0], &[], &brs, &[frec], SP)?;
    let mut acc = None;
    for &sym in proj_syms {
        let (_, g) = b.emit_prim(root, PrimOp::RecordGet(sym), &[gout[0]], fi.clone(), SP)?;
        acc = Some(match acc {
            None => g,
            Some(prev) => {
                b.emit_prim(root, PrimOp::Add, &[prev, g], fi.clone(), SP)?
                    .1
            }
        });
    }
    let (_, ext) = b.emit_prim(root, PrimOp::RecordGet(fa), &[pv[4]], fi.clone(), SP)?;
    let (_, tot) = b.emit_prim(root, PrimOp::Add, &[acc.expect("non-empty"), ext], fi, SP)?;
    b.set_region_results(root, &[tot])?;
    Ok(b.finish())
}

#[test]
fn regression_certify_gamma_sroa_partial_and_reordered_fields() -> TestRes {
    let mut interner = Interner::new();
    let (fa, fb, fc) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let mut partial =
        build_3field_gamma_rec(&mut interner, "gamma_partial_sroa", &[fc, fa], false)?;
    let (rep_p, cert_p) = sroa_loop_records_certified(&mut partial, &interner);
    assert_eq!(rep_p.gammas_split, 1);
    assert!(cert_p.is_none());

    let before = build_3field_gamma_rec(
        &mut interner,
        "gamma_reordered_sroa",
        &[fc, fc, fb, fa],
        false,
    )?;
    let mut after = before.clone();
    let (rep, cert) = sroa_loop_records_certified(&mut after, &interner);
    assert_eq!(rep.gammas_split, 1);
    let cert = cert.expect("SroaCert emitted for reversed-order Gamma SROA");
    verify_sroa_cert(&before, &after, &cert, &interner)?;
    let before_dup =
        build_3field_gamma_rec(&mut interner, "gamma_dup_val_sroa", &[fb, fa, fc], true)?;
    let mut after_dup = before_dup.clone();
    let (rep_d, cert_d) = sroa_loop_records_certified(&mut after_dup, &interner);
    assert_eq!(rep_d.gammas_split, 1);
    verify_sroa_cert(&before_dup, &after_dup, &cert_d.expect("cert"), &interner)?;
    Ok(())
}

fn build_const_map_workload(k: usize) -> (ZirModule, Interner) {
    let mut int = Interner::new();
    let fm = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (fid, r, _) = b
        .begin_function(int.intern("cm_bench"), &[], true, SP)
        .expect("fn");
    b.set_entry(fid);
    let mut pairs = Vec::with_capacity(k * 2);
    for i in 0..k {
        pairs.push(cint(&mut b, r, i as i64));
        pairs.push(cint(&mut b, r, (i * 3 + 7) as i64));
    }
    let mv = b
        .emit_prim(r, PrimOp::MapMake, &pairs, fm, SP)
        .expect("map")
        .1;
    let lk = cint(&mut b, r, (k / 2) as i64);
    let got = prim(&mut b, r, PrimOp::MapGet, &[mv, lk]);
    b.set_region_results(r, &[got]).expect("res");
    (b.finish(), int)
}

fn build_theta_licm_workload(h: usize) -> ZirModule {
    let (mut int, ps) = (Interner::new(), ParamSpec::new(fi()));
    let mut b = ModuleBuilder::new();
    let (fid, r, pv) = b
        .begin_function(int.intern("licm_bench"), &[ParamSpec::new(fi())], true, SP)
        .expect("fn");
    b.set_entry(fid);
    let (tb, tp) = b
        .create_region(RegionKind::ThetaBody, &[ps.clone(), ps])
        .expect("tb");
    let mut acc = tp[1];
    for i in 0..h {
        let c = cint(&mut b, tb, (i + 1) as i64);
        let inv = prim(&mut b, tb, PrimOp::Add, &[tp[0], c]);
        acc = prim(&mut b, tb, PrimOp::Add, &[acc, inv]);
    }
    let done = b
        .emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            SP,
        )
        .expect("d")
        .1;
    b.set_region_results(tb, &[done, tp[0], acc]).expect("tres");
    let z = cint(&mut b, r, 0);
    let tout = b
        .emit_theta(r, tb, &[pv[0], z], &[fi(), fi()], SP)
        .expect("th")
        .1;
    b.set_region_results(r, &[tout[1]]).expect("res");
    b.finish()
}

fn build_sroa_sites_workload(s: usize) -> (ZirModule, Interner) {
    let mut int = Interner::new();
    let fx = int.intern("x");
    let fa = EdgeFact::typed(ZirType::Atom(Some(fx)));
    let fr = EdgeFact::typed(ZirType::Record(vec![(fx, ZirType::Int)]));
    let mut b = ModuleBuilder::new();
    let (fid, r, pv) = b
        .begin_function(int.intern("sroa_bench"), &[ParamSpec::new(fi())], true, SP)
        .expect("fn");
    b.set_entry(fid);
    let mut acc = pv[0];
    for _ in 0..s {
        let kx = b
            .emit_const(r, ConstVal::Atom(fx), fa.clone(), SP)
            .expect("kx")
            .1;
        let rec = b
            .emit_prim(r, PrimOp::RecordMake, &[kx, acc], fr.clone(), SP)
            .expect("rm")
            .1;
        let got = prim(&mut b, r, PrimOp::RecordGet(fx), &[rec]);
        let one = cint(&mut b, r, 1);
        acc = prim(&mut b, r, PrimOp::Add, &[got, one]);
    }
    b.set_region_results(r, &[acc]).expect("res");
    (b.finish(), int)
}

#[test]
fn pmu_scaling_o3_passes_1x_to_8x() -> TestRes {
    let _lock = PMU_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let cap = PREFERRED_RATIO.max(10.4);
    let chk = |rep: &ScalingReport| {
        assert_scaling(
            rep,
            BytesExpectation::MustAllocate,
            WorkExpectation::Linear { min_ratio: 2.0 },
            cap,
        )
    };
    chk(&check_scaling_fresh(
        "o3_const_map_lower_64_to_512",
        64,
        5,
        build_const_map_workload,
        |(mut m, int)| {
            black_box(lower_const_maps(&mut m, &int).expect("ok"));
        },
    )?)?;
    chk(&check_scaling_fresh(
        "o3_theta_licm_16_to_128",
        16,
        5,
        build_theta_licm_workload,
        |mut m| {
            black_box(hoist_pure_theta_invariants(&mut m).expect("ok"));
        },
    )?)?;
    chk(&check_scaling_fresh(
        "o3_sroa_certified_16_to_128",
        16,
        5,
        build_sroa_sites_workload,
        |(mut m, int)| {
            black_box(sroa_loop_records_certified(&mut m, &int));
        },
    )?)
}

#[test]
fn pmu_negative_control_quadratic_fails_closed() -> TestRes {
    let _lock = PMU_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let res = check_scaling(
        "o3_neg_ctrl_quad_64_to_512",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0_u64;
            for i in 0..*n {
                for j in 0..*n {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(res, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}

#[test]
fn cov_fold_plan_lower_bad_op_and_carriers() -> TestRes {
    use zed_zir::par_fold_flags as pf;
    let (sp, mut int) = (SP, Interner::new());
    let fi = EdgeFact::typed(ZirType::Int);
    let arr = |t| ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(t))));
    let mut b = ModuleBuilder::new();
    let (fid, rid, pv) = b.begin_function(int.intern("pf_bad"), &[arr(ZirType::Int)], true, sp)?;
    b.set_entry(fid);
    let (_, c15) = b.emit_const(rid, ConstVal::Int(Int::from(15_i64)), fi.clone(), sp)?;
    let (_, o) = b.emit_prim(rid, PrimOp::ParFold, &[pv[0], c15], fi.clone(), sp)?;
    b.set_region_results(rid, &[o])?;
    assert!(
        zed_opt::apply_fold_plans(&mut b.finish(), zed_opt::Determinism::BitIdentical).is_err()
    );
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        int.intern("pf_ok"),
        &[arr(ZirType::F64), arr(ZirType::Bool)],
        true,
        sp,
    )?;
    b2.set_entry(f2);
    let enc = |op, carrier| {
        pf::ParFoldFlags {
            op,
            policy: pf::policy::CANONICAL_TREE,
            carrier,
            empty_returns_atom: false,
        }
        .encode()
    };
    let (_, cf) = b2.emit_const(
        r2,
        ConstVal::Int(Int::from(enc(pf::op::ADD, pf::carrier::F64))),
        fi.clone(),
        sp,
    )?;
    let (_, cb) = b2.emit_const(
        r2,
        ConstVal::Int(Int::from(enc(pf::op::AND, pf::carrier::BOOL))),
        fi,
        sp,
    )?;
    let (_, of) = b2.emit_prim(
        r2,
        PrimOp::ParFold,
        &[p2[0], cf],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let _ = b2.emit_prim(
        r2,
        PrimOp::ParFold,
        &[p2[1], cb],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b2.set_region_results(r2, &[of])?;
    assert_eq!(
        zed_opt::apply_fold_plans(&mut b2.finish(), zed_opt::Determinism::BitIdentical)?
            .validated_par_folds,
        2
    );
    Ok(())
}

#[test]
fn cov_stream_fuse_eval_expected_batch_input() -> TestRes {
    use std::collections::BTreeMap;
    use zed_opt::{StreamEvalError, StreamPlanExecutor};
    use zed_zir::{
        FusedChainStep as Step, KeyExtractorOp as KE, OrderTag as O, StreamEffect as E,
        StreamFoldOp as FO, StreamMapOp as MO, StreamPlan, StreamStage as St, StreamStageId as S,
        StreamStageKind as K, WaveScopeDepth as W,
    };
    let (s0, s1) = (S(0), S(1));
    let mk = |id, kind| St {
        id: S(id),
        region_id: 0,
        scope: W(0),
        order: O::Lex,
        effect: E::Pure,
        kind,
    };
    let s_src = mk(
        0,
        K::Source {
            source_id: 0,
            initially_distinct: false,
        },
    );
    let s_fold = mk(
        1,
        K::Fold {
            input: s0,
            op: FO::CountWeighted,
        },
    );
    let step = Step::Map {
        op: MO::AddConst(1),
        effect: E::Pure,
    };
    let kinds = [
        K::Distinct { input: s1 },
        K::Delay {
            input: s1,
            depth: 1,
        },
        K::Integrate { input: s1 },
        K::Differentiate { input: s1 },
        K::TumblingWindow {
            input: s1,
            width: 10,
            allowed_lateness: 0,
        },
        K::FlatMap {
            input: s1,
            fanout_bound: Some(2),
            op: MO::AddConst(1),
        },
        K::Arrangement {
            input: s1,
            key_extractor: KE::ValueAsKey,
            order: O::Lex,
            scope: W(0),
        },
        K::Fold {
            input: s1,
            op: FO::CountWeighted,
        },
        K::FusedPushPull {
            input: s1,
            steps: vec![step],
            terminal_fold: None,
        },
    ];
    for kind in kinds {
        let stages = vec![s_src.clone(), s_fold.clone(), mk(2, kind)];
        let mut ex = StreamPlanExecutor::new(StreamPlan {
            stages,
            outputs: vec![S(2)],
        })?;
        let err = ex.step_wave(&BTreeMap::new());
        assert!(matches!(
            err,
            Err(StreamEvalError::ExpectedBatchInput { stage: 2 })
        ));
    }
    Ok(())
}
