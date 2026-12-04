//! Hardware-PMU `1x -> 8x` scaling of the `verify_fusion_cert` uninvolved-function
//! audit when every uninvolved function is α-equal but reordered (`F = 128 -> 1024`).
//!
//! A reordered function fails lock-step isomorphism and falls back to α-hash
//! comparison; that fallback must hash each module once (`alpha_hash_funcs`),
//! not once per function (`O(F (V + E))`). Includes a quadratic per-function
//! negative control (`WorkLimitExceeded`) and a tampering control.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionAuditReport, FusionCert, RewriteStep,
    StepJustification, VerifyCert, verify_fusion_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType, alpha_hash_func, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct Fixture {
    before: ZirModule,
    after: ZirModule,
    cert: VerifyCert,
    interner: Interner,
}

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn emit_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[ct, ni, na])?;
    let (_, t) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[t[1]])?;
    let (gn, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, g[0]))
}

fn emit_fused_two_sum(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
) -> Result<(NodeId, ValueId, ValueId), Box<dyn Error>> {
    let (_, init1) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, init2) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init1, init2])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck1) = b.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, y1) = b.emit_prim(tb, PrimOp::Mul, &[x, ck1], f_int(), sp())?;
    let (_, na1) = b.emit_prim(tb, PrimOp::Add, &[tp[1], y1], f_int(), sp())?;
    let (_, ck2) = b.emit_const(tb, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, y2) = b.emit_prim(tb, PrimOp::Mul, &[x, ck2], f_int(), sp())?;
    let (_, na2) = b.emit_prim(tb, PrimOp::Add, &[tp[2], y2], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[ct, ni, na1, na2])?;
    let (tn, t) = b.emit_theta(
        lb,
        tb,
        &[z, init1, init2],
        &[f_int(), f_int(), f_int()],
        sp(),
    )?;
    b.set_region_results(lb, &[t[1], t[2]])?;
    let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int(), f_int()], sp())?;
    Ok((tn, g[0], g[1]))
}

/// Emits `h_i(p) = (p + (i + 1)) + c`; `swap` emits the two independent constants
/// in the opposite order (α-equal, not lock-step isomorphic).
fn emit_helpers(
    b: &mut ModuleBuilder,
    syms: &[zed_intern::SymId],
    swap: bool,
    c: i64,
) -> Result<(), Box<dyn Error>> {
    for (idx, &sym) in syms.iter().enumerate() {
        let (_, rid, ps) = b.begin_function(sym, &[ParamSpec::new(f_int())], false, sp())?;
        let v1 = ConstVal::Int(Int::from((idx + 1) as i64));
        let v2 = ConstVal::Int(Int::from(c));
        let (c1, c2) = if swap {
            let (_, c2) = b.emit_const(rid, v2, f_int(), sp())?;
            let (_, c1) = b.emit_const(rid, v1, f_int(), sp())?;
            (c1, c2)
        } else {
            let (_, c1) = b.emit_const(rid, v1, f_int(), sp())?;
            let (_, c2) = b.emit_const(rid, v2, f_int(), sp())?;
            (c1, c2)
        };
        let (_, s1) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c1], f_int(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::Add, &[s1, c2], f_int(), sp())?;
        b.set_region_results(rid, &[s2])?;
    }
    Ok(())
}

/// Horizontal fusion of two sum loops plus `f_count` uninvolved helpers; `after`
/// helpers are reordered when `swap` and use constant `after_c` (`7` = unchanged).
fn build_fixture(f_count: usize, swap: bool, after_c: i64) -> Result<Fixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("fuse_entry");
    let syms: Vec<_> = (0..f_count)
        .map(|i| interner.intern(&format!("h_{i}")))
        .collect();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b.set_entry(fid);
    let (g1, s1) = emit_sum_loop(&mut b, root, ps[0], 3)?;
    let (g2, s2) = emit_sum_loop(&mut b, root, ps[0], 5)?;
    let (_, p1) = b.emit_prim(root, PrimOp::Add, &[s1, s2], f_int(), sp())?;
    b.set_region_results(root, &[p1])?;
    emit_helpers(&mut b, &syms, false, 7)?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (af, ar, aps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    a.set_entry(af);
    let (fused, fs1, fs2) = emit_fused_two_sum(&mut a, ar, aps[0])?;
    let (_, q1) = a.emit_prim(ar, PrimOp::Add, &[fs1, fs2], f_int(), sp())?;
    a.set_region_results(ar, &[q1])?;
    emit_helpers(&mut a, &syms, swap, after_c)?;
    let after = a.finish();

    let (hb, ha) = (
        alpha_hash_module(&before, &interner)?,
        alpha_hash_module(&after, &interner)?,
    );
    let mut matched = vec![g1.0, g2.0];
    matched.sort_unstable();
    let step = RewriteStep {
        before: hb,
        after: ha,
        matched,
        justification: StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Merger,
            producers: vec![g1.0],
            consumers: vec![g2.0],
            fused: fused.0,
        }),
    };
    Ok(Fixture {
        before,
        after,
        cert: VerifyCert {
            initial: hb,
            final_addr: ha,
            steps: vec![step],
        },
        interner,
    })
}

fn verify(fx: &Fixture) -> Result<Vec<FusionAuditReport>, FuseCheckError> {
    verify_fusion_cert(
        &fx.before,
        &fx.after,
        &fx.cert,
        &fx.interner,
        &FuseCheckContext::strict(),
    )
}

fn must_ok<T, E: std::fmt::Display>(res: Result<T, E>, ctx: &str) -> T {
    match res {
        Ok(v) => v,
        Err(err) => {
            assert!(err.to_string().is_empty(), "{ctx}: {err}");
            unreachable!()
        }
    }
}

fn scaling(swap: bool) -> Result<ScalingReport, BenchError> {
    check_scaling(
        if swap {
            "fuse_uninvolved_reordered_128_to_1024"
        } else {
            "fuse_uninvolved_identical_128_to_1024"
        },
        128,
        3,
        move |n| must_ok(build_fixture(n, swap, 7), "fixture build"),
        |fx| {
            let r = verify(fx);
            assert!(r.is_ok(), "verify_fusion_cert failed: {r:?}");
            black_box(r)
        },
    )
}

fn assert_linear(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    Ok(())
}

#[test]
fn fuse_uninvolved_reordered_funcs_scale_linearly() -> BenchRes {
    assert_linear(&scaling(false)?)?;
    assert_linear(&scaling(true)?)?;
    Ok(())
}

#[test]
fn quadratic_per_func_alpha_hash_negative_control() -> BenchRes {
    // Reproduces the pre-fix O(F (V + E)) loop calling `alpha_hash_func` per
    // uninvolved function and proves the PMU harness rejects it (`WorkLimitExceeded`).
    let res = check_scaling(
        "neg_ctrl_per_func_alpha_hash_16_to_128",
        16,
        3,
        |n| must_ok(build_fixture(n, true, 7), "fixture build"),
        |fx| {
            let mut matched = 0usize;
            for (fid, _) in fx.before.funcs.iter_enumerated().skip(1) {
                let db = must_ok(
                    alpha_hash_func(&fx.before, fid, &fx.interner),
                    "hash before",
                );
                let da = must_ok(alpha_hash_func(&fx.after, fid, &fx.interner), "hash after");
                if db == da {
                    matched += 1;
                }
            }
            black_box(matched)
        },
    );
    println!("neg_ctrl_per_func_alpha_hash_16_to_128: {res:?}");
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic per-function alpha_hash_func loop must be rejected, got {res:?}"
    );
    Ok(())
}

#[test]
fn fuse_uninvolved_reordered_tampering_still_rejected() -> BenchRes {
    // Reordered and unchanged: accepted through the α-hash fallback.
    verify(&build_fixture(8, true, 7)?)?;
    // Reordered and changed constant (`7 -> 8`): rejected.
    let res = verify(&build_fixture(8, true, 8)?);
    assert!(
        matches!(res, Err(FuseCheckError::UninvolvedTampering { .. })),
        "got {res:?}"
    );
    Ok(())
}
