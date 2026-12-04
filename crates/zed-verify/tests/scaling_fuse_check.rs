#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed-verify::fuse_check`:
//! 1. Vertical multi-pipeline fusion audit (`O(V + E)`).
//! 2. Horizontal multi-consumer cluster fusion audit (`O(V + E)`).
//! 3. Explicit quadratic negative control proving the PMU scaling check fails on `O(n^2)`.

use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FusionCert, RewriteStep, StepJustification, VerifyCert,
    verify_fusion_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, KeyPath, KeyStep, LineageTransform, ModuleBuilder, NodeId,
    OriginDescriptor, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ValueKeyPath, ZirModule,
    ZirType, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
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

struct ScaleInput {
    before: ZirModule,
    after: ZirModule,
    cert: VerifyCert,
    interner: Interner,
}

fn emit_map(b: &mut ModuleBuilder, rid: RegionId, src: ValueId, k: i64) -> (NodeId, ValueId) {
    let (_, len) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, z) = b
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, has) = b
        .emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, init) = b
        .emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (eb, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable_err());
    let _ = b.set_region_results(eb, &[init]);
    let (lb, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable_err());
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )
        .unwrap_or_else(|_| unreachable_err());
    let (_, x) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, ck) = b
        .emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, y) = b
        .emit_prim(tb, PrimOp::Add, &[x, ck], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, pu) = b
        .emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, cont) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let _ = b.set_region_results(tb, &[cont, ni, pu]);
    let (_, touts) = b
        .emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())
        .unwrap_or_else(|_| unreachable_err());
    let _ = b.set_region_results(lb, &[touts[1]]);
    let (gn, gouts) = b
        .emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())
        .unwrap_or_else(|_| unreachable_err());
    (gn, gouts[0])
}

fn emit_sum(b: &mut ModuleBuilder, rid: RegionId, src: ValueId) -> (NodeId, ValueId) {
    let (_, len) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, z) = b
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, has) = b
        .emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, init) = b
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (eb, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable_err());
    let _ = b.set_region_results(eb, &[init]);
    let (lb, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable_err());
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )
        .unwrap_or_else(|_| unreachable_err());
    let (_, x) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, na) = b
        .emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, cont) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let _ = b.set_region_results(tb, &[cont, ni, na]);
    let (_, touts) = b
        .emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())
        .unwrap_or_else(|_| unreachable_err());
    let _ = b.set_region_results(lb, &[touts[1]]);
    let (gn, gouts) = b
        .emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())
        .unwrap_or_else(|_| unreachable_err());
    (gn, gouts[0])
}

fn emit_fused_map_sum(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> (NodeId, ValueId) {
    let (_, init) = b
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, len) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, z) = b
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, has) = b
        .emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (eb, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable_err());
    let _ = b.set_region_results(eb, &[init]);
    let (lb, _) = b
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable_err());
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )
        .unwrap_or_else(|_| unreachable_err());
    let (_, x) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, ck) = b
        .emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, y) = b
        .emit_prim(tb, PrimOp::Add, &[x, ck], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, na) = b
        .emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, cont) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let _ = b.set_region_results(tb, &[cont, ni, na]);
    let (tn, touts) = b
        .emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())
        .unwrap_or_else(|_| unreachable_err());
    let _ = b.set_region_results(lb, &[touts[1]]);
    let (_, gouts) = b
        .emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())
        .unwrap_or_else(|_| unreachable_err());
    (tn, gouts[0])
}

fn unreachable_err<T>() -> T {
    std::process::abort()
}

fn build_vertical_scale(n: usize) -> ScaleInput {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())
        .unwrap_or_else(|_| unreachable_err());
    b.set_entry(fid);
    let mut producers = Vec::with_capacity(n);
    let mut consumers = Vec::with_capacity(n);
    let mut acc = b
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err())
        .1;
    for i in 0..n {
        let (p, mid) = emit_map(&mut b, rid, ps[0], (i as i64) + 1);
        let (c, s) = emit_sum(&mut b, rid, mid);
        producers.push(p.0);
        consumers.push(c.0);
        acc = b
            .emit_prim(rid, PrimOp::Add, &[acc, s], f_int(), sp())
            .unwrap_or_else(|_| unreachable_err())
            .1;
    }
    let _ = b.set_region_results(rid, &[acc]);
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (fid, rid, ps) = a
        .begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())
        .unwrap_or_else(|_| unreachable_err());
    a.set_entry(fid);
    let mut acc = a
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err())
        .1;
    let mut primary_fused = 0u32;
    for i in 0..n {
        let (tn, s) = emit_fused_map_sum(&mut a, rid, ps[0], (i as i64) + 1);
        if i == 0 {
            primary_fused = tn.0;
        }
        acc = a
            .emit_prim(rid, PrimOp::Add, &[acc, s], f_int(), sp())
            .unwrap_or_else(|_| unreachable_err())
            .1;
    }
    let _ = a.set_region_results(rid, &[acc]);
    let after = a.finish();

    let mut matched = producers.clone();
    matched.extend_from_slice(&consumers);
    matched.sort_unstable();
    let bh = alpha_hash_module(&before, &interner).unwrap_or_else(|_| unreachable_err());
    let ah = alpha_hash_module(&after, &interner).unwrap_or_else(|_| unreachable_err());
    let cert = VerifyCert {
        initial: bh,
        final_addr: ah,
        steps: vec![RewriteStep {
            before: bh,
            after: ah,
            matched,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers,
                consumers,
                fused: primary_fused,
            }),
        }],
    };
    ScaleInput {
        before,
        after,
        cert,
        interner,
    }
}

fn build_horizontal_scale(n: usize) -> ScaleInput {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())
        .unwrap_or_else(|_| unreachable_err());
    b.set_entry(fid);
    let mut producers = Vec::with_capacity(1);
    let mut consumers = Vec::with_capacity(n);
    let mut sums = Vec::with_capacity(n + 1);
    for i in 0..=n {
        let (g, s) = emit_sum(&mut b, rid, ps[0]);
        if i == 0 {
            producers.push(g.0);
        } else {
            consumers.push(g.0);
        }
        sums.push(s);
    }
    let mut acc = sums[0];
    for &s in &sums[1..] {
        acc = b
            .emit_prim(rid, PrimOp::Add, &[acc, s], f_int(), sp())
            .unwrap_or_else(|_| unreachable_err())
            .1;
    }
    let _ = b.set_region_results(rid, &[acc]);
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (fid, rid, ps) = a
        .begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())
        .unwrap_or_else(|_| unreachable_err());
    a.set_entry(fid);
    let count = n + 1;
    let mut inits = Vec::with_capacity(count);
    let mut t_specs = Vec::with_capacity(count + 1);
    let mut t_facts = Vec::with_capacity(count + 1);
    let mut g_facts = Vec::with_capacity(count);
    t_specs.push(ParamSpec::new(f_int()));
    t_facts.push(f_int());
    for _ in 0..count {
        let (_, init) = a
            .emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())
            .unwrap_or_else(|_| unreachable_err());
        inits.push(init);
        t_specs.push(ParamSpec::new(f_int()));
        t_facts.push(f_int());
        g_facts.push(f_int());
    }
    let (_, len) = a
        .emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, z) = a
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, has) = a
        .emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (eb, _) = a
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable_err());
    let _ = a.set_region_results(eb, &inits);
    let (lb, _) = a
        .create_region(RegionKind::GammaBranch, &[])
        .unwrap_or_else(|_| unreachable_err());
    let (tb, tp) = a
        .create_region(RegionKind::ThetaBody, &t_specs)
        .unwrap_or_else(|_| unreachable_err());
    let (_, x) = a
        .emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let mut nexts = Vec::with_capacity(count);
    for &ap in &tp[1..] {
        let (_, na) = a
            .emit_prim(tb, PrimOp::Add, &[ap, x], f_int(), sp())
            .unwrap_or_else(|_| unreachable_err());
        nexts.push(na);
    }
    let (_, one) = a
        .emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, ni) = a
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let (_, cont) = a
        .emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())
        .unwrap_or_else(|_| unreachable_err());
    let mut t_res = Vec::with_capacity(count + 2);
    t_res.extend([cont, ni]);
    t_res.extend(nexts);
    let _ = a.set_region_results(tb, &t_res);
    let mut t_in = Vec::with_capacity(count + 1);
    t_in.push(z);
    t_in.extend_from_slice(&inits);
    let (tn, touts) = a
        .emit_theta(lb, tb, &t_in, &t_facts, sp())
        .unwrap_or_else(|_| unreachable_err());
    let _ = a.set_region_results(lb, &touts[1..]);
    let (_, gouts) = a
        .emit_gamma(rid, has, &[], &[eb, lb], &g_facts, sp())
        .unwrap_or_else(|_| unreachable_err());
    let mut acc = gouts[0];
    for &s in &gouts[1..] {
        acc = a
            .emit_prim(rid, PrimOp::Add, &[acc, s], f_int(), sp())
            .unwrap_or_else(|_| unreachable_err())
            .1;
    }
    let _ = a.set_region_results(rid, &[acc]);
    let after = a.finish();

    let mut matched = producers.clone();
    matched.extend_from_slice(&consumers);
    matched.sort_unstable();
    let bh = alpha_hash_module(&before, &interner).unwrap_or_else(|_| unreachable_err());
    let ah = alpha_hash_module(&after, &interner).unwrap_or_else(|_| unreachable_err());
    let cert = VerifyCert {
        initial: bh,
        final_addr: ah,
        steps: vec![RewriteStep {
            before: bh,
            after: ah,
            matched,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers,
                consumers,
                fused: tn.0,
            }),
        }],
    };
    ScaleInput {
        before,
        after,
        cert,
        interner,
    }
}

fn assert_linear(report: &ScalingReport) {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({:?} -> {:?}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must observe heap allocations",
        report.name,
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {:.2}x exceeded {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

fn build_uninvolved_keypaths_scale(n: usize) -> ScaleInput {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let helper_syms: Vec<_> = (0..n).map(|i| interner.intern(&format!("u_{i}"))).collect();

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())
        .unwrap_or_else(|_| unreachable_err());
    b.set_entry(fid);
    let (p1, mid) = emit_map(&mut b, rid, ps[0], 1);
    let (c1, s1) = emit_sum(&mut b, rid, mid);
    b.set_region_results(rid, &[s1])
        .unwrap_or_else(|_| unreachable_err());
    let mut b_kps = Vec::with_capacity(n);
    for &hsym in &helper_syms {
        let (_, ur, ups) = b
            .begin_function(hsym, &[ParamSpec::new(f_int())], false, sp())
            .unwrap_or_else(|_| unreachable_err());
        let (_, uz) = b
            .emit_const(ur, ConstVal::Int(Int::zero()), f_int(), sp())
            .unwrap_or_else(|_| unreachable_err());
        let (_, us) = b
            .emit_prim(ur, PrimOp::Add, &[ups[0], uz], f_int(), sp())
            .unwrap_or_else(|_| unreachable_err());
        b.set_region_results(ur, &[us])
            .unwrap_or_else(|_| unreachable_err());
        b_kps.push((us, ups[0], uz));
    }
    let mut before = b.finish();
    for (us, up0, uz) in b_kps {
        before.keypaths.push(ValueKeyPath::derived(
            us,
            up0,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::DynamicKey(uz)]),
            OriginDescriptor::synthetic(),
        ));
    }

    let mut a = ModuleBuilder::new();
    let (fid, rid, ps) = a
        .begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())
        .unwrap_or_else(|_| unreachable_err());
    a.set_entry(fid);
    let (fused_tn, s1) = emit_fused_map_sum(&mut a, rid, ps[0], 1);
    a.set_region_results(rid, &[s1])
        .unwrap_or_else(|_| unreachable_err());
    let mut a_kps = Vec::with_capacity(n);
    for &hsym in &helper_syms {
        let (_, ur, ups) = a
            .begin_function(hsym, &[ParamSpec::new(f_int())], false, sp())
            .unwrap_or_else(|_| unreachable_err());
        let (_, uz) = a
            .emit_const(ur, ConstVal::Int(Int::zero()), f_int(), sp())
            .unwrap_or_else(|_| unreachable_err());
        let (_, us) = a
            .emit_prim(ur, PrimOp::Add, &[ups[0], uz], f_int(), sp())
            .unwrap_or_else(|_| unreachable_err());
        a.set_region_results(ur, &[us])
            .unwrap_or_else(|_| unreachable_err());
        a_kps.push((us, ups[0], uz));
    }
    let mut after = a.finish();
    for (us, up0, uz) in a_kps {
        after.keypaths.push(ValueKeyPath::derived(
            us,
            up0,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::DynamicKey(uz)]),
            OriginDescriptor::synthetic(),
        ));
    }

    let b_hash = alpha_hash_module(&before, &interner).unwrap_or_else(|_| unreachable_err());
    let a_hash = alpha_hash_module(&after, &interner).unwrap_or_else(|_| unreachable_err());
    let mut matched = vec![p1.0, c1.0];
    matched.sort_unstable();
    let cert = VerifyCert {
        initial: b_hash,
        final_addr: a_hash,
        steps: vec![RewriteStep {
            before: b_hash,
            after: a_hash,
            matched,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: vec![p1.0],
                consumers: vec![c1.0],
                fused: fused_tn.0,
            }),
        }],
    };
    ScaleInput {
        before,
        after,
        cert,
        interner,
    }
}

#[test]
fn fuse_check_pmu_linear_scaling_and_quadratic_negative_control()
-> Result<(), Box<dyn std::error::Error>> {
    let ctx = FuseCheckContext::strict();
    let vert = check_scaling(
        "fuse_check_vertical_pipelines_1x_8x",
        16,
        3,
        build_vertical_scale,
        |inp| {
            let res = verify_fusion_cert(&inp.before, &inp.after, &inp.cert, &inp.interner, &ctx);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_linear(&vert);

    let horiz = check_scaling(
        "fuse_check_horizontal_cluster_1x_8x",
        16,
        3,
        build_horizontal_scale,
        |inp| {
            let res = verify_fusion_cert(&inp.before, &inp.after, &inp.cert, &inp.interner, &ctx);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_linear(&horiz);

    let uninv_kp = check_scaling(
        "fuse_check_uninvolved_keypaths_1x_8x",
        32,
        3,
        build_uninvolved_keypaths_scale,
        |inp| {
            let res = verify_fusion_cert(&inp.before, &inp.after, &inp.cert, &inp.interner, &ctx);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_linear(&uninv_kp);

    // Explicit quadratic negative control proving the PMU scaling check catches O(n^2) blowups!
    let quad = check_scaling(
        "fuse_check_quadratic_negative_control",
        200,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad.is_err(),
        "quadratic negative control must be rejected by PMU scaling check"
    );
    Ok(())
}
