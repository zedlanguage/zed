#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmarks for `P01 / P0-2` and `P01 / P0-3`:
//! 1. `calls_prune`: deferred-digest replay (`Direct` call, `s = 32 -> 256`, `n = 4s`).
//! 2. `parbool_prune`: deferred-digest replay (`ParBool`, `s = 32 -> 256`, `n = 4s`).
//! 3. `replay_step_wide_matched`: `order_raw_matched` linear `O(M + V)` (`M = 512 -> 4096`).
//! 4. Negative controls: `replay_law_trace` `O(S * N)` rejects `Linear`; `ExpectZero` rejects alloc.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, CombinedReplayContext, Grade, LawReplayContext, RewriteStep, StepJustification,
    VerifyCert, replay_law_cert, replay_law_step, replay_law_trace, verify_combined_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
type TraceSteps = (ZirModule, Vec<RewriteStep>, Vec<ZirModule>);

struct DeferredFixture {
    before: ZirModule,
    after: ZirModule,
    cert: VerifyCert,
    intermediates: Vec<ZirModule>,
    interner: Interner,
    ctx: LawReplayContext,
    cctx: CombinedReplayContext,
}

struct WideStepFixture {
    before: ZirModule,
    after: ZirModule,
    step: RewriteStep,
    interner: Interner,
    ctx: LawReplayContext,
}

fn build_deferred_module(
    interner: &mut Interner,
    live_count: usize,
    dead_count: usize,
    use_parbool: bool,
) -> Result<(ZirModule, Vec<u32>), Box<dyn Error>> {
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let mut raw_dead = Vec::with_capacity(dead_count);
    let mut pb_branches = None;
    let (root, mut acc) = if use_parbool {
        let (fid, root, ps) = b.begin_function(
            interner.intern("pb_scale"),
            &[ParamSpec::new(f_int.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (b0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (b1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, _pv) = b.emit_par_bool(
            root,
            ParBoolOp::And,
            false,
            &[],
            &[b0, b1],
            f_bool.clone(),
            sp,
        )?;
        pb_branches = Some((b0, b1));
        (root, ps[0])
    } else {
        let (id_f, id_r, id_p) = b.begin_function(
            interner.intern("id"),
            &[ParamSpec::new(f_int.clone())],
            false,
            sp,
        )?;
        b.set_region_results(id_r, &[id_p[0]])?;
        let (fid, root, ps) = b.begin_function(
            interner.intern("call_scale"),
            &[ParamSpec::new(f_int.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, out) = b.emit_apply(
            root,
            ApplyTarget::Direct(id_f),
            &[ps[0]],
            std::slice::from_ref(&f_int),
            sp,
        )?;
        (root, out[0])
    };
    for _ in 0..live_count {
        let (_, nxt) = b.emit_prim(root, PrimOp::Add, &[acc, acc], f_int.clone(), sp)?;
        acc = nxt;
    }
    for k in 0..dead_count {
        let (nid, _) = b.emit_const(root, ConstVal::Int(Int::from(k as i64)), f_int.clone(), sp)?;
        raw_dead.push(nid.0);
    }
    b.set_region_results(root, &[acc])?;
    if let Some((b0, b1)) = pb_branches {
        let (_, t0) = b.emit_const(b0, ConstVal::Bool(true), f_bool.clone(), sp)?;
        b.set_region_results(b0, &[t0])?;
        let (_, t1) = b.emit_const(b1, ConstVal::Bool(false), f_bool, sp)?;
        b.set_region_results(b1, &[t1])?;
    }
    Ok((b.finish(), raw_dead))
}

fn build_trace_steps(
    s: usize,
    live_count: usize,
    raw_dead: &[u32],
    initial: Digest,
    use_parbool: bool,
    interner: &mut Interner,
) -> Result<TraceSteps, Box<dyn Error>> {
    let mut cur_h = initial;
    let mut steps = Vec::with_capacity(s);
    let mut intermediates = Vec::with_capacity(s);
    for j in 0..s {
        let id = raw_dead[s - 1 - j];
        let (next, _) = build_deferred_module(interner, live_count, s - 1 - j, use_parbool)?;
        let next_h = alpha_hash_module(&next, interner)?;
        steps.push(RewriteStep {
            before: cur_h,
            after: next_h,
            matched: vec![id],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        });
        intermediates.push(next);
        cur_h = next_h;
    }
    let after = intermediates
        .last()
        .cloned()
        .ok_or("empty trace intermediates")?;
    Ok((after, steps, intermediates))
}

fn build_deferred_fixture(
    s: usize,
    use_parbool: bool,
    with_trace: bool,
) -> Result<DeferredFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let live_count = 3 * s;
    let (before, raw_dead) = build_deferred_module(&mut interner, live_count, s, use_parbool)?;
    let initial = alpha_hash_module(&before, &interner)?;
    let (after, steps, intermediates) = if with_trace {
        build_trace_steps(
            s,
            live_count,
            &raw_dead,
            initial,
            use_parbool,
            &mut interner,
        )?
    } else {
        let (after, _) = build_deferred_module(&mut interner, live_count, 0, use_parbool)?;
        let final_h = alpha_hash_module(&after, &interner)?;
        let mut steps = Vec::with_capacity(s);
        for j in 0..s {
            let id = raw_dead[s - 1 - j];
            let tag_d = |n: usize| {
                let mut buf = [0u8; 32];
                buf[..8].copy_from_slice(&(n as u64).to_le_bytes());
                Digest::from_bytes(buf)
            };
            let prev_d = if j == 0 { initial } else { tag_d(j) };
            let next_d = if j + 1 == s { final_h } else { tag_d(j + 1) };
            steps.push(RewriteStep {
                before: prev_d,
                after: next_d,
                matched: vec![id],
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: None,
                },
            });
        }
        (after, steps, Vec::new())
    };
    let final_addr = alpha_hash_module(&after, &interner)?;
    Ok(DeferredFixture {
        before,
        after,
        cert: VerifyCert {
            initial,
            final_addr,
            steps,
        },
        intermediates,
        interner,
        ctx: LawReplayContext::default(),
        cctx: CombinedReplayContext::default(),
    })
}

fn build_wide_mod(
    interner: &mut Interner,
    live_m: usize,
    dead_m: usize,
) -> Result<(ZirModule, Vec<u32>), Box<dyn Error>> {
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("wide_matched"),
        &[ParamSpec::new(f_int.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut acc = ps[0];
    for _ in 0..live_m {
        let (_, nxt) = b.emit_prim(root, PrimOp::Add, &[acc, acc], f_int.clone(), sp)?;
        acc = nxt;
    }
    let mut matched = Vec::with_capacity(dead_m);
    for k in 0..dead_m {
        let (nid, _) = b.emit_const(root, ConstVal::Int(Int::from(k as i64)), f_int.clone(), sp)?;
        matched.push(nid.0);
    }
    b.set_region_results(root, &[acc])?;
    Ok((b.finish(), matched))
}

fn build_wide_step_fixture(m: usize) -> Result<WideStepFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (before, matched) = build_wide_mod(&mut interner, m, m)?;
    let (after, _) = build_wide_mod(&mut interner, m, 0)?;
    let before_h = alpha_hash_module(&before, &interner)?;
    let after_h = alpha_hash_module(&after, &interner)?;
    Ok(WideStepFixture {
        before,
        after,
        step: RewriteStep {
            before: before_h,
            after: after_h,
            matched,
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        },
        interner,
        ctx: LawReplayContext::default(),
    })
}

fn assert_linear(label: &str, report: &ScalingReport) -> BenchRes {
    let br = report.bytes_ratio.unwrap_or(0.0);
    eprintln!(
        "[{label}] work={:.2}x ({} -> {} {:?}), bytes={:.2}x ({} -> {} B)",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.metric,
        br,
        report.bytes_small,
        report.bytes_large
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(report.work_ratio < HARD_LIMIT_RATIO);
    assert!(report.work_ratio <= PREFERRED_RATIO);
    assert!(br <= PREFERRED_RATIO);
    Ok(())
}

#[test]
fn deferred_calls_parbool_wide_matched_scale_linearly_with_trace_control() -> BenchRes {
    let rep_calls = check_scaling(
        "calls_prune",
        32,
        3,
        |s| build_deferred_fixture(s, false, false),
        |fix| {
            assert!(fix.is_ok());
            if let Ok(f) = fix {
                let r1 = replay_law_cert(&f.before, &f.after, &f.cert, &f.interner, &f.ctx);
                let r2 = verify_combined_cert(&f.before, &f.after, &f.cert, &f.interner, &f.cctx);
                assert_eq!(r1, Ok(Grade::Proved));
                assert!(matches!(r2, Ok(ref rep) if rep.grade == Grade::Proved));
                let _ = black_box((r1, r2));
            }
        },
    )?;
    assert_linear("calls_prune", &rep_calls)?;
    assert!(
        rep_calls
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    let rep_pb = check_scaling(
        "parbool_prune",
        32,
        3,
        |s| build_deferred_fixture(s, true, false),
        |fix| {
            assert!(fix.is_ok());
            if let Ok(f) = fix {
                let r1 = replay_law_cert(&f.before, &f.after, &f.cert, &f.interner, &f.ctx);
                assert_eq!(r1, Ok(Grade::Proved));
                let _ = black_box(r1);
            }
        },
    )?;
    assert_linear("parbool_prune", &rep_pb)?;

    let rep_wide = check_scaling(
        "replay_step_wide_matched",
        512,
        3,
        build_wide_step_fixture,
        |fix| {
            assert!(fix.is_ok());
            if let Ok(f) = fix {
                let out = replay_law_step(&f.before, &f.after, &f.step, &f.interner, &f.ctx);
                assert_eq!(out, Ok(Grade::Proved));
                let _ = black_box(out);
            }
        },
    )?;
    assert_linear("replay_step_wide_matched", &rep_wide)?;
    assert_trace_negative_control()
}

fn assert_trace_negative_control() -> BenchRes {
    // Negative control: `replay_law_trace` validates the full module per step -> O(S * N), MUST fail scaling!
    let rep_trace = check_scaling(
        "calls_prune_trace_negative_control",
        24,
        3,
        |s| build_deferred_fixture(s, false, true),
        |fix| {
            assert!(fix.is_ok());
            if let Ok(f) = fix {
                let refs: Vec<&ZirModule> = f.intermediates.iter().collect();
                let r = replay_law_trace(&f.before, &refs, &f.cert, &f.interner, &f.ctx);
                assert_eq!(r, Ok(Grade::Proved));
                let _ = black_box(r);
            }
        },
    );
    assert!(
        matches!(rep_trace, Err(BenchError::WorkLimitExceeded { .. })),
        "O(S*N) replay_law_trace negative control must be rejected, got {rep_trace:?}"
    );
    Ok(())
}
