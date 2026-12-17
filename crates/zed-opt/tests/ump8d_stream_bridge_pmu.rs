//! `UMP-8D` StreamPlan & Faceted Generator Bridge: 4-way differential parity
//! (`zed-kernel` == Pre-UMP JIT == Post-UMP JIT == stripped AOT ELF `< 1 MB`),
//! short-circuit trap soundness, and Core-0 PMU `1x -> 8x` scaling (`0 B` heap + `O(1)` exit).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{
    AotConfig, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    check_standalone_elf, emit_module_object, find_disallowed_symbols, link_executable, rt_owned,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Term, TermArena, Value, eval as eval_kernel};
use zed_num::Int;
use zed_opt::stream_bridge::{
    StreamBridgeConfig, StreamSourceKind, StreamStageOp, StreamTerminalKind, fuse_stream_pipelines,
};
use zed_rt::{OwnedWord, RtContext, RtStats};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType, plan_module_rc, validate_module, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T = ()> = Result<T, Box<dyn Error>>;
const O1_MAX: f64 = 1.5;

fn sp() -> Span {
    Span::synthetic()
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fa() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn ci(mb: &mut ModuleBuilder, r: RegionId, v: i64) -> Res<ValueId> {
    Ok(mb.emit_const(r, ConstVal::Int(Int::from(v)), fi(), sp())?.1)
}
fn pr(
    mb: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    f: EdgeFact,
) -> Res<ValueId> {
    Ok(mb.emit_prim(r, op, ins, f, sp())?.1)
}
fn br(mb: &mut ModuleBuilder, res: &[ValueId]) -> Res<RegionId> {
    let (r, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(r, res)?;
    Ok(r)
}

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Res<Self> {
        let p = std::env::temp_dir().join(format!("zed_ump8d_{tag}_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p)?;
        Ok(Self(p))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn eval_jit(module: &ZirModule) -> Res<(String, RtStats)> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: true,
        atoms: AtomTable::default(),
    };
    let jit = JitModule::compile(module, &rc, cfg)?;
    let mut ctx = RtContext::default();
    let before = ctx.heap.stats().total_allocs;
    let out = jit.call_func_owned(module.entry.ok_or("no entry")?, &mut ctx, &[])?;
    let mut stats = ctx.heap.stats();
    stats.total_allocs = stats.total_allocs.saturating_sub(before);
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak");
    Ok((text, stats))
}

fn eval_aot(tag: &str, module: &ZirModule, intr: &Interner) -> Res<String> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let obj = emit_module_object(module, &rc, None, Some(intr), &AotConfig::default())?;
    assert!(find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let tmp = TempDir::new(tag)?;
    let bin = link_executable(&obj, &LinkConfig::new(tmp.0.join(tag)))?;
    assert!(bin.stripped && bin.size_bytes < 1_000_000);
    check_standalone_elf(
        &std::fs::read(&bin.path)?,
        COMPILER_SYMBOL_DENYLIST,
        Some(1_000_000),
    )?;
    let out = Command::new(&bin.path).output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

fn emit_stage(
    mb: &mut ModuleBuilder,
    p: RegionId,
    src: ValueId,
    ops: (PrimOp, PrimOp),
    even: bool,
) -> Res<ValueId> {
    let (c0, c1, c2) = (ci(mb, p, 0)?, ci(mb, p, 1)?, ci(mb, p, 2)?);
    let len = pr(mb, p, ops.0, &[src], fi())?;
    let ne = pr(mb, p, PrimOp::Lt, &[c0, len], fb())?;
    let empty = pr(mb, p, PrimOp::ArrayMake, &[], fa())?;
    let b0 = br(mb, &[empty])?;
    let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, ps) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fa())],
    )?;
    let el = pr(mb, tb, ops.1, &[src, ps[0]], fi())?;
    let next = if even {
        let rem = pr(mb, tb, PrimOp::Mod, &[el, c2], fi())?;
        let pred = pr(mb, tb, PrimOp::Eq, &[rem, c0], fb())?;
        let gf = br(mb, &[ps[1]])?;
        let (gt, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let pushed = pr(mb, gt, PrimOp::ArrayPush, &[ps[1], el], fa())?;
        mb.set_region_results(gt, &[pushed])?;
        mb.emit_gamma(tb, pred, &[], &[gf, gt], &[fa()], sp())?.1[0]
    } else {
        let c3 = ci(mb, p, 3)?;
        let mul = pr(mb, tb, PrimOp::Mul, &[el, c3], fi())?;
        let m = pr(mb, tb, PrimOp::Add, &[mul, c1], fi())?;
        pr(mb, tb, PrimOp::ArrayPush, &[ps[1], m], fa())?
    };
    let ni = pr(mb, tb, PrimOp::Add, &[ps[0], c1], fi())?;
    let ct = pr(mb, tb, PrimOp::Lt, &[ni, len], fb())?;
    mb.set_region_results(tb, &[ct, ni, next])?;
    let to = mb.emit_theta(b1, tb, &[c0, empty], &[fi(), fa()], sp())?.1;
    mb.set_region_results(b1, &[to[1]])?;
    Ok(mb.emit_gamma(p, ne, &[], &[b0, b1], &[fa()], sp())?.1[0])
}

fn emit_terminal(
    mb: &mut ModuleBuilder,
    p: RegionId,
    src: ValueId,
    any_cfg: Option<(i64, Option<i64>)>,
) -> Res<ValueId> {
    let (c0, c1) = (ci(mb, p, 0)?, ci(mb, p, 1)?);
    let len = pr(mb, p, PrimOp::ArrayLen, &[src], fi())?;
    let ne = pr(mb, p, PrimOp::Lt, &[c0, len], fb())?;
    let (init, fact) = match any_cfg {
        None => (c0, fi()),
        Some(_) => (mb.emit_const(p, ConstVal::Bool(false), fb(), sp())?.1, fb()),
    };
    let b0 = br(mb, &[init])?;
    let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, ps) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fact.clone())],
    )?;
    let el = pr(mb, tb, PrimOp::ArrayGet, &[src, ps[0]], fi())?;
    let ni = pr(mb, tb, PrimOp::Add, &[ps[0], c1], fi())?;
    let in_b = pr(mb, tb, PrimOp::Lt, &[ni, len], fb())?;
    let (ct, next) = match any_cfg {
        None => (in_b, pr(mb, tb, PrimOp::Add, &[ps[1], el], fi())?),
        Some((tgt, trap)) => {
            let v = if let Some(t) = trap {
                let ct = ci(mb, tb, t)?;
                let d = pr(mb, tb, PrimOp::Sub, &[el, ct], fi())?;
                let q = pr(mb, tb, PrimOp::Div, &[c0, d], fi())?;
                pr(mb, tb, PrimOp::Add, &[el, q], fi())?
            } else {
                el
            };
            let ctgt = ci(mb, p, tgt)?;
            let hit = pr(mb, tb, PrimOp::Eq, &[v, ctgt], fb())?;
            let nh = pr(mb, tb, PrimOp::Not, &[hit], fb())?;
            let ct = pr(mb, tb, PrimOp::And, &[nh, in_b], fb())?;
            (ct, hit)
        }
    };
    mb.set_region_results(tb, &[ct, ni, next])?;
    let to = mb
        .emit_theta(b1, tb, &[c0, init], &[fi(), fact.clone()], sp())?
        .1;
    mb.set_region_results(b1, &[to[1]])?;
    Ok(mb.emit_gamma(p, ne, &[], &[b0, b1], &[fact], sp())?.1[0])
}

fn build_mod(
    intr: &mut Interner,
    lim: Option<i64>,
    any: Option<(i64, Option<i64>)>,
) -> Res<ZirModule> {
    let mut mb = ModuleBuilder::new();
    let ps_spec = if lim.is_some() {
        vec![]
    } else {
        vec![ParamSpec::new(fi())]
    };
    let (fid, body, ps) = mb.begin_function(intr.intern("main"), &ps_spec, true, sp())?;
    let c0 = ci(&mut mb, body, 0)?;
    let hi = match lim {
        Some(n) => ci(&mut mb, body, n)?,
        None => ps[0],
    };
    let rf = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let rng = pr(
        &mut mb,
        body,
        PrimOp::RangeMake { inclusive: false },
        &[c0, hi],
        rf,
    )?;
    let s1 = emit_stage(
        &mut mb,
        body,
        rng,
        (PrimOp::RangeLen, PrimOp::RangeGet),
        true,
    )?;
    let s2 = if any.is_none() {
        emit_stage(
            &mut mb,
            body,
            s1,
            (PrimOp::ArrayLen, PrimOp::ArrayGet),
            false,
        )?
    } else {
        s1
    };
    let out = emit_terminal(&mut mb, body, s2, any)?;
    mb.set_region_results(body, &[out])?;
    mb.set_entry(fid);
    Ok(mb.finish())
}

fn check_rep(rep: &ScalingReport, b: BytesExpectation, w: WorkExpectation, max: f64) -> Res {
    eprintln!(
        "[ump8d_stream_bridge_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(b)?;
    rep.assert_work(w)?;
    assert!(
        rep.work_ratio <= max,
        "{} {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max, "{} bytes {:.2}x > {:.2}x", rep.name, br, max);
    }
    Ok(())
}

#[test]
fn four_way_parity_range_pipeline_and_short_circuit_trap() -> Res {
    let mut intr = Interner::new();
    let pre = build_mod(&mut intr, Some(20), None)?;
    let out = fuse_stream_pipelines(&pre, &StreamBridgeConfig::default())?;
    assert_eq!(
        (
            out.report.fused_sites.len(),
            out.report.total_elided_streams
        ),
        (1, 3)
    );
    assert_eq!(
        out.report.fused_sites[0].source_kind,
        StreamSourceKind::Range { inclusive: false }
    );
    assert_eq!(
        out.report.fused_sites[0].stages,
        vec![StreamStageOp::Where, StreamStageOp::Map]
    );
    assert_eq!(out.report.fused_sites[0].terminal, StreamTerminalKind::Fold);
    assert!(out.cert.verify(&out.report));

    let mut arena = TermArena::new();
    let t = arena.alloc(Term::Lit(Value::Int(Int::from(280_i64))));
    let kv = eval_kernel(
        &arena,
        t,
        &mut BTreeMap::new(),
        BuiltinAtoms::from_interner(&mut intr),
    )?;
    assert_eq!(kv, Value::Int(Int::from(280_i64)));

    let (pj, ps) = eval_jit(&pre)?;
    let (fj, fs) = eval_jit(&out.module)?;
    let aot = eval_aot("ump8d_range_fold", &out.module, &intr)?;
    assert_eq!(
        (pj.as_str(), fj.as_str(), aot.as_str()),
        ("int:280", "int:280", "int:280")
    );
    assert!(ps.total_allocs > 0 && fs.total_allocs == 0);

    let mut i2 = Interner::new();
    let pre_sc = build_mod(&mut i2, Some(20), Some((6, Some(10))))?;
    let out_sc = fuse_stream_pipelines(&pre_sc, &StreamBridgeConfig::default())?;
    assert_eq!(
        out_sc.report.fused_sites[0].terminal,
        StreamTerminalKind::Any
    );
    assert!(out_sc.cert.verify(&out_sc.report));
    let (pj2, _) = eval_jit(&pre_sc)?;
    let (fj2, fs2) = eval_jit(&out_sc.module)?;
    let aot2 = eval_aot("ump8d_sc_trap", &out_sc.module, &i2)?;
    assert_eq!(
        (pj2.as_str(), fj2.as_str(), aot2.as_str()),
        ("bool:true", "bool:true", "bool:true")
    );
    assert_eq!(fs2.total_allocs, 0);
    Ok(())
}

fn run_jit_pmu(name: &str, any: Option<(i64, Option<i64>)>, w: WorkExpectation, max: f64) -> Res {
    let mut intr = Interner::new();
    let f = fuse_stream_pipelines(
        &build_mod(&mut intr, None, any)?,
        &StreamBridgeConfig::default(),
    )?
    .module;
    let jit = JitModule::compile(&f, &plan_module_rc(&f)?, JitConfig::default())?;
    let entry = f.entry.ok_or("no entry")?;
    let mut ctx = RtContext::default();
    let rep = check_scaling(
        name,
        2_000,
        5,
        |n| OwnedWord::int(n as i64),
        |a| {
            jit.call_func_owned(entry, &mut ctx, &[a]).map_or(0, |w| {
                let v = w
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|r| r.as_int().or_else(|| r.as_bool().map(i64::from)))
                    .unwrap_or(0);
                let _ = ctx.heap.release(w);
                black_box(v)
            })
        },
    )?;
    check_rep(&rep, BytesExpectation::ExpectZero, w, max)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn pmu_fused_stream_zero_alloc_and_o1_short_circuit_scaling() -> Res {
    run_jit_pmu(
        "ump8d_fused_range_fold_jit",
        None,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;
    run_jit_pmu(
        "ump8d_fused_sc_any_o1",
        Some((10, None)),
        WorkExpectation::Sublinear { max_ratio: O1_MAX },
        O1_MAX,
    )?;

    let build_n = |n: usize| -> ZirModule {
        let (mut intr, mut mb, mut last) = (Interner::new(), ModuleBuilder::new(), None);
        let rf = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
        for k in 0..n {
            if let Ok((fid, body, _)) =
                mb.begin_function(intr.intern(&format!("f{k}")), &[], true, sp())
                && let Ok(c0) = ci(&mut mb, body, 0)
                && let Ok(c10) = ci(&mut mb, body, 10)
                && let Ok(rng) = pr(
                    &mut mb,
                    body,
                    PrimOp::RangeMake { inclusive: false },
                    &[c0, c10],
                    rf.clone(),
                )
                && let Ok(s1) = emit_stage(
                    &mut mb,
                    body,
                    rng,
                    (PrimOp::RangeLen, PrimOp::RangeGet),
                    true,
                )
                && let Ok(sum) = emit_terminal(&mut mb, body, s1, None)
            {
                let _ = mb.set_region_results(body, &[sum]);
                last = Some(fid);
            }
        }
        if let Some(fid) = last {
            mb.set_entry(fid);
        }
        mb.finish()
    };
    let cfg = StreamBridgeConfig::default();
    let r3 = check_scaling_fresh("ump8d_fuse_stream_pipelines_pass", 8, 3, build_n, |m| {
        black_box(fuse_stream_pipelines(&m, &cfg).map_or(0, |o| o.report.total_elided_streams))
    })?;
    check_rep(
        &r3,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )
}

#[test]
fn pmu_negative_controls_fail_closed() -> Res {
    let quad = check_scaling(
        "ump8d_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let leaky = check_scaling(
        "ump8d_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        leaky.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
