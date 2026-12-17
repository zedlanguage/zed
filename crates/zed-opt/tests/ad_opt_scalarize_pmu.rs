//! Reverse-Mode AD Scalarization, Strict-IEEE Bit-Parity, 4-Way Differential
//! Parity (`zed-kernel == Pre-Opt JIT == Post-Opt JIT == stripped AOT ELF < 1 MB`),
//! Core-0 Hardware-PMU BEFORE/AFTER + `1x -> 8x` Scaling, and Fail-Closed
//! Negative Controls.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

static PMU_LOCK: Mutex<()> = Mutex::new(());

use zed_benchkit::{BytesExpectation, CountingAllocator, WorkExpectation, check_scaling};
use zed_codegen::{
    AotConfig, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig,
    OptLevel as CodegenOpt, emit_module_object, find_disallowed_symbols, link_executable, rt_owned,
};
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, Prim as KPrim, Term, TermArena, Value as KVal, eval as eval_kernel,
};
use zed_num::{CanonF64, Int};
use zed_opt::ad_opt::{AdOptConfig, optimize_ad_module};
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, JvpMode, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirError, ZirModule, ZirType, plan_module_rc, validate_module, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();
static AOT_SEQ: AtomicU64 = AtomicU64::new(0);

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}
fn cf(b: &mut ModuleBuilder, r: RegionId, v: f64) -> Result<ValueId, ZirError> {
    Ok(
        b.emit_const(r, ConstVal::F64(CanonF64::new(v)), ef(ZirType::F64), SP)?
            .1,
    )
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, ZirError> {
    Ok(
        b.emit_const(r, ConstVal::Int(Int::from(v)), ef(ZirType::Int), SP)?
            .1,
    )
}
fn pr(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ty: ZirType,
) -> Result<ValueId, ZirError> {
    Ok(b.emit_prim(r, op, ins, ef(ty), SP)?.1)
}

/// Builds a `hurwitz_ad_grad`-style reverse-mode AD `Theta` loop carrying a
/// 3-tuple `(primal, adj_x, adj_y)` for `iters` iterations, followed by a
/// `Gamma` returning a 2-tuple `(grad_x, grad_y)` and returning `grad_x + grad_y`.
fn build_ad_grad_loop_module(iters: i64) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let tri_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64, ZirType::F64]);
    let pair_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let (fid, body, _) = b.begin_function(SymId(1), &[], true, SP)?;
    let x0 = cf(&mut b, body, 1.25)?;
    let ax0 = cf(&mut b, body, 0.0)?;
    let ay0 = cf(&mut b, body, 1.0)?;
    let n0 = ci(&mut b, body, iters)?;
    let init_tri = pr(
        &mut b,
        body,
        PrimOp::TupleMake,
        &[x0, ax0, ay0],
        tri_ty.clone(),
    )?;

    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(ef(tri_ty.clone())),
            ParamSpec::new(ef(ZirType::Int)),
        ],
    )?;
    let p_val = pr(&mut b, tb, PrimOp::TupleGet(0), &[tp[0]], ZirType::F64)?;
    let ax = pr(&mut b, tb, PrimOp::TupleGet(1), &[tp[0]], ZirType::F64)?;
    let ay = pr(&mut b, tb, PrimOp::TupleGet(2), &[tp[0]], ZirType::F64)?;
    let step = cf(&mut b, tb, 0.0001)?;
    let one_f = cf(&mut b, tb, 1.0)?;
    let neg_zero = cf(&mut b, tb, -0.0)?;
    let pos_zero = cf(&mut b, tb, 0.0)?;
    let np = pr(&mut b, tb, PrimOp::Add, &[p_val, step], ZirType::F64)?;
    let dterm = pr(&mut b, tb, PrimOp::Mul, &[np, one_f], ZirType::F64)?;
    let dterm_z = pr(&mut b, tb, PrimOp::Sub, &[dterm, pos_zero], ZirType::F64)?;
    let nax = pr(&mut b, tb, PrimOp::Add, &[ax, dterm_z], ZirType::F64)?;
    let nay0 = pr(&mut b, tb, PrimOp::Add, &[ay, neg_zero], ZirType::F64)?;
    let nay = pr(&mut b, tb, PrimOp::Add, &[nay0, step], ZirType::F64)?;
    let next_tri = pr(
        &mut b,
        tb,
        PrimOp::TupleMake,
        &[np, nax, nay],
        tri_ty.clone(),
    )?;
    let i1 = ci(&mut b, tb, 1)?;
    let i0 = ci(&mut b, tb, 0)?;
    let ncnt = pr(&mut b, tb, PrimOp::Sub, &[tp[1], i1], ZirType::Int)?;
    let cond = pr(&mut b, tb, PrimOp::Gt, &[ncnt, i0], ZirType::Bool)?;
    b.set_region_results(tb, &[cond, next_tri, ncnt])?;
    let (_, touts) = b.emit_theta(
        body,
        tb,
        &[init_tri, n0],
        &[ef(tri_ty.clone()), ef(ZirType::Int)],
        SP,
    )?;

    let z0 = ci(&mut b, body, 0)?;
    let pred = pr(&mut b, body, PrimOp::Eq, &[touts[1], z0], ZirType::Bool)?;
    let (br0, bp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(ef(tri_ty.clone()))],
    )?;
    let g0a = pr(&mut b, br0, PrimOp::TupleGet(1), &[bp0[0]], ZirType::F64)?;
    let g0b = pr(&mut b, br0, PrimOp::TupleGet(2), &[bp0[0]], ZirType::F64)?;
    let g0p = pr(&mut b, br0, PrimOp::TupleMake, &[g0a, g0b], pair_ty.clone())?;
    b.set_region_results(br0, &[g0p])?;

    let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(ef(tri_ty))])?;
    let g1a = pr(&mut b, br1, PrimOp::TupleGet(2), &[bp1[0]], ZirType::F64)?;
    let g1b = pr(&mut b, br1, PrimOp::TupleGet(1), &[bp1[0]], ZirType::F64)?;
    let g1p = pr(&mut b, br1, PrimOp::TupleMake, &[g1a, g1b], pair_ty.clone())?;
    b.set_region_results(br1, &[g1p])?;

    let (_, gouts) = b.emit_gamma(body, pred, &[touts[0]], &[br0, br1], &[ef(pair_ty)], SP)?;
    let gx = pr(&mut b, body, PrimOp::TupleGet(0), &[gouts[0]], ZirType::F64)?;
    let gy = pr(&mut b, body, PrimOp::TupleGet(1), &[gouts[0]], ZirType::F64)?;
    let total = pr(&mut b, body, PrimOp::Add, &[gx, gy], ZirType::F64)?;
    b.set_region_results(body, &[total])?;
    b.set_entry(fid);
    Ok((b.finish(), interner))
}

fn eval_kernel_grad_loop(iters: i64, interner: &mut Interner) -> Result<f64, Box<dyn Error>> {
    let mut arena = TermArena::default();
    let atoms = BuiltinAtoms::from_interner(interner);
    let mut env = BTreeMap::new();
    let (mut p, mut ax, mut ay) = (1.25_f64, 0.0_f64, 1.0_f64);
    for _ in 0..iters {
        let a0 = arena.alloc(Term::Lit(KVal::F64(CanonF64::new(p))));
        let a1 = arena.alloc(Term::Lit(KVal::F64(CanonF64::new(0.0001))));
        let t_np = arena.alloc(Term::Prim {
            prim: KPrim::Add,
            args: vec![a0, a1],
        });
        let KVal::F64(np) = eval_kernel(&arena, t_np, &mut env, atoms)? else {
            return Err("kernel expected f64".into());
        };
        p = np.get();
        ax += p;
        ay += 0.0001;
    }
    Ok(ax + ay)
}

fn compile_jit(module: &ZirModule, interner: &mut Interner) -> Result<JitModule, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    Ok(JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: CodegenOpt::Fast,
            enable_proof_opts: false,
            atoms: AtomTable::from_interner(interner),
        },
    )?)
}

fn eval_jit_text(module: &ZirModule, interner: &mut Interner) -> Result<String, Box<dyn Error>> {
    let jit = compile_jit(module, interner)?;
    let entry = module.entry.ok_or("missing entry")?;
    let mut ctx = RtContext::default();
    let out = jit.call_func_owned(entry, &mut ctx, &[])?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(text)
}

fn eval_aot_stripped(tag: &str, module: &ZirModule) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let obj = emit_module_object(module, &rc, None, None, &AotConfig::default())?;
    let disallowed = find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        disallowed.is_empty(),
        "{tag}: disallowed symbols: {disallowed:?}"
    );
    let seq = AOT_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir: PathBuf =
        std::env::temp_dir().join(format!("zed-ad-opt-{tag}-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let bin = link_executable(&obj, &LinkConfig::new(dir.join(tag)))?;
    assert!(bin.stripped, "{tag}: AOT binary must be stripped");
    eprintln!(
        "[ad_opt_aot] {tag}: stripped={} size_bytes={}",
        bin.stripped, bin.size_bytes
    );
    if std::env::var_os("LLVM_PROFILE_FILE").is_none() {
        assert!(
            bin.size_bytes < 1_000_000,
            "{tag}: ELF {} >= 1 MB",
            bin.size_bytes
        );
    }
    let out = Command::new(&bin.path).output()?;
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{tag}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

#[test]
fn ad_opt_4way_differential_parity_and_strict_ieee_bits() -> TestRes {
    let (pre_mod, mut interner) = build_ad_grad_loop_module(32)?;
    let post = optimize_ad_module(&pre_mod, &AdOptConfig::strict_ieee())?;
    assert!(post.stats.tuple_projections_folded >= 5);
    assert!(post.stats.nodes_after < post.stats.nodes_before);

    let k_val = eval_kernel_grad_loop(32, &mut interner)?;
    let pre_jit = eval_jit_text(&pre_mod, &mut interner)?;
    let post_jit = eval_jit_text(&post.module, &mut interner)?;
    let post_aot = eval_aot_stripped("ad_scalarize_loop", &post.module)?;

    assert_eq!(pre_jit, post_jit, "Pre-Opt JIT != Post-Opt JIT");
    assert_eq!(post_jit, post_aot, "Post-Opt JIT != stripped AOT ELF");
    let k_hex = format!("f64:0x{:016x}", k_val.to_bits());
    assert_eq!(post_aot, k_hex, "zed-kernel != Post-Opt AOT bit-for-bit");

    // Strict IEEE signed-zero / NaN / Inf bit-parity check.
    for &x in &[
        0.0_f64,
        -0.0_f64,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(SymId(1), &[], true, SP)?;
        let xv = cf(&mut b, body, x)?;
        let pz = cf(&mut b, body, 0.0)?;
        let nz = cf(&mut b, body, -0.0)?;
        let s1 = pr(&mut b, body, PrimOp::Add, &[xv, nz], ZirType::F64)?;
        let s2 = pr(&mut b, body, PrimOp::Sub, &[s1, pz], ZirType::F64)?;
        b.set_region_results(body, &[s2])?;
        b.set_entry(fid);
        let m = b.finish();
        let opt = optimize_ad_module(&m, &AdOptConfig::strict_ieee())?;
        let pre_s = eval_jit_text(&m, &mut interner)?;
        let post_s = eval_jit_text(&opt.module, &mut interner)?;
        assert_eq!(pre_s, post_s, "Strict-IEEE mismatch on x={x:?}");
    }
    Ok(())
}

#[test]
fn ad_opt_pmu_before_after_scalarized_loop_and_zero_alloc() -> TestRes {
    let _guard = PMU_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let noop_cfg = AdOptConfig {
        mode: JvpMode::StrictIeee,
        fold_tuple_projections: false,
        eliminate_dead_nodes: false,
    };
    let (pre_s, mut in_s) = build_ad_grad_loop_module(512)?;
    let (pre_l, mut in_l) = build_ad_grad_loop_module(4096)?;
    let bef_s = optimize_ad_module(&pre_s, &noop_cfg)?.module;
    let bef_l = optimize_ad_module(&pre_l, &noop_cfg)?.module;
    let aft_s = optimize_ad_module(&pre_s, &AdOptConfig::strict_ieee())?.module;
    let aft_l = optimize_ad_module(&pre_l, &AdOptConfig::strict_ieee())?.module;

    let jb_s = compile_jit(&bef_s, &mut in_s)?;
    let jb_l = compile_jit(&bef_l, &mut in_l)?;
    let ja_s = compile_jit(&aft_s, &mut in_s)?;
    let ja_l = compile_jit(&aft_l, &mut in_l)?;
    let eb_s = bef_s.entry.ok_or("entry")?;
    let eb_l = bef_l.entry.ok_or("entry")?;
    let ea_s = aft_s.entry.ok_or("entry")?;
    let ea_l = aft_l.entry.ok_or("entry")?;

    let mut single_b = RtContext::default();
    let out_b = jb_l.call_func_owned(eb_l, &mut single_b, &[])?;
    single_b.heap.release(out_b)?;
    let stats_b = single_b.heap.stats();
    assert_eq!(stats_b.live_objects, 0);
    assert!(
        stats_b.total_allocs + stats_b.total_reuses >= 4096 && stats_b.peak_live_bytes > 0,
        "expected per-iteration tuple heap ops BEFORE scalarization, got {stats_b:?}"
    );

    let mut single_a = RtContext::default();
    let out_a = ja_l.call_func_owned(ea_l, &mut single_a, &[])?;
    single_a.heap.release(out_a)?;
    let stats_a = single_a.heap.stats();
    assert_eq!(stats_a.live_objects, 0);
    assert!(
        stats_a.total_allocs + stats_a.total_reuses <= 1,
        "expected O(1) (<= 1) heap op AFTER scalarization vs >=4096 BEFORE, got {stats_a:?}"
    );

    let mut ctx_b = RtContext::default();
    let before_rep = check_scaling(
        "ad_opt_loop_before_unboxed_512_to_4096",
        512,
        4096,
        |n| n,
        |&n| {
            let (j, e) = if n == 512 {
                (&jb_s, eb_s)
            } else {
                (&jb_l, eb_l)
            };
            if let Ok(out) = j.call_func_owned(e, &mut ctx_b, &[]) {
                black_box(out.as_raw_word());
                let _ = ctx_b.heap.release(out);
            }
        },
    )?;

    let mut ctx_a = RtContext::default();
    let after_rep = check_scaling(
        "ad_opt_loop_after_scalarized_512_to_4096",
        512,
        4096,
        |n| n,
        |&n| {
            let (j, e) = if n == 512 {
                (&ja_s, ea_s)
            } else {
                (&ja_l, ea_l)
            };
            if let Ok(out) = j.call_func_owned(e, &mut ctx_a, &[]) {
                black_box(out.as_raw_word());
                let _ = ctx_a.heap.release(out);
            }
        },
    )?;
    after_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    after_rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;

    eprintln!(
        "AD_OPT_PMU_BEFORE_AFTER iters=4096 metric={:?} before_work={} after_work={} \
         speedup={:.2}x before_heap_ops={} after_heap_ops={} before_peak_bytes={} after_peak_bytes={} after_ratio={:.2}x",
        after_rep.metric,
        before_rep.work_large,
        after_rep.work_large,
        before_rep.work_large as f64 / after_rep.work_large.max(1) as f64,
        stats_b.total_allocs + stats_b.total_reuses,
        stats_a.total_allocs + stats_a.total_reuses,
        stats_b.peak_live_bytes,
        stats_a.peak_live_bytes,
        after_rep.work_ratio,
    );
    assert!(
        after_rep.work_large < before_rep.work_large,
        "expected instruction reduction: before={} after={}",
        before_rep.work_large,
        after_rep.work_large
    );
    Ok(())
}

#[path = "ad_opt_unit_cov/ad_opt_pmu_scaling.rs"]
mod ad_opt_pmu_scaling;
