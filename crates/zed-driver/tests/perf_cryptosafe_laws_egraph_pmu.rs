//! Compiler Speed Wave — `@cryptosafe` per-function isolation, constant-time-safe
//! scalar algebraic/e-graph rewrites (ChaCha20 `rotl32`/`qr_step`), 4-way
//! differential parity (`< 1 MB` stripped ELF, `live_objects() == 0`), Core-0
//! hardware-PMU `1x -> 8x` scaling (`BytesExpectation::ExpectZero`), and
//! fail-closed `zed-verify::law_replay` + `@cryptosafe`/`Wipe` negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;
use std::sync::Mutex;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
    measure_with_threads,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::middle_end::{EGraphPassConfig, egraph_pass_with_config};
use zed_driver::{
    CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    SyntaxMode, compile_source_with_mode, run_jit, verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::egraph::{
    BackoffScheduler, EAcOp, EGraph, ENode, EUnaryOp, SchedulerConfig, standard_algebraic_rules,
};
use zed_opt::laws::{LawConfig, optimize_laws};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};
use zed_verify::{
    AlgebraLawId, LawReplayContext, LawReplayError, RewriteStep, StepJustification, VerifyCert,
    replay_law_cert, replay_law_step,
};
use zed_zir::{
    EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder, NodeId, NodeKind,
    NodeRemapInfo, ParamSpec, PrimOp, RegionKind, RemapMoveKind, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, alpha_hash_func, alpha_hash_module, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

static SERIAL: Mutex<()> = Mutex::new(());

type TestRes = Result<(), Box<dyn Error>>;

const CHACHA_CT_SRC: &str = r#"
@cryptosafe
rotl32_16(v: int) -> int {
    m = 4294967295;
    v1 = bitAnd(v, m);
    v2 = bitAnd(v1, m);
    hi = bitAnd(shl(v2, 10 + 6), m);
    lo = shr(bitAnd(v2, m), 32 - 16);
    bitXor(bitOr(hi, lo), 0) + 0
}

@cryptosafe
rotl32_12(v: int) -> int {
    m = 4294967295;
    v1 = bitAnd(v, m);
    v2 = bitAnd(v1, m);
    hi = bitAnd(shl(v2, 8 + 4), m);
    lo = shr(bitAnd(v2, m), 32 - 12);
    bitXor(bitOr(hi, lo), 0) + 0
}

@cryptosafe
qr_step(a: int, b: int, c: int, d: int) -> int {
    m = 4294967295;
    a1 = bitAnd(a + b + 0, m);
    d1 = rotl32_16(bitXor(d, a1));
    c1 = bitAnd(c + d1 + 0, m);
    b1 = rotl32_12(bitXor(b, c1));
    bitAnd(a1 + b1 + c1 + d1, m)
}

chacha_bench(n: int) -> int = loop i {
    initial .a = 1634760805;
    initial .b = 857760878;
    initial .c = 2036477234;
    initial .d = 1797285236;
    while i < n;
    mix = qr_step(a, b, c, d);
    a' = bitAnd(a + mix, 4294967295);
    b' = bitXor(b, mix);
    c' = bitAnd(c + d, 4294967295);
    d' = bitXor(d, a);
}.a;

main() -> int = chacha_bench(16);
"#;

fn count_disallowed_ct_nodes(module: &ZirModule, fid: FuncId) -> usize {
    let Some(fdef) = module.funcs.get(fid) else {
        return usize::MAX;
    };
    let mut stack = vec![fdef.body];
    let mut bad = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Gamma { branches } | NodeKind::ParBool { branches, .. } => {
                    bad += 1;
                    stack.extend(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    bad += 1;
                    stack.push(body);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                NodeKind::Prim(PrimOp::Div | PrimOp::Mod) => {
                    bad += 1;
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                    stack.push(body);
                }
                _ => {}
            }
        }
    }
    bad
}

fn compile_residual_zir(src: &str) -> Result<(CompiledUnit, ZirModule, Interner), Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "perf_cryptosafe_laws_egraph_pmu.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(zed_driver::DiagFormat::Plain).into());
    }
    let mut interner = cu.interner.clone();
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    Ok((cu, mixed.residual.residual_module, interner))
}

fn find_func(
    module: &ZirModule,
    interner: &Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func {name}").into())
}

#[test]
fn cryptosafe_chacha20_ct_egraph_before_after_pmu_and_4way_parity() -> TestRes {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (cu, before_mod, interner) = compile_residual_zir(CHACHA_CT_SRC)?;
    assert!(!before_mod.cryptosafe_funcs.is_empty());

    // 1. Run CT-safe e-graph saturation with `skip_cryptosafe: false` and verify `Grade::Proved`.
    let eg_cfg = EGraphPassConfig {
        skip_cryptosafe: false,
        ..EGraphPassConfig::default()
    };
    let eg_out = egraph_pass_with_config(&before_mod, &interner, &eg_cfg)?;
    let after_mod = eg_out
        .module
        .ok_or("expected e-graph to optimize @cryptosafe ChaCha20")?;
    assert_eq!(eg_out.cryptosafe_skipped, 0);
    assert!(eg_out.replaced_funcs >= 2);
    assert!(
        eg_out
            .certs
            .iter()
            .any(|c| c.is_cryptosafe && c.total_merges >= 3)
    );
    for cert in &eg_out.certs {
        assert_eq!(cert.verify_report.grade, zed_verify::Grade::Proved);
    }
    assert_eq!(before_mod.cryptosafe_funcs, after_mod.cryptosafe_funcs);

    for &cs_fid in &after_mod.cryptosafe_funcs {
        assert_eq!(
            count_disallowed_ct_nodes(&after_mod, cs_fid),
            0,
            "CT violation in {cs_fid:?}"
        );
    }

    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: cu.atoms,
        ..JitConfig::default()
    };
    let jit_before = JitModule::compile(&before_mod, &plan_module_rc(&before_mod)?, jcfg)?;
    let jit_after = JitModule::compile(&after_mod, &plan_module_rc(&after_mod)?, jcfg)?;
    let fid_before = find_func(&before_mod, &interner, "chacha_bench")?;
    let fid_after = find_func(&after_mod, &interner, "chacha_bench")?;

    let mut ctx = RtContext::new(256);
    let n_arg = OwnedWord::int(4_096);
    let out_b = jit_before.call_func_owned(fid_before, &mut ctx, &[&n_arg])?;
    let out_a = jit_after.call_func_owned(fid_after, &mut ctx, &[&n_arg])?;
    assert_eq!(out_b.as_int(), out_a.as_int());
    ctx.heap.release(out_b)?;
    ctx.heap.release(out_a)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let (_, m_before) = measure_with_threads(|| {
        let mut c = RtContext::new(256);
        let arg = OwnedWord::int(black_box(16_384));
        let w = jit_before
            .call_func_owned(fid_before, &mut c, &[&arg])
            .unwrap_or_else(|_| OwnedWord::int(0));
        let v = w.as_int().unwrap_or(0);
        let _ = c.heap.release(w);
        assert_eq!(c.heap.live_objects(), 0);
        black_box(v)
    })?;
    let (_, m_after) = measure_with_threads(|| {
        let mut c = RtContext::new(256);
        let arg = OwnedWord::int(black_box(16_384));
        let w = jit_after
            .call_func_owned(fid_after, &mut c, &[&arg])
            .unwrap_or_else(|_| OwnedWord::int(0));
        let v = w.as_int().unwrap_or(0);
        let _ = c.heap.release(w);
        assert_eq!(c.heap.live_objects(), 0);
        black_box(v)
    })?;
    eprintln!(
        "CHACHA20_CT_EGRAPH_PMU: before_instr={} after_instr={} reduction_pct={:.2}%",
        m_before.work,
        m_after.work,
        100.0 * (1.0 - (m_after.work as f64 / m_before.work.max(1) as f64))
    );
    assert!(
        m_after.work < m_before.work,
        "expected CT e-graph to reduce retired instructions: before={} after={}",
        m_before.work,
        m_after.work
    );

    let jit_run = run_jit(&cu, &RunConfig::default(), None)?;
    assert_eq!(jit_run.live_objects, 0);
    let diff = verify_differential("chacha_ct_egraph", CHACHA_CT_SRC, &OracleConfig::default())?;
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);

    let rep = check_scaling(
        "chacha20_ct_egraph_zero_alloc",
        2_048,
        3,
        |n| (n as i64, RefCell::new(RtContext::new(256))),
        |(n, cell)| {
            let mut c = cell.borrow_mut();
            let arg = OwnedWord::int(black_box(*n));
            let w = jit_after
                .call_func_owned(fid_after, &mut c, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = c.heap.release(w);
            assert_eq!(c.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "CHACHA20_4WAY_AOT_BYTES={} SCALING={rep:?}",
        diff.aot_size_bytes
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

fn build_mixed_laws_module(
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId, FuncId, u32), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let lam_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let emit_id_reindex = |b: &mut ModuleBuilder,
                           r: zed_zir::RegionId,
                           p: zed_zir::ValueId|
     -> Result<u32, zed_zir::ZirError> {
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
        b.set_region_results(lr, &[lp[0]])?;
        let (_, lv) = b.emit_lambda(r, lr, 1, 1, &[], lam_f.clone(), sp)?;
        let (rn, rv) = b.emit_prim(r, PrimOp::Reindex, &[p, lv], map_f.clone(), sp)?;
        b.set_region_results(r, &[rv])?;
        Ok(rn.0)
    };

    let (f_cs, r_cs, p_cs) = b.begin_function(
        interner.intern("cs_keep"),
        &[ParamSpec::new(map_f.clone())],
        true,
        sp,
    )?;
    let cs_nid = emit_id_reindex(&mut b, r_cs, p_cs[0])?;

    let (f_pub, r_pub, p_pub) = b.begin_function(
        interner.intern("pub_opt"),
        &[ParamSpec::new(map_f.clone())],
        true,
        sp,
    )?;
    let pub_nid = emit_id_reindex(&mut b, r_pub, p_pub[0])?;
    b.set_entry(f_pub);

    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: vec![],
    };
    cert.digest = alpha_hash_cert(&cert, interner);

    let mut m = b.finish();
    for nid in [cs_nid, pub_nid] {
        m.remaps.push(NodeRemapInfo {
            node: NodeId(nid),
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(cert.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    m.cryptosafe_funcs.push(f_cs);
    Ok((m, f_cs, f_pub, cs_nid))
}

#[test]
fn mixed_cryptosafe_and_normal_per_function_laws_isolation() -> TestRes {
    let mut interner = Interner::new();
    let (before, f_cs, f_pub, _cs_nid) = build_mixed_laws_module(&mut interner)?;
    let cs_hash_before = alpha_hash_func(&before, f_cs, &interner)?;
    let pub_hash_before = alpha_hash_func(&before, f_pub, &interner)?;

    let out = optimize_laws(&before, &interner, &LawConfig::release())?;
    assert!(
        out.stats.rewrites_applied >= 1,
        "expected sibling normal func to optimize"
    );
    assert_eq!(out.module.cryptosafe_funcs, vec![f_cs]);
    // `@cryptosafe` function must be 100% untouched; sibling normal function IS simplified.
    assert_eq!(
        alpha_hash_func(&out.module, f_cs, &interner)?,
        cs_hash_before
    );
    assert_ne!(
        alpha_hash_func(&out.module, f_pub, &interner)?,
        pub_hash_before
    );

    let grade = replay_law_cert(
        &before,
        &out.module,
        &out.cert,
        &interner,
        &LawReplayContext::strict(),
    )?;
    assert_eq!(grade, zed_verify::Grade::Proved);
    Ok(())
}

#[test]
fn fail_closed_negative_controls_tamper_wipe_and_scaling() -> TestRes {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut interner = Interner::new();
    let (before, _f_cs, _f_pub, cs_nid) = build_mixed_laws_module(&mut interner)?;
    let ctx = LawReplayContext::strict();

    let h = alpha_hash_module(&before, &interner)?;
    let forged_step = RewriteStep {
        before: h,
        after: h,
        justification: StepJustification::Law {
            law: AlgebraLawId::IdentityReindex,
            side: None,
        },
        matched: vec![cs_nid],
    };
    let forged_cert = VerifyCert {
        initial: h,
        final_addr: h,
        steps: vec![forged_step.clone()],
    };
    assert!(matches!(
        replay_law_step(&before, &before, &forged_step, &interner, &ctx),
        Err(LawReplayError::SideConditionFailed { .. })
    ));
    assert!(matches!(
        replay_law_cert(&before, &before, &forged_cert, &interner, &ctx),
        Err(LawReplayError::SideConditionFailed { .. })
    ));

    let mut stripped = before.clone();
    stripped.cryptosafe_funcs.clear();
    let empty_cert = VerifyCert {
        initial: h,
        final_addr: h,
        steps: Vec::new(),
    };
    assert!(matches!(
        replay_law_cert(&before, &stripped, &empty_cert, &interner, &ctx),
        Err(LawReplayError::AfterHashMismatch { .. })
    ));

    // 3. E-graph CT negative control: `PublicOnly` annihilator (`x * 0 -> 0`) and `Wipe` elision refused.
    let mut eg = EGraph::new();
    let x = eg.add_secret(ENode::Var(0))?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let mul0 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, zero]))?;
    let wipe = eg.add(ENode::Unary(EUnaryOp::Wipe, mul0))?;
    let _ = eg.rebuild()?;
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let rep = sched.saturate(&mut eg, &standard_algebraic_rules())?;
    assert!(
        rep.skipped_by_guard > 0,
        "expected secret guard to block x * 0 -> 0"
    );
    assert!(
        !eg.equiv(mul0, zero)?,
        "secret class must never collapse to public 0"
    );
    assert!(eg.class_has_wipe(wipe)?, "Wipe barrier must be preserved");

    // 4. Benchkit negative controls: allocation violates ExpectZero; quadratic violates Linear.
    let alloc_rep = check_scaling(
        "neg_cryptosafe_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let quad = check_scaling(
        "neg_cryptosafe_quad",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
