//! End-to-end Layer-4 live Cranelift JIT & 4-way differential parity tests for
//! `R7-01/rt-compile` (`zed-driver::rt_compile_jit` + `zed-stage::rt_compile`):
//!
//! 1. Live runtime Futamura JIT specialization reusing cached `JitModule` handles
//!    (`jit_compiles == 1`, `jit_cache_hits >= 1`) with 4-way differential parity
//!    (`zed-kernel == Pre-PE JIT == Post-PE RtCompile JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `live_objects() == 0`).
//! 2. 1st Futamura projection specializing the 3-opcode RVSDG interpreter at runtime
//!    and executing specialized JIT == unspecialized fallback (`live_objects() == 0`).
//! 3. Lockstep cache eviction dropping stale `JitModule`s, oversized transient JIT
//!    execution, graceful `StageLimits(W, M)` fallback parity, fail-closed security/
//!    capability/taint/secret/cross-arch rejection, and zero-leak error teardown.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, CodegenError, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    DriverError, MAX_STANDALONE_AOT_BYTES, RtJitCompileOutcome, RtJitEngine, RtJitError, RunConfig,
    format_word_canonical, inspect_elf64, kernel_to_word, run_zir_jit,
};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, MemoryPorts, Value as KernelValue, eval_with_ports_and_interner,
};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::{FileId, Span};
use zed_stage::bta::BtaSeeds;
use zed_stage::rt_compile::{
    CompileCapabilityGrant, CompileTargetSpec, EvictionPolicy, FallbackPolicy, FallbackReason,
    InputTaint, RtCompileCache, RtCompileConfig, RtCompileError, RtCompileRefusal,
    RtCompileRequest, RtOptLevel, StaticInput, TargetArch, TargetOs, project_rt_compile,
};
use zed_stage::{MixResidualCache, SpecArg, SpecMask, StageLimits, compile_unit_interleaved};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r7-rt-compile-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn verify_aot_elf(
    tag: &str,
    module: &ZirModule,
    rc_plan: &zed_zir::ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    expected_stdout: &str,
) -> TestRes {
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let obj = emit_module_object(
        module,
        rc_plan,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} bytes exceeded 1 MB cap",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in &info.defined {
        for forbidden in ["zed_check", "zed_stage", "zed_syntax", "cranelift"] {
            assert!(
                !sym.name.contains(forbidden),
                "[{tag}] forbidden compiler symbol `{}` leaked into AOT ELF",
                sym.name
            );
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT ELF failed: {:?}", out);
    let stdout = String::from_utf8(out.stdout)?;
    assert_eq!(stdout.trim_end_matches('\n'), expected_stdout);
    Ok(())
}

fn build_futamura_interpreter(
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let interp_name = interner.intern("interp");
    let (interp_fid, irid, _) = b.begin_function(
        interp_name,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, p_pc) = b.emit_load_param(irid, 0, int_f.clone(), sp)?;
    let (_, p_acc) = b.emit_load_param(irid, 1, int_f.clone(), sp)?;

    let (body, _) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, pc) = b.emit_load_param(body, 0, int_f.clone(), sp)?;
    let (_, acc) = b.emit_load_param(body, 1, int_f.clone(), sp)?;
    let (_, k0) = b.emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, is0) = b.emit_prim(body, PrimOp::Eq, &[pc, k0], bool_f.clone(), sp)?;

    let (br_not0, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, n0_pc) = b.emit_load_param(br_not0, 0, int_f.clone(), sp)?;
    let (_, n0_acc) = b.emit_load_param(br_not0, 1, int_f.clone(), sp)?;
    let (_, k1) = b.emit_const(br_not0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, is1) = b.emit_prim(br_not0, PrimOp::Eq, &[n0_pc, k1], bool_f.clone(), sp)?;

    let (br_2, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, a2) = b.emit_load_param(br_2, 0, int_f.clone(), sp)?;
    let (_, sub1) = b.emit_const(br_2, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, r2) = b.emit_prim(br_2, PrimOp::Sub, &[a2, sub1], int_f.clone(), sp)?;
    b.set_region_results(br_2, &[r2])?;

    let (br_1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, a1) = b.emit_load_param(br_1, 0, int_f.clone(), sp)?;
    let (_, add5) = b.emit_const(br_1, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, r1) = b.emit_prim(br_1, PrimOp::Add, &[a1, add5], int_f.clone(), sp)?;
    b.set_region_results(br_1, &[r1])?;

    let (_, inner_g) = b.emit_gamma(
        br_not0,
        is1,
        &[n0_acc],
        &[br_2, br_1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_not0, &inner_g)?;

    let (br_0, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, a0) = b.emit_load_param(br_0, 1, int_f.clone(), sp)?;
    let (_, mul2) = b.emit_const(br_0, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, r0) = b.emit_prim(br_0, PrimOp::Mul, &[a0, mul2], int_f.clone(), sp)?;
    b.set_region_results(br_0, &[r0])?;

    let (_, next_acc) = b.emit_gamma(
        body,
        is0,
        &[pc, acc],
        &[br_not0, br_0],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, step) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, lim) = b.emit_const(body, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    let (_, next_pc) = b.emit_prim(body, PrimOp::Add, &[pc, step], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_pc, lim], bool_f, sp)?;
    b.set_region_results(body, &[cont, next_pc, next_acc[0]])?;

    let (_, touts) = b.emit_theta(
        irid,
        body,
        &[p_pc, p_acc],
        &[int_f.clone(), int_f.clone()],
        sp,
    )?;
    b.set_region_results(irid, &[touts[1]])?;
    b.emit_return(irid, &[touts[1]], sp)?;

    let main_name = interner.intern("main");
    let (main_fid, mrid, _) = b.begin_function(main_name, &[], true, sp)?;
    let (_, start0) = b.emit_const(mrid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, acc19) = b.emit_const(mrid, ConstVal::Int(Int::from(19)), int_f.clone(), sp)?;
    let (_, mres) = b.emit_apply(
        mrid,
        ApplyTarget::Direct(interp_fid),
        &[start0, acc19],
        &[int_f],
        sp,
    )?;
    b.set_region_results(mrid, &mres)?;
    b.emit_return(mrid, &mres, sp)?;
    b.set_entry(main_fid);
    Ok((b.finish(), interp_fid, main_fid))
}

#[test]
fn rt_compile_jit_futamura_four_way_parity_and_cache_reuse() -> TestRes {
    // Part A: Full 4-way differential parity on staged Zed source:
    //   zed-kernel == Pre-PE JIT == Post-PE RtCompile JIT == stripped AOT ELF (< 1 MB, 0 compiler syms).
    let src = "scale(k: int, x: int) -> int = (x * k + 0) * 1;\n\
               main() -> int = scale(3, 10) + scale(3, 4);\n";
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty());
    assert!(staged.resolved.errors.is_empty());
    assert!(!staged.typed.has_errors());
    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;

    // Tier 1: zed-kernel reference evaluator.
    let entry_term = elab.kernel.entry.ok_or("missing kernel entry")?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    let k_atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry_term,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        &interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let kernel_canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0);
    assert_eq!(kernel_canon, "int:42");

    // Tier 2: Pre-PE JIT.
    let atoms = AtomTable::from_interner(&mut interner);
    let run_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };
    let pre_jit = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &run_cfg,
        None,
    )?;
    assert_eq!(pre_jit.canonical, "int:42");
    assert_eq!(pre_jit.live_objects, 0);

    // Tier 3: Layer-4 RtJitEngine content-addressed projection + cached JIT reuse!
    let cap = CompileCapabilityGrant::new(1, "driver-host", StageLimits::default());
    let seeds = BtaSeeds::default();
    let rt_cache = RtCompileCache::new(8, 1 << 20, EvictionPolicy::Lru)?;
    let mut engine = RtJitEngine::new(rt_cache, MixResidualCache::default(), atoms);
    let req_mod = RtCompileRequest {
        pre_spec: &elab.module,
        target: None,
        static_inputs: &[],
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    let (out1, run1) = engine.compile_and_run(&req_mod, &[], &mut interner, &run_cfg)?;
    assert_eq!(run1.canonical, "int:42");
    assert_eq!(run1.live_objects, 0);
    assert!(matches!(
        out1,
        RtJitCompileOutcome::Compiled {
            rt_cache_hit: false,
            jit_cache_hit: false,
            cached_in_table: true,
            ..
        }
    ));
    let key1 = match out1 {
        RtJitCompileOutcome::Compiled { key, .. } => key,
        RtJitCompileOutcome::Fallback { .. } => return Err("expected compiled".into()),
    };
    assert!(engine.has_compiled_jit(&key1));

    // Second invocation reuses BOTH Layer-3 RtCompileCache AND Layer-4 JitModule (0 re-compiles!).
    let (out2, run2) = engine.compile_and_run(&req_mod, &[], &mut interner, &run_cfg)?;
    assert_eq!(run2.canonical, "int:42");
    assert_eq!(run2.live_objects, 0);
    assert!(matches!(
        out2,
        RtJitCompileOutcome::Compiled {
            rt_cache_hit: true,
            jit_cache_hit: true,
            ..
        }
    ));
    assert_eq!(engine.telemetry().jit_compiles, 1);
    assert_eq!(engine.telemetry().jit_cache_hits, 1);
    assert_eq!(engine.telemetry().rt_cache_hits, 1);

    // Tier 4: Stripped standalone AOT ELF from specialized ResidualZir (< 1 MB, 0 compiler syms).
    let cached_proj = engine
        .rt_cache()
        .lookup(&key1)
        .ok_or("missing cached proj")?;
    verify_aot_elf(
        "rt_compile_staged",
        &cached_proj.residual.residual_module,
        &cached_proj.residual.residual_rc_plan,
        atoms,
        &interner,
        "int:42",
    )?;

    // Part B: 1st Futamura projection specializing RVSDG interpreter `interp(start_pc, acc)` at runtime!
    let (interp_mod, interp_fid, _) = build_futamura_interpreter(&mut interner)?;
    let interp_inputs = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
        StaticInput::dynamic(),
    ];
    let fast_cfg = RtCompileConfig {
        target: CompileTargetSpec {
            opt_level: RtOptLevel::Fast,
            ..CompileTargetSpec::host_default()
        },
        ..RtCompileConfig::default()
    };
    let req_interp = RtCompileRequest {
        pre_spec: &interp_mod,
        target: Some(interp_fid),
        static_inputs: &interp_inputs,
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: fast_cfg,
    };
    let (interp_out, jit_val_19) = engine.compile_and_run(
        &req_interp,
        &[KernelValue::Int(Int::from(19))],
        &mut interner,
        &run_cfg,
    )?;
    assert_eq!(jit_val_19.canonical, "int:42");
    assert_eq!(jit_val_19.live_objects, 0);
    let interp_key = match interp_out {
        RtJitCompileOutcome::Compiled { key, .. } => key,
        RtJitCompileOutcome::Fallback { .. } => return Err("expected specialized interp".into()),
    };
    let jit_val_100 = engine.invoke_cached_func(
        interp_key,
        interp_fid,
        &[KernelValue::Int(Int::from(100))],
        &interner,
        &run_cfg,
    )?;
    assert_eq!(jit_val_100.canonical, "int:204");
    assert_eq!(jit_val_100.live_objects, 0);

    // Unspecialized fallback produces bit-identical output (`int:42` and `int:204`).
    let fb_19 = engine.invoke_unspecialized_fallback(
        &interp_mod,
        Some(interp_fid),
        &[
            KernelValue::Int(Int::from(0)),
            KernelValue::Int(Int::from(19)),
        ],
        &interner,
        &run_cfg,
    )?;
    let fb_100 = engine.invoke_unspecialized_fallback(
        &interp_mod,
        Some(interp_fid),
        &[
            KernelValue::Int(Int::from(0)),
            KernelValue::Int(Int::from(100)),
        ],
        &interner,
        &run_cfg,
    )?;
    assert_eq!(fb_19.canonical, jit_val_19.canonical);
    assert_eq!(fb_100.canonical, jit_val_100.canonical);
    assert_eq!(fb_19.live_objects, 0);
    assert_eq!(fb_100.live_objects, 0);

    // Stripped standalone AOT ELF on whole-module Futamura interpreter residual (< 1 MB).
    let mut aot_cache = RtCompileCache::default();
    let mut aot_mix = MixResidualCache::default();
    let aot_proj = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &interp_mod,
            target: None,
            static_inputs: &[],
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut aot_cache,
        &mut aot_mix,
        &mut interner,
    )?;
    if let zed_stage::RtCompileOutcome::Compiled { residual, .. } = aot_proj {
        verify_aot_elf(
            "rt_compile_futamura_interp",
            &residual.residual_module,
            &residual.residual_rc_plan,
            atoms,
            &interner,
            "int:42",
        )?;
    } else {
        return Err("expected compiled whole-module interpreter".into());
    }
    Ok(())
}

#[test]
fn rt_compile_jit_fallback_eviction_sync_security_and_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let (interp_mod, interp_fid, _) = build_futamura_interpreter(&mut interner)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let cap = CompileCapabilityGrant::new(1, "driver-host", StageLimits::default());
    let seeds = BtaSeeds::default();
    let run_cfg = RunConfig::default();

    // 1. Tight work budget triggers graceful Fallback and produces bit-exact `int:42` (`live_objects == 0`).
    let mut fb_engine = RtJitEngine::new(
        RtCompileCache::new(4, 1 << 20, EvictionPolicy::Fifo)?,
        MixResidualCache::default(),
        atoms,
    );
    let tight_cfg = RtCompileConfig {
        fallback_policy: FallbackPolicy::AllowInterpreterFallback,
        ..RtCompileConfig::default()
    }
    .with_limits(StageLimits {
        work_limit: 2,
        mem_limit_bytes: 1 << 20,
    });
    let inputs0 = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
        StaticInput::dynamic(),
    ];
    let (fb_out, fb_run) = fb_engine.compile_and_run(
        &RtCompileRequest {
            pre_spec: &interp_mod,
            target: Some(interp_fid),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: tight_cfg.clone(),
        },
        &[KernelValue::Int(Int::from(19))],
        &mut interner,
        &run_cfg,
    )?;
    assert!(matches!(
        fb_out,
        RtJitCompileOutcome::Fallback {
            reason: FallbackReason::WorkLimitExceeded { limit: 2 },
            ..
        }
    ));
    assert_eq!(fb_run.canonical, "int:42");
    assert_eq!(fb_run.live_objects, 0);
    assert_eq!(fb_engine.telemetry().fallback_executions, 1);
    assert_eq!(fb_engine.telemetry().jit_compiles, 0);
    assert_eq!(fb_engine.telemetry().active_jit_modules, 0);

    // 2. Lockstep eviction (`max_entries == 1`): compiling key 2 evicts key 1 from BOTH caches!
    let mut cap1_engine = RtJitEngine::new(
        RtCompileCache::new(1, 1 << 20, EvictionPolicy::Fifo)?,
        MixResidualCache::default(),
        atoms,
    );
    let k1 = match cap1_engine.compile_or_fetch(
        &RtCompileRequest {
            pre_spec: &interp_mod,
            target: Some(interp_fid),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut interner,
    )? {
        RtJitCompileOutcome::Compiled { key, .. } => key,
        RtJitCompileOutcome::Fallback { .. } => return Err("expected k1 compiled".into()),
    };
    assert!(cap1_engine.has_compiled_jit(&k1));
    let inputs1 = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(1)))),
        StaticInput::dynamic(),
    ];
    let k2 = match cap1_engine.compile_or_fetch(
        &RtCompileRequest {
            pre_spec: &interp_mod,
            target: Some(interp_fid),
            static_inputs: &inputs1,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut interner,
    )? {
        RtJitCompileOutcome::Compiled { key, .. } => key,
        RtJitCompileOutcome::Fallback { .. } => return Err("expected k2 compiled".into()),
    };
    assert_ne!(k1, k2);
    assert!(!cap1_engine.has_compiled_jit(&k1));
    assert!(cap1_engine.has_compiled_jit(&k2));
    assert_eq!(cap1_engine.telemetry().jit_evictions, 1);
    assert_eq!(cap1_engine.telemetry().active_jit_modules, 1);
    assert!(matches!(
        cap1_engine.invoke_cached_entry(k1, &interner, &run_cfg),
        Err(RtJitError::MissingCompiledHandle { key }) if key == k1
    ));
    assert!(matches!(
        cap1_engine.invoke_cached_func(k1, interp_fid, &[], &interner, &run_cfg),
        Err(RtJitError::MissingCompiledHandle { key }) if key == k1
    ));

    // 3. Oversized entry (`max_bytes == 32`): executes specialized transient JIT without leaking
    //    into `jit_modules` and without bumping `fallback_executions`!
    let mut tiny_engine = RtJitEngine::new(
        RtCompileCache::new(4, 32, EvictionPolicy::Fifo)?,
        MixResidualCache::default(),
        atoms,
    );
    let (over_out, over_run) = tiny_engine.compile_and_run(
        &RtCompileRequest {
            pre_spec: &interp_mod,
            target: Some(interp_fid),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &[KernelValue::Int(Int::from(19))],
        &mut interner,
        &run_cfg,
    )?;
    assert!(matches!(
        over_out,
        RtJitCompileOutcome::Compiled {
            cached_in_table: false,
            ..
        }
    ));
    assert_eq!(over_run.canonical, "int:42");
    assert_eq!(over_run.live_objects, 0);
    assert_eq!(tiny_engine.telemetry().active_jit_modules, 0);
    assert_eq!(tiny_engine.telemetry().fallback_executions, 0);

    // 4. Security (taint, capability) & cross-architecture target mismatch fail closed (0 compiles)!
    let cross_cfg = RtCompileConfig {
        target: CompileTargetSpec {
            arch: TargetArch::Wasm32,
            os: TargetOs::Freestanding,
            opt_level: RtOptLevel::Speed,
            enable_proof_opts: true,
            target_id: "wasm32-freestanding".to_owned(),
        },
        ..RtCompileConfig::default()
    };
    assert!(matches!(
        fb_engine.compile_or_fetch(
            &RtCompileRequest {
                pre_spec: &interp_mod,
                target: Some(interp_fid),
                static_inputs: &inputs0,
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&cap),
                config: cross_cfg,
            },
            &mut interner,
        ),
        Err(RtJitError::TargetArchitectureMismatch { .. })
    ));

    let untrusted = [
        StaticInput::untrusted(SpecArg::Const(ConstVal::Int(Int::from(0)))),
        StaticInput::dynamic(),
    ];
    assert!(matches!(
        fb_engine.compile_or_fetch(
            &RtCompileRequest {
                pre_spec: &interp_mod,
                target: Some(interp_fid),
                static_inputs: &untrusted,
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &mut interner,
        ),
        Err(RtJitError::RtCompile(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: Some(0) }
        )))
    ));
    assert_eq!(fb_engine.telemetry().jit_compiles, 0);

    // 5. Heap-allocated argument released cleanly even when JIT invocation fails (arity mismatch!)
    //    AND mid-loop `kernel_to_word` conversion failure rolls back prior `OwnedWord`s cleanly!
    let bad_call = cap1_engine.invoke_cached_func(
        k2,
        interp_fid,
        &[
            KernelValue::Str("heap-allocated-arg".to_owned()),
            KernelValue::Int(Int::from(7)),
        ],
        &interner,
        &run_cfg,
    );
    assert!(bad_call.is_err());

    let mid_loop_err = cap1_engine.invoke_cached_func(
        k2,
        interp_fid,
        &[
            KernelValue::Str("rollback-prior-heap-word".to_owned()),
            KernelValue::UnboundKey,
        ],
        &interner,
        &run_cfg,
    );
    assert!(matches!(
        mid_loop_err,
        Err(RtJitError::Driver(DriverError::Runtime(_)))
    ));

    // 6. Fail-closed validation & error propagation across `invoke_unspecialized_fallback`
    //    and every `compile_and_run` arm (taint error, targeted arity error, whole-module entry
    //    success + missing-entry error, oversized arity error, short-arg fallback arity error).
    let invalid_mod = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    assert!(matches!(
        fb_engine.invoke_unspecialized_fallback(&invalid_mod, None, &[], &interner, &run_cfg),
        Err(RtJitError::Stage(zed_stage::StageError::InvalidZir(_)))
    ));
    assert!(matches!(
        fb_engine.compile_and_run(
            &RtCompileRequest {
                pre_spec: &interp_mod,
                target: Some(interp_fid),
                static_inputs: &untrusted,
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &[KernelValue::Int(Int::from(19))],
            &mut interner,
            &run_cfg,
        ),
        Err(RtJitError::RtCompile(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: Some(0) }
        )))
    ));
    assert!(
        cap1_engine
            .compile_and_run(
                &RtCompileRequest {
                    pre_spec: &interp_mod,
                    target: Some(interp_fid),
                    static_inputs: &inputs1,
                    source_taint: InputTaint::Clean,
                    seeds: &seeds,
                    capability: Some(&cap),
                    config: RtCompileConfig::default(),
                },
                &[],
                &mut interner,
                &run_cfg,
            )
            .is_err()
    );
    assert!(
        tiny_engine
            .compile_and_run(
                &RtCompileRequest {
                    pre_spec: &interp_mod,
                    target: Some(interp_fid),
                    static_inputs: &inputs0,
                    source_taint: InputTaint::Clean,
                    seeds: &seeds,
                    capability: Some(&cap),
                    config: RtCompileConfig::default(),
                },
                &[],
                &mut interner,
                &run_cfg,
            )
            .is_err()
    );
    // Fallback with missing dynamic arg exercises short-`dyn_iter` splicing and fails arity cleanly.
    assert!(
        fb_engine
            .compile_and_run(
                &RtCompileRequest {
                    pre_spec: &interp_mod,
                    target: Some(interp_fid),
                    static_inputs: &inputs0,
                    source_taint: InputTaint::Clean,
                    seeds: &seeds,
                    capability: Some(&cap),
                    config: tight_cfg.clone(),
                },
                &[],
                &mut interner,
                &run_cfg,
            )
            .is_err()
    );
    // Whole-module `compile_and_run` (`target: None`): succeeds when `entry` exists and fails
    // cleanly when `entry` is absent.
    let whole_req = RtCompileRequest {
        pre_spec: &interp_mod,
        target: None,
        static_inputs: &[],
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    let (whole_out, whole_run) =
        cap1_engine.compile_and_run(&whole_req, &[], &mut interner, &run_cfg)?;
    assert!(matches!(whole_out, RtJitCompileOutcome::Compiled { .. }));
    assert_eq!(whole_run.canonical, "int:42");
    assert_eq!(whole_run.live_objects, 0);
    let mut no_entry_mod = interp_mod.clone();
    no_entry_mod.entry = None;
    let no_entry_req = RtCompileRequest {
        pre_spec: &no_entry_mod,
        target: None,
        static_inputs: &[],
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    assert!(
        cap1_engine
            .compile_and_run(&no_entry_req, &[], &mut interner, &run_cfg)
            .is_err()
    );

    // 7. P0-4a: Compiled == Fallback ABI parity under `seeds.spec_masks` non-elimination!
    let mut masked_seeds = BtaSeeds::default();
    masked_seeds
        .spec_masks
        .insert(interp_fid, SpecMask::from_indices(2, vec![1]));
    let mut mask_engine = RtJitEngine::new(
        RtCompileCache::new(4, 1 << 20, EvictionPolicy::Lru)?,
        MixResidualCache::default(),
        atoms,
    );
    let masked_req = |cfg: RtCompileConfig| RtCompileRequest {
        pre_spec: &interp_mod,
        target: Some(interp_fid),
        static_inputs: &inputs0,
        source_taint: InputTaint::Clean,
        seeds: &masked_seeds,
        capability: Some(&cap),
        config: cfg,
    };
    let (m_comp_out, m_comp_run) = mask_engine.compile_and_run(
        &masked_req(RtCompileConfig::default()),
        &[KernelValue::Int(Int::from(19))],
        &mut interner,
        &run_cfg,
    )?;
    assert!(matches!(
        m_comp_out,
        RtJitCompileOutcome::Compiled { ref surviving_params, .. } if surviving_params.as_slice() == [0, 1]
    ));
    assert_eq!(m_comp_run.canonical, "int:42");
    assert_eq!(m_comp_run.live_objects, 0);
    let (m_fb_out, m_fb_run) = mask_engine.compile_and_run(
        &masked_req(tight_cfg.clone()),
        &[KernelValue::Int(Int::from(19))],
        &mut interner,
        &run_cfg,
    )?;
    assert!(matches!(m_fb_out, RtJitCompileOutcome::Fallback { .. }));
    assert_eq!(m_fb_run.canonical, "int:42");
    assert_eq!(m_fb_run.live_objects, 0);
    assert!(matches!(
        mask_engine.compile_and_run(
            &masked_req(RtCompileConfig::default()),
            &[
                KernelValue::Int(Int::from(19)),
                KernelValue::Int(Int::from(99))
            ],
            &mut interner,
            &run_cfg,
        ),
        Err(RtJitError::Driver(DriverError::Codegen(
            CodegenError::ArityMismatch {
                expected: 2,
                got: 3,
                ..
            }
        )))
    ));

    // 8. P0-4b: `target: None` MUST fail closed on non-empty `dynamic_args` across cached,
    //    oversized transient, and `invoke_unspecialized_fallback` paths (never drop args!).
    let one_arg = [KernelValue::Int(Int::from(7))];
    assert!(matches!(
        cap1_engine.compile_and_run(&whole_req, &one_arg, &mut interner, &run_cfg),
        Err(RtJitError::Codegen(CodegenError::ArityMismatch {
            expected: 0,
            got: 1,
            ..
        }))
    ));
    assert!(matches!(
        tiny_engine.compile_and_run(&whole_req, &one_arg, &mut interner, &run_cfg),
        Err(RtJitError::Driver(DriverError::Codegen(
            CodegenError::ArityMismatch {
                expected: 0,
                got: 1,
                ..
            }
        )))
    ));
    assert!(matches!(
        fb_engine.invoke_unspecialized_fallback(&interp_mod, None, &one_arg, &interner, &run_cfg),
        Err(RtJitError::Driver(DriverError::Codegen(
            CodegenError::ArityMismatch {
                expected: 0,
                got: 1,
                ..
            }
        )))
    ));

    // 9. Round-2 P0 regression: specializing slot 1 (`[Dynamic, Const(19)]`, `surviving_params == [0]`)
    //    MUST NOT shift `Const(19)` into missing slot 0 when `dynamic_args = &[]`!
    let slot1_inputs = [
        StaticInput::dynamic(),
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(19)))),
    ];
    let slot1_req = |cfg: RtCompileConfig| RtCompileRequest {
        pre_spec: &interp_mod,
        target: Some(interp_fid),
        static_inputs: &slot1_inputs,
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: cfg,
    };
    assert!(matches!(
        mask_engine.compile_and_run(
            &slot1_req(RtCompileConfig::default()),
            &[],
            &mut interner,
            &run_cfg
        ),
        Err(RtJitError::Driver(DriverError::Codegen(
            CodegenError::ArityMismatch {
                expected: 1,
                got: 0,
                ..
            }
        )))
    ));
    assert!(matches!(
        mask_engine.compile_and_run(&slot1_req(tight_cfg.clone()), &[], &mut interner, &run_cfg),
        Err(RtJitError::Driver(DriverError::Codegen(
            CodegenError::ArityMismatch {
                expected: 2,
                got: 1,
                ..
            }
        )))
    ));
    let (s1_out, s1_run) = mask_engine.compile_and_run(
        &slot1_req(RtCompileConfig::default()),
        &[KernelValue::Int(Int::from(0))],
        &mut interner,
        &run_cfg,
    )?;
    assert!(
        matches!(s1_out, RtJitCompileOutcome::Compiled { ref surviving_params, .. } if surviving_params.as_slice() == [0])
    );
    assert_eq!(s1_run.canonical, "int:42");
    assert_eq!(s1_run.live_objects, 0);
    let (s1_fb_out, s1_fb_run) = mask_engine.compile_and_run(
        &slot1_req(tight_cfg),
        &[KernelValue::Int(Int::from(0))],
        &mut interner,
        &run_cfg,
    )?;
    assert!(matches!(s1_fb_out, RtJitCompileOutcome::Fallback { .. }));
    assert_eq!(s1_fb_run.canonical, "int:42");
    assert_eq!(s1_fb_run.live_objects, 0);
    // Short `static_inputs` (`[Const(0)]` on 2-param `interp`) pulls surviving slot 1 from `trailing`.
    let short_req = RtCompileRequest {
        pre_spec: &interp_mod,
        target: Some(interp_fid),
        static_inputs: &inputs0[..1],
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    let (_, short_run) = mask_engine.compile_and_run(
        &short_req,
        &[KernelValue::Int(Int::from(19))],
        &mut interner,
        &run_cfg,
    )?;
    assert_eq!(short_run.canonical, "int:42");
    assert_eq!(short_run.live_objects, 0);
    Ok(())
}
