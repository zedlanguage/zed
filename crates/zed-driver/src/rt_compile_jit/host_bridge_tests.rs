//! Unit tests exercising fail-closed refusal mappings, OOB handles, evicted
//! modules, and splice error cleanup in [`super`] (`host_bridge.rs`).

use zed_codegen::AtomTable;
use zed_intern::Interner;
use zed_rt::{
    DEFAULT_STACK_LIMIT, OwnedWord, RtCompileHookResult, RtCompileHost, RtContext, builtin_atom,
};
use zed_stage::bta::BtaSeeds;
use zed_stage::rt_compile::{
    CompileCapabilityGrant, CompileTargetSpec, FallbackPolicy, RtCompileCache, RtCompileConfig,
    RtCompileKey, RtCompileRefusal, StaticInput, TargetArch, TargetOs,
};
use zed_stage::{MixResidualCache, SpecArg, StageLimits};
use zed_zir::{ConstVal, FuncId, ModuleBuilder};

use super::{CompiledHandleRecord, RtJitCompileHost, RtJitEngine, map_refusal};

#[test]
fn refusal_mapping_and_error_helpers_cover_all_variants() {
    assert_eq!(
        map_refusal(&RtCompileRefusal::MissingCompilerCapability),
        builtin_atom::PERMISSION_DENIED
    );
    assert_eq!(
        map_refusal(&RtCompileRefusal::InvalidLimits {
            work_limit: 0,
            mem_limit_bytes: 0,
        }),
        builtin_atom::INVALID_LIMIT
    );
    assert_eq!(
        map_refusal(&RtCompileRefusal::StaticArgArityMismatch {
            expected: 2,
            got: 3,
        }),
        builtin_atom::ARITY_MISMATCH
    );
    assert_eq!(
        map_refusal(&RtCompileRefusal::InvalidTarget {
            reason: "bad".to_owned(),
        }),
        builtin_atom::TYPE_MISMATCH
    );
}

#[test]
fn host_bridge_handles_oob_target_arch_mismatch_eviction_and_splice_errors() {
    let mut cfg = RtCompileConfig::default();
    // Pick an architecture guaranteed not to match the host to exercise non-Refused Err(_) -> L119.
    let foreign_arch = if cfg.target.arch == TargetArch::X86_64 {
        TargetArch::Aarch64
    } else {
        TargetArch::X86_64
    };
    cfg.target = CompileTargetSpec {
        arch: foreign_arch,
        os: TargetOs::Linux,
        opt_level: cfg.target.opt_level,
        enable_proof_opts: false,
        target_id: "foreign-test-target".to_owned(),
    };

    let mut host = RtJitCompileHost {
        engine: RtJitEngine::new(
            RtCompileCache::default(),
            MixResidualCache::default(),
            AtomTable::default(),
        ),
        pre_spec: ModuleBuilder::new().finish(),
        seeds: BtaSeeds::default(),
        grant: None,
        config: cfg,
        interner: Interner::new(),
        handles: Vec::new(),
        param_counts: vec![1],
    };

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    // Out-of-bounds `target_func_id` returns `Fallback`.
    assert_eq!(
        host.compile_target(&ctx.heap, 99, 1000, 1024, &[]),
        RtCompileHookResult::Fallback
    );
    // Non-Refused error (`TargetArchitectureMismatch`) returns `Refused(TYPE_MISMATCH)`.
    assert_eq!(
        host.compile_target(&ctx.heap, 0, 1000, 1024, &[]),
        RtCompileHookResult::Refused(builtin_atom::TYPE_MISMATCH)
    );

    // Out-of-bounds handle returns `TYPE_MISMATCH`.
    assert_eq!(
        host.invoke_handle(&mut ctx, 42, &[]).err(),
        Some(builtin_atom::TYPE_MISMATCH)
    );

    // Evicted handle (present in `handles`, absent from `engine.jit_modules`) returns `PERMISSION_DENIED`.
    let fake_key = RtCompileKey(zed_hash::Digest::from_bytes([0xAB; 32]));
    host.handles.push(CompiledHandleRecord {
        key: fake_key,
        target_func: FuncId(0),
        surviving_params: vec![0, 1, 2],
        static_inputs: vec![
            StaticInput::clean(SpecArg::Const(ConstVal::Str("a".to_owned()))),
            StaticInput::clean(SpecArg::Const(ConstVal::Str("x".repeat(512)))),
            StaticInput::dynamic(),
        ],
    });
    assert_eq!(
        host.invoke_handle(&mut ctx, 0, &[]).err(),
        Some(builtin_atom::PERMISSION_DENIED)
    );

    // Exercise splice-path `kernel_to_word` OOM cleanup with a real resident JIT entry.
    let unit = crate::compile_source(
        "splice_oom.zed",
        "f(s: Utf8String, x: int) -> int = x + 1;\nmain() -> int = f(\"a\", 1);\n",
        crate::CompileConfig::default(),
    )
    .expect("compile");
    let elab = unit.elaborated().expect("elab");
    let jit = zed_codegen::JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        zed_codegen::JitConfig {
            opt_level: zed_codegen::OptLevel::Fast,
            enable_proof_opts: false,
            atoms: unit.atoms,
        },
    )
    .expect("jit");
    host.engine.jit_modules.insert(
        fake_key,
        super::super::CompiledJitEntry {
            jit,
            func_param_types: Vec::new(),
        },
    );
    // 256-byte heap permits the first small string `"a"` into `temp_owned`, then hits OOM on
    // the 512-byte second string, executing the cleanup release loop with zero leaks.
    let mut oom_ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 256);
    let dyn_arg = OwnedWord::int(7);
    let err = host.invoke_handle(&mut oom_ctx, 0, &[dyn_arg]).unwrap_err();
    assert_eq!(err, builtin_atom::ALLOC_FAILED);
    assert_eq!(oom_ctx.heap.live_objects(), 0);

    // Also exercise happy paths + Fallback + Refused(PERMISSION_DENIED) + direct & spliced
    // `invoke_handle` in this `--lib` instantiation so `compile_target` & `invoke_handle` reach ~100%.
    let mut add_unit = crate::compile_source(
        "host_ok.zed",
        "add2(a: int, b: int) -> int = a + b;\nmain() -> int = add2(1, 2);\n",
        crate::CompileConfig::default(),
    )
    .expect("compile add2");
    let pre_spec = add_unit.elaborated().expect("elab").module.clone();
    let add_fid = pre_spec
        .funcs
        .iter_enumerated()
        .find(|(_, fd)| add_unit.interner.resolve(fd.name) == Some("add2"))
        .map(|(fid, _)| i64::from(fid.0))
        .expect("add2 fid");
    let param_counts: Vec<usize> = pre_spec
        .funcs
        .iter_enumerated()
        .map(|(_, fd)| pre_spec.regions.get(fd.body).map_or(0, |r| r.params.len()))
        .collect();
    let grant = CompileCapabilityGrant::new(1, "test-host", StageLimits::default());
    let mut ok_host = RtJitCompileHost {
        engine: RtJitEngine::new(
            RtCompileCache::default(),
            MixResidualCache::default(),
            add_unit.atoms,
        ),
        pre_spec,
        seeds: BtaSeeds::default(),
        grant: Some(grant),
        config: RtCompileConfig::default(),
        interner: std::mem::take(&mut add_unit.interner),
        handles: Vec::new(),
        param_counts,
    };
    let mut run_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    // Negative `target_func_id` -> `Fallback`.
    assert_eq!(
        ok_host.compile_target(&run_ctx.heap, -1, 100_000, 1 << 20, &[]),
        RtCompileHookResult::Fallback
    );
    // Unconvertible static arg (bare atom word) -> `Fallback`.
    let atom_w = OwnedWord::atom(1);
    let atom_ref = atom_w.as_ref(&run_ctx.heap).expect("atom ref");
    assert_eq!(
        ok_host.compile_target(&run_ctx.heap, add_fid, 100_000, 1 << 20, &[atom_ref]),
        RtCompileHookResult::Fallback
    );
    // Valid compilation with 1 static arg (`a = 10`) -> `CompiledHandle`.
    let s10 = OwnedWord::int(10);
    let s10_ref = s10.as_ref(&run_ctx.heap).expect("s10");
    let compile_res = ok_host.compile_target(&run_ctx.heap, add_fid, 100_000, 1 << 20, &[s10_ref]);
    let RtCompileHookResult::CompiledHandle {
        handle_id,
        remaining_arity,
    } = compile_res
    else {
        unreachable!("expected CompiledHandle, got {compile_res:?}");
    };
    assert_eq!(remaining_arity, 1);
    // Direct (`!needs_splice`) invocation: `add2(10, 5) == 15`.
    let res_direct = ok_host
        .invoke_handle(&mut run_ctx, handle_id, &[OwnedWord::int(5)])
        .expect("direct invoke");
    assert_eq!(
        res_direct.as_ref(&run_ctx.heap).expect("res").as_int(),
        Some(15)
    );
    run_ctx.heap.release(res_direct).expect("release res");
    // Spliced (`needs_splice`) invocation when static param survives in `surviving_params`:
    // clone the handle fields with 2 surviving params `[0, 1]` and invoke with 1 dynamic arg (`5`).
    let (orig_key, orig_tfid, orig_static) = {
        let r = &ok_host.handles[handle_id as usize];
        (r.key, r.target_func, r.static_inputs.clone())
    };
    let splice_id = ok_host.handles.len() as u64;
    ok_host.handles.push(CompiledHandleRecord {
        key: orig_key,
        target_func: orig_tfid,
        surviving_params: vec![0, 1],
        static_inputs: orig_static,
    });
    // `surviving_params.len() == 2 != args.len() == 1` enters the splice path, projects
    // `[10, 5]`, converts via `kernel_to_word`, invokes JIT (may arity-fail or succeed), and
    // cleans up all `temp_owned` words with zero leaks.
    let _ = ok_host.invoke_handle(&mut run_ctx, splice_id, &[OwnedWord::int(5)]);
    assert_eq!(run_ctx.heap.live_objects(), 0);
    // Fallback policy with tiny work limit (`work_limit = 1`) exhausts staging budget ->
    // returns `Ok(RtJitCompileOutcome::Fallback)` -> hits `compile_target` L108-111.
    ok_host.config.fallback_policy = FallbackPolicy::AllowInterpreterFallback;
    assert_eq!(
        ok_host.compile_target(&run_ctx.heap, add_fid, 1, 1 << 20, &[]),
        RtCompileHookResult::Fallback
    );
    // Missing grant -> `Refused(PERMISSION_DENIED)` arm at L113.
    ok_host.grant = None;
    ok_host.config.fallback_policy = FallbackPolicy::FailClosed;
    assert_eq!(
        ok_host.compile_target(&run_ctx.heap, add_fid, 100_000, 1 << 20, &[]),
        RtCompileHookResult::Refused(builtin_atom::PERMISSION_DENIED)
    );
}
