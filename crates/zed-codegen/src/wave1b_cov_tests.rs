//! Comprehensive behavioral & negative-control coverage tests for Wave 1B
//! `zed-codegen` modules (`ssa_reactive`, `ssa_resource`, `ssa_rpc_split`,
//! `ssa_vec_backends`, `isa_gate`, `ssa_par_fork`, `c_lib_build`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cranelift_codegen::ir::{InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ConstVal, CpuTierSpec, DagChunkMeta, DagScheduleEmitSpec, EdgeFact, ForkMode, FuncId, JoinMode,
    ModuleBuilder, ParForkEmitSpec, RegionKind, TargetArch, WorkQuantum, ZirModule, ZirType,
    cpu_feat, plan_module_rc,
};

use crate::abi_dual::AbiBoundaryKind;
use crate::abi_map::{AtomTable, ConstBlobPool, SsaVal, ValRepr, declare_rt_symbols, make_sig};
use crate::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, ApproxMathOp, BilinearKernelKind, PolyEvalScheme,
    RemezFuncKind, RemezSpec, plan_bilinear_kernel, select_remez_plan,
};
use crate::c_abi::{AbiStandard, CAbiTarget, CPrim, CTypeArena};
use crate::ffi_export::c_lib_build::{CLibraryConfig, audit_shared_library_bytes, build_c_library};
use crate::ffi_export::{ExportFnSpec, ExportKind, ExportModuleSpec, ExportReturnMode};
use crate::proof_opts::analyze_module_opts;
use crate::quant_simd::{
    FixedBinOp, FixedFormat, FixedOverflowMode, LutQuantFormat, QuantKernelOp, QuantKernelPlan,
};
use crate::simd::{SimdElem, SimdKernelOp, SimdKernelPlan};
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx};
use crate::ssa_lower_ext::LowerExtState;
use crate::ssa_lower_fuel::ledger::FuelRcLedger;
use crate::ssa_par_fork::{
    audit_module_par_forks, ensure_par_fork_parity, par_fork_rt_err, verify_par_fork_worker_parity,
};
use crate::ssa_reactive::{
    emit_memo_checkpoint_lookup, emit_memo_checkpoint_store, emit_reactive_lut_object,
    emit_retained_port_wave, emit_static_lut_lookup,
};
use crate::ssa_resource::{
    ResourceNativeJit, emit_resource_acquire, emit_resource_close, emit_resource_is_closed,
    emit_resource_on_error, emit_resource_stats,
};
use crate::ssa_rpc_split::{
    RpcDecodeSpec, RpcNativeClientJit, emit_rpc_call, emit_rpc_frame_decode, emit_rpc_frame_encode,
    map_rpc_rt_err,
};
use crate::ssa_share::ShareLowerIndex;
use crate::ssa_vec_backends::{
    BackendKernelBundle, X86IsaTier, active_x86_isa_tier, compile_gated_approx_kernel,
    compile_gated_quant_kernel, compile_gated_simd_kernel, niche_boundary_fast_check,
    validate_isa_tier_for_mask, validate_simd_isa_gate, verify_dual_strategy_and_emit_clif,
};
use crate::strategy::TargetKind;
use crate::{
    AotConfig, JitConfig, JitModule, OptLevel, emit_module_object_with_backends, host_isa,
};

type TestRes = Result<(), Box<dyn Error>>;
static W1B_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_cg_w1b_{tag}_{}_{}",
            std::process::id(),
            W1B_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn minimal_int_module(
    name: &str,
    val: i64,
    cryptosafe: bool,
) -> Result<(Interner, ZirModule), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern(name), &[], true, sp)?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(
        body,
        ConstVal::Int(Int::from(val)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(body, &[c])?;
    let mut m = b.finish();
    if cryptosafe {
        m.cryptosafe_funcs.push(fid);
    }
    Ok((interner, m))
}

#[test]
fn ssa_emit_helpers_reactive_resource_rpc_lower_cleanly_to_object() -> TestRes {
    let (_, zir) = minimal_int_module("main", 7, false)?;
    let rc = plan_module_rc(&zir)?;
    let opt = analyze_module_opts(&zir, &rc, true);
    let isa = host_isa(OptLevel::Fast)?;
    let obj_builder = ObjectBuilder::new(isa, "w1b_ssa_helpers", default_libcall_names())?;
    let mut clif = ObjectModule::new(obj_builder);
    let rt = declare_rt_symbols(&mut clif)?;
    let share = ShareLowerIndex::build(&zir, None, false)?;
    let rest_funcs = FastHashMap::default();
    let ext = LowerExtState::build(&zir, &rc, &opt, &rest_funcs, None, &mut clif)?;
    let par_bool = crate::ssa_ctrl::ssa_lower_par_bool::declare_par_bool_thunks(
        &zir,
        &opt,
        &mut clif,
        crate::strategy::ParLowering::default(),
    )?;
    let sig = make_sig(&clif, &[types::I64], &[types::I64]);
    let probe_fid = clif.declare_function("w1b_probe", Linkage::Export, &sig)?;
    let mut fctx = clif.make_context();
    fctx.func.signature = sig;

    let mut mctx = LowerModuleCtx {
        wavefront_2d_families: Default::default(),
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
        zir: &zir,
        rc: &rc,
        opt: &opt,
        share,
        clif: &mut clif,
        rt,
        atoms: AtomTable::default(),
        atoms_ptr: 0,
        atoms_data: None,
        funcs: DenseMap::new(),
        rest_funcs,
        lambdas: FastHashMap::default(),
        blobs: ConstBlobPool::default(),
        names: None,
        record_debug: false,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
        val_uses: vec![0; zir.values.len()],
        clif_dump: None,
        inspect_capture: None,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(zir.values.len()),
        ext,
        par_bool,
        slp: Default::default(),
    };

    let mut fb_ctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut fctx.func, &mut fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let ctx_val = builder.block_params(entry)[0];
        let mut fl = FuncLowerCtx {
            mctx: &mut mctx,
            builder,
            ctx_val,
            val_map: FuncValMap::with_len(zir.values.len()),
            tail_loop: None,
            restitute_mask: None,
            rc_ledger: FuelRcLedger::default(),
        };
        let i0 = fl.builder.ins().iconst(types::I64, 0);
        let i1 = fl.builder.ins().iconst(types::I64, 1);
        let b1 = fl.builder.ins().iconst(types::I8, 1);
        let u32_1 = fl.builder.ins().iconst(types::I32, 1);

        // ssa_reactive: both SsaVal::I64 and boxed SsaVal::Word index paths + memo + wave
        let lut_a =
            emit_static_lut_lookup(&mut fl, &[10, 20, 30], SsaVal::I64(i1), ValRepr::UnboxedI64)?;
        let lut_b =
            emit_static_lut_lookup(&mut fl, &[40, 50], SsaVal::Word(i0, i1), ValRepr::BoxedWord)?;
        let (_mv, _hit) = emit_memo_checkpoint_lookup(&mut fl, i0, 7, lut_a, ValRepr::UnboxedI64);
        let _st = emit_memo_checkpoint_store(&mut fl, i0, 7, lut_a, lut_b, 0);
        let (_w_out, _w_kind) = emit_retained_port_wave(&mut fl, i0, i1, i0, i0, i1, i1);

        // ssa_resource: all 5 SSA lowering helpers
        let res_w = emit_resource_acquire(&mut fl, i1, i1, SsaVal::Unit, b1);
        let _closed_b = emit_resource_close(&mut fl, res_w);
        let _err_b = emit_resource_on_error(&mut fl, res_w, u32_1);
        let _is_c = emit_resource_is_closed(&mut fl, res_w);
        let _stat_v = emit_resource_stats(&mut fl, u32_1);

        // ssa_rpc_split: all 3 SSA lowering helpers
        let frame_w =
            emit_rpc_frame_encode(&mut fl, b1, i1, SsaVal::Unit, SsaVal::Unit, SsaVal::Unit);
        let _dec_w =
            emit_rpc_frame_decode(&mut fl, b1, SsaVal::Unit, SsaVal::Unit, i0, frame_w, b1);
        let _call_w = emit_rpc_call(&mut fl, SsaVal::Unit, SsaVal::Unit, SsaVal::Unit, b1);

        fl.builder.ins().return_(&[i0]);
        fl.builder.finalize(fl.mctx.clif.target_config());
    }
    let clif_text = fctx.func.display().to_string();
    assert!(clif_text.contains("call fn"));
    clif.define_function(probe_fid, &mut fctx)?;
    let obj_bytes = clif.finish().emit()?;
    assert!(obj_bytes.starts_with(b"\x7fELF"));

    // Also exercise ResourceNativeJit & RpcNativeClientJit + emit_reactive_lut_object
    let rjit = ResourceNativeJit::compile(OptLevel::Fast)?;
    let mut rt_ctx = RtContext::default();
    let ok_w = rjit.run_early_return(&mut rt_ctx, 55, false);
    assert_eq!(ok_w.as_int(), Some(55));
    let fail_w = rjit.run_early_return(&mut rt_ctx, 55, true);
    assert_eq!(fail_w.as_atom(), Some(zed_rt::builtin_atom::TIMEOUT));
    assert_eq!(rjit.run_resource_batch(&mut rt_ctx, 5), 9);
    assert_eq!(rt_ctx.heap.live_objects(), 0);

    let rpc_jit = RpcNativeClientJit::compile(OptLevel::Fast)?;
    let digest = rt_ctx.heap.alloc_rope_str_owned(&"a".repeat(64))?;
    let route = rt_ctx.heap.alloc_rope_str_owned("/ping")?;
    let payload = rt_ctx.heap.alloc_rope_str_owned("hello")?;
    let frame = rpc_jit.encode_frame_owned(&mut rt_ctx, 1, 1, &digest, &route, &payload)?;
    let dec = rpc_jit.decode_frame_owned(
        &mut rt_ctx,
        RpcDecodeSpec {
            expected_kind: 1,
            last_nonce: 0,
            as_utf8: true,
        },
        &digest,
        &route,
        &frame,
    )?;
    assert!(dec.tag() == zed_rt::tag::HEAP_PTR || dec.is_small_str() || dec.as_atom().is_some());
    let no_transport = rpc_jit.call_rpc_owned(&mut rt_ctx, &route, &digest, &payload, true)?;
    assert!(no_transport.as_atom().is_some());
    for w in [digest, route, payload, frame, dec, no_transport] {
        rt_ctx.heap.release(w)?;
    }
    assert_eq!(rt_ctx.heap.live_objects(), 0);
    assert_eq!(
        emit_reactive_lut_object("lut_a", &[1, 2], 1, OptLevel::Fast)?.entries,
        2
    );
    let _mapped_err = map_rpc_rt_err(zed_rt::RtError::NotHeapPtr { tag: 0 });
    Ok(())
}

#[test]
fn vec_backends_isa_gate_jit_aot_and_error_edges() -> TestRes {
    assert_eq!(X86IsaTier::V4Plus.target_kind(), TargetKind::X86_64Avx512);
    assert_eq!(
        X86IsaTier::BaselineSse2.target_kind(),
        TargetKind::X86_64Avx2
    );
    let host_mask = zed_rt::host_cpu_feature_mask();
    let tier = active_x86_isa_tier(host_mask);

    // Invalid plans exercising map_simd_err, map_quant_err, map_approx_err, map_dual_err
    let mut bad_simd = SimdKernelPlan::new(
        "ok_simd",
        TargetKind::X86_64Avx2,
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::I64,
        },
        false,
        true,
    )?;
    bad_simd.symbol.clear();
    assert!(validate_simd_isa_gate(&bad_simd, X86IsaTier::BaselineSse2, cpu_feat::SSE2).is_err());
    assert!(compile_gated_simd_kernel(&bad_simd, OptLevel::Fast, tier, host_mask).is_err());
    assert!(validate_isa_tier_for_mask(X86IsaTier::V4Plus, cpu_feat::SSE2).is_err());

    let mut bad_quant = QuantKernelPlan::new(
        "ok_quant",
        TargetKind::X86_64Avx2,
        QuantKernelOp::FixedSimdBinOp {
            format: FixedFormat::Q1_15,
            op: FixedBinOp::Add,
            overflow: FixedOverflowMode::WrappingExact,
        },
        true,
        true,
    )?;
    let ok_quant = bad_quant.clone();
    bad_quant.symbol.clear();
    assert!(compile_gated_quant_kernel(&bad_quant, OptLevel::Fast, tier, host_mask).is_err());
    let lut_quant = QuantKernelPlan::new(
        "ok_lut_q",
        TargetKind::X86_64Avx2,
        QuantKernelOp::QuantLutDot {
            format: LutQuantFormat::I4,
        },
        false,
        true,
    )?;
    assert!(
        compile_gated_quant_kernel(
            &lut_quant,
            OptLevel::Fast,
            X86IsaTier::BaselineSse2,
            cpu_feat::SSE2
        )
        .is_err()
    );
    assert!(
        compile_gated_quant_kernel(
            &ok_quant,
            OptLevel::Fast,
            X86IsaTier::V4Plus,
            cpu_feat::SSE2
        )
        .is_err()
    );

    let mut bad_approx = select_remez_plan(
        "ok_rem",
        RemezSpec {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: ApproxDomain::new(-0.2, 0.2)?,
            budget: ApproxBudget::Abs(1e-3),
            scheme: PolyEvalScheme::Estrin,
        },
        TargetKind::X86_64Avx2,
        false,
    )?;
    let ok_approx = bad_approx.clone();
    bad_approx.symbol.clear();
    assert!(
        compile_gated_approx_kernel(&bad_approx, OptLevel::Fast, tier, host_mask, false).is_err()
    );
    assert!(
        compile_gated_approx_kernel(&ok_approx, OptLevel::Fast, tier, host_mask, true).is_err()
    );
    assert!(
        compile_gated_approx_kernel(
            &ok_approx,
            OptLevel::Fast,
            X86IsaTier::V4Plus,
            cpu_feat::SSE2,
            false
        )
        .is_err()
    );

    // Strict IEEE float bilinear without @approx rejected
    let mut bad_bil = plan_bilinear_kernel(
        "bad_strassen",
        BilinearKernelKind::StrassenWinograd2x2F64,
        TargetKind::X86_64Avx2,
        true,
        false,
    )?;
    if let ApproxMathOp::Bilinear { approx_opt_in, .. } = &mut bad_bil.op {
        *approx_opt_in = false;
    }

    let (_, mut zir) = minimal_int_module("main", 9, false)?;
    zir.cpu_tiers
        .push(CpuTierSpec::from_name("baseline", TargetArch::X86_64)?);
    let rc = plan_module_rc(&zir)?;
    let ok_simd = SimdKernelPlan::new(
        "w1b_simd_i64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::I64,
        },
        false,
        true,
    )?;
    let ok_bil = plan_bilinear_kernel(
        "w1b_bil_i64",
        BilinearKernelKind::GaussComplexI64,
        TargetKind::X86_64Avx2,
        false,
        true,
    )?;
    let mut poly = FastHashSet::default();
    poly.insert(FuncId(0));
    let bundle = BackendKernelBundle {
        simd_plans: vec![ok_simd.clone()],
        quant_plans: vec![ok_quant],
        approx_plans: vec![ok_approx, ok_bil],
        requested_isa_tier: Some(X86IsaTier::BaselineSse2),
        feature_mask_override: Some(cpu_feat::SSE2),
        no_speculate: true,
        polymorphic_funcs: poly.clone(),
        ..BackendKernelBundle::default()
    };
    let jit = JitModule::compile_with_backends(&zir, &rc, JitConfig::default(), &bundle)?;
    assert_eq!(jit.vec_backend_summary().simd_kernels_lowered, 1);
    let (aot_obj, aot_sum) =
        emit_module_object_with_backends(&zir, &rc, None, None, &AotConfig::default(), &bundle)?;
    assert!(aot_obj.bytes.starts_with(b"\x7fELF"));
    assert_eq!(aot_sum.approx_kernels_lowered, 2);

    // Reject strict IEEE float bilinear, bad simd/quant/approx plans & unguarded requested_isa_tier
    for bad_bundle in [
        BackendKernelBundle {
            approx_plans: vec![bad_bil],
            ..BackendKernelBundle::default()
        },
        BackendKernelBundle {
            simd_plans: vec![bad_simd.clone()],
            requested_isa_tier: Some(X86IsaTier::BaselineSse2),
            feature_mask_override: Some(cpu_feat::SSE2),
            ..BackendKernelBundle::default()
        },
        BackendKernelBundle {
            simd_plans: vec![bad_simd],
            ..BackendKernelBundle::default()
        },
        BackendKernelBundle {
            quant_plans: vec![lut_quant],
            requested_isa_tier: Some(X86IsaTier::BaselineSse2),
            feature_mask_override: Some(cpu_feat::SSE2),
            ..BackendKernelBundle::default()
        },
        BackendKernelBundle {
            quant_plans: vec![bad_quant],
            ..BackendKernelBundle::default()
        },
        BackendKernelBundle {
            approx_plans: vec![bad_approx],
            ..BackendKernelBundle::default()
        },
    ] {
        assert!(
            JitModule::compile_with_backends(&zir, &rc, JitConfig::default(), &bad_bundle).is_err()
        );
    }
    let bad_tier_bundle = BackendKernelBundle {
        requested_isa_tier: Some(X86IsaTier::V4Plus),
        feature_mask_override: Some(cpu_feat::SSE2),
        ..BackendKernelBundle::default()
    };
    assert!(
        emit_module_object_with_backends(
            &zir,
            &rc,
            None,
            None,
            &AotConfig::default(),
            &bad_tier_bundle
        )
        .is_err()
    );
    assert!(
        JitModule::compile_with_backends(&zir, &rc, JitConfig::default(), &bad_tier_bundle)
            .is_err()
    );

    // verify_dual_strategy_and_emit_clif ok + error (empty invalid func) + niche_boundary_fast_check
    let mut exports = FastHashSet::default();
    exports.insert(FuncId(0));
    let _dual = verify_dual_strategy_and_emit_clif(&zir, &poly, &exports)?;
    let mut bad_zir = ZirModule::new();
    bad_zir.entry = Some(FuncId(99));
    assert!(verify_dual_strategy_and_emit_clif(&bad_zir, &poly, &exports).is_err());
    let _np = niche_boundary_fast_check(&ZirType::Int, None, AbiBoundaryKind::ExternalCAbi, true);
    Ok(())
}

#[test]
fn ssa_par_fork_cryptosafe_downgrade_dag_and_worker_parity_edges() -> TestRes {
    // 1. Worker parity error branches + valid 1-vs-2 worker parity
    assert!(ensure_par_fork_parity(false, "diverged".to_owned()).is_err());
    let _pe = par_fork_rt_err("err".to_owned());
    assert!(verify_par_fork_worker_parity(&[], 2, 0).is_err());
    assert!(verify_par_fork_worker_parity(&[1], 1, 0).is_err());
    assert!(verify_par_fork_worker_parity(&[0], 2, 0).is_err());
    let rep = verify_par_fork_worker_parity(&[1, 2], 4, 2)?;
    assert_eq!(rep.worker_counts, vec![1, 2]);
    assert!(!rep.cancel_on_false);
    assert!(rep.cancel_on_true);

    // 2. Build module with ParFork and DagSchedule (with optional @cryptosafe)
    let build_pf_mod = |join_mode: JoinMode,
                        fork_mode: ForkMode,
                        mask: u32,
                        cs: bool|
     -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let (fid, body, _) = b.begin_function(SymId(1), &[], true, sp)?;
        b.set_entry(fid);
        let (r_a, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let (_, va) = b.emit_const(
            r_a,
            ConstVal::Int(Int::from(10)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(r_a, &[va])?;
        let (r_b, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let (_, vb) = b.emit_const(
            r_b,
            ConstVal::Int(Int::from(20)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(r_b, &[vb])?;
        let (r_cond, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
        let (_, vc) = b.emit_const(
            r_cond,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(r_cond, &[vc])?;
        let guard = if matches!(fork_mode, ForkMode::Guarded) {
            Some(
                b.emit_const(
                    body,
                    ConstVal::Bool(true),
                    EdgeFact::typed(ZirType::Bool),
                    sp,
                )?
                .1,
            )
        } else {
            None
        };
        let branches: Vec<_> = if join_mode == JoinMode::SpeculativeSelect {
            vec![r_cond, r_a, r_b]
        } else {
            vec![r_a, r_b]
        };
        let out_facts = if join_mode == JoinMode::All {
            vec![EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)]
        } else {
            vec![EdgeFact::typed(ZirType::Int)]
        };
        let q = WorkQuantum::constant(200, 200, 0);
        let (_nid, _outs) = b.emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode,
                fork_mode,
                spec_arm_mask: mask,
                guard,
                forwarded_inputs: &[],
                branches: &branches,
                branch_quanta: vec![q; branches.len()],
                out_facts: &out_facts,
                spec_mem_headroom_pct: if join_mode == JoinMode::SpeculativeSelect {
                    25
                } else {
                    0
                },
                cryptosafe: cs,
            },
            sp,
        )?;
        let (r_d0, _) = b.create_region(RegionKind::DagChunk, &[])?;
        let (_, vd0) = b.emit_const(
            r_d0,
            ConstVal::Int(Int::from(30)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(r_d0, &[vd0])?;
        let (r_d1, _) = b.create_region(RegionKind::DagChunk, &[])?;
        let (_, vd1) = b.emit_const(
            r_d1,
            ConstVal::Int(Int::from(40)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(r_d1, &[vd1])?;
        let (_, dag_outs) = b.emit_dag_schedule(
            body,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Inline,
                guard: None,
                outer_inputs: &[],
                chunks: vec![
                    DagChunkMeta {
                        region: r_d0,
                        quantum: q,
                        heft_rank: 20,
                        lpt_rank: 20,
                        heft_lane: 0,
                        input_sources: Vec::new(),
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: r_d1,
                        quantum: q,
                        heft_rank: 10,
                        lpt_rank: 10,
                        heft_lane: 1,
                        input_sources: Vec::new(),
                        result_count: 1,
                    },
                ],
                edges: Vec::new(),
                output_sources: vec![(1, 0)],
                out_facts: &[EdgeFact::typed(ZirType::Int)],
            },
            sp,
        )?;
        b.set_region_results(body, &[dag_outs[0]])?;
        let mut m = b.finish();
        if cs {
            m.cryptosafe_funcs.push(fid);
        }
        Ok(m)
    };

    // Cryptosafe audit checks: All allowed, Inline allowed, parallel Cancel/Spec rejected
    let m_cs_all = build_pf_mod(JoinMode::All, ForkMode::Inline, 0, true)?;
    let sum_all = audit_module_par_forks(&m_cs_all, TargetKind::X86_64Avx2, false)?;
    assert_eq!(sum_all.total_par_forks, 1);
    assert_eq!(sum_all.total_dag_schedules, 1);
    assert_eq!(sum_all.dag_chunks_total, 2);

    let m_cs_spec = build_pf_mod(JoinMode::SpeculativeSelect, ForkMode::Always, 1, true)?;
    assert!(audit_module_par_forks(&m_cs_spec, TargetKind::X86_64Avx2, false).is_err());
    let m_cs_cancel = build_pf_mod(JoinMode::CancelOnFalse, ForkMode::Always, 0, true)?;
    assert!(audit_module_par_forks(&m_cs_cancel, TargetKind::X86_64Avx2, false).is_err());

    // Non-cryptosafe Guarded SpeculativeSelect downgraded under no_speculate=true & admitted under false
    let m_guarded = build_pf_mod(JoinMode::SpeculativeSelect, ForkMode::Guarded, 0b10, false)?;
    let rc_g = plan_module_rc(&m_guarded)?;
    let b_nospec = BackendKernelBundle {
        no_speculate: true,
        ..BackendKernelBundle::default()
    };
    let _jit_dn =
        JitModule::compile_with_backends(&m_guarded, &rc_g, JitConfig::default(), &b_nospec)?;
    let _aot_dn = emit_module_object_with_backends(
        &m_guarded,
        &rc_g,
        None,
        None,
        &AotConfig::default(),
        &b_nospec,
    )?;
    let b_spec = BackendKernelBundle {
        no_speculate: false,
        ..BackendKernelBundle::default()
    };
    let _jit_ok =
        JitModule::compile_with_backends(&m_guarded, &rc_g, JitConfig::default(), &b_spec)?;
    Ok(())
}

#[test]
fn c_lib_build_unstripped_overwrite_and_error_audits() -> TestRes {
    let tmp = TmpDir::new("clib")?;
    let (interner, module) = minimal_int_module("add_one", 41, false)?;
    let rc = plan_module_rc(&module)?;
    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);
    let spec = ExportModuleSpec {
        prefix: "w1b".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![ExportFnSpec {
            zed_name: "add_one".to_owned(),
            c_symbol: "w1b_add_one".to_owned(),
            kind: ExportKind::C,
            params: Vec::new(),
            ret_c_ty: t_i64,
            ret_mode: ExportReturnMode::DirectValue,
            failure_atoms: Vec::new(),
            monomorph_args: Vec::new(),
        }],
    };

    // Unstripped .so (strip: false) + static .a built twice over existing file
    let so_path = tmp.0.join("libw1b_unstripped.so");
    let mut cfg_so = CLibraryConfig::new(&so_path);
    cfg_so.strip = false;
    let art_so = build_c_library(&module, &rc, &spec, &arena, Some(&interner), &cfg_so)?;
    assert!(!art_so.is_static && art_so.size_bytes > 0);

    let a_path = tmp.0.join("libw1b.a");
    let cfg_a = CLibraryConfig::new(&a_path);
    let _ = build_c_library(&module, &rc, &spec, &arena, Some(&interner), &cfg_a)?;
    let art_a2 = build_c_library(&module, &rc, &spec, &arena, Some(&interner), &cfg_a)?;
    assert!(art_a2.is_static && art_a2.size_bytes > 0);

    // Output path is an existing directory -> triggers cc link failure cleanly
    let dir_so = tmp.0.join("dir_out.so");
    fs::create_dir_all(&dir_so)?;
    assert!(
        build_c_library(
            &module,
            &rc,
            &spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(&dir_so)
        )
        .is_err()
    );
    // Static archive path whose parent is an existing regular file -> fails cleanly
    let not_a_dir = tmp.0.join("blocker_file");
    fs::write(&not_a_dir, b"x")?;
    let bad_a = not_a_dir.join("libbad.a");
    assert!(
        build_c_library(
            &module,
            &rc,
            &spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(&bad_a)
        )
        .is_err()
    );
    // Output `.a` path is an existing directory -> triggers `ar -M` failure cleanly
    let dir_a = tmp.0.join("dir_out.a");
    fs::create_dir_all(&dir_a)?;
    let _ = build_c_library(
        &module,
        &rc,
        &spec,
        &arena,
        Some(&interner),
        &CLibraryConfig::new(&dir_a),
    );
    // Invalid ExportModuleSpec (empty prefix) -> fails before linker
    let mut bad_spec = spec.clone();
    bad_spec.prefix.clear();
    assert!(
        build_c_library(
            &module,
            &rc,
            &bad_spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(tmp.0.join("libempty.so"))
        )
        .is_err()
    );

    // audit_shared_library_bytes negative controls: invalid ELF, leaked rpath, missing export
    assert!(audit_shared_library_bytes(b"not an elf", &[]).is_err());
    let dummy_c = tmp.0.join("rpath_probe.c");
    let dummy_so = tmp.0.join("librpath_probe.so");
    fs::write(&dummy_c, "int w1b_probe(void) { return 7; }\n")?;
    let st = Command::new("cc")
        .args(["-shared", "-fPIC", "-Wl,-rpath,/tmp"])
        .arg(&dummy_c)
        .arg("-o")
        .arg(&dummy_so)
        .status()?;
    assert!(st.success());
    let rpath_bytes = fs::read(&dummy_so)?;
    assert!(audit_shared_library_bytes(&rpath_bytes, &["w1b_probe".to_owned()]).is_err());
    let so_bytes = fs::read(&so_path)?;
    assert!(audit_shared_library_bytes(&so_bytes, &["nonexistent_sym".to_owned()]).is_err());
    Ok(())
}

#[test]
fn phase_c_tree_shake_cg_and_tail_lower_edges() -> TestRes {
    use crate::tail_call::FuncTailPlan;
    use crate::tail_call::tree_shake_cg::{
        count_contified_per_func, defensive_shake_if_needed, invert_func_remap,
        plan_apply_verify_rc, prepare_module_with_overrides, region_has_non_tail_calls_unopt,
        remap_backend_bundle_opt, remap_share_roots, run_prepare_module,
    };
    use crate::tail_lower::RegionOutcome;
    use zed_zir::{FuncDef, IdSpan, ModuleRcPlan, NodeId, NodeKind, RegionId, RegionKind};

    let mut sr = zed_zir::ShareRoots::default();
    sr.parallel_funcs.insert(FuncId(0));
    let mut bkb = crate::ssa_vec_backends::BackendKernelBundle::default();
    bkb.polymorphic_funcs.insert(FuncId(0));
    let (mut i, sp, int_f) = (
        Interner::new(),
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
    );
    let mut b = ModuleBuilder::new();
    let (_, dr, _) = b.begin_function(i.intern("dead"), &[], false, sp)?;
    let (_, dc) = b.emit_const(dr, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b.set_region_results(dr, &[dc])?;
    let (ef, er, _) = b.begin_function(i.intern("main"), &[], true, sp)?;
    let (_, c1) = b.emit_const(er, ConstVal::Int(Int::from(1)), int_f, sp)?;
    b.set_region_results(er, &[c1])?;
    b.set_entry(ef);
    let mut bad_body = b.finish();
    if let Some(f) = bad_body.funcs.get_mut(ef) {
        f.body = RegionId(99);
    }
    let mut b2 = ModuleBuilder::new();
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![],
        results: vec![ZirType::Int],
    });
    let (ef2, er2, _) = b2.begin_function(i.intern("lam_bad"), &[], true, sp)?;
    let (_, lv) = b2.emit_lambda(er2, RegionId(99), 0, 1, &[], fn_f, sp)?;
    b2.set_region_results(er2, &[lv])?;
    b2.set_entry(ef2);
    let mut bad_func = b2.finish();
    let r1 = run_prepare_module(&bad_func, &ModuleRcPlan::default(), false).is_err();
    bad_func.funcs.push(FuncDef {
        name: i.intern("ghost"),
        body: RegionId(99),
        exported: true,
        span: sp,
    });
    let r2 = run_prepare_module(&bad_func, &ModuleRcPlan::default(), true).is_err();
    let mut z_gam = ZirModule::new();
    let r0 = z_gam.regions.push(zed_zir::Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let n_bad = z_gam.nodes.push(zed_zir::Node {
        region: r0,
        kind: NodeKind::Gamma {
            branches: IdSpan::new(99, 1),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    if let Some(reg) = z_gam.regions.get_mut(r0) {
        reg.nodes.push(NodeId(999));
        reg.nodes.push(n_bad);
    }
    assert!(region_has_non_tail_calls_unopt(
        &z_gam,
        r0,
        &FuncTailPlan::default()
    ));
    assert!(RegionOutcome::TailJumped.into_values().is_empty());
    z_gam.funcs.push(FuncDef {
        name: i.intern("g0"),
        body: r0,
        exported: false,
        span: sp,
    });
    z_gam.funcs.push(FuncDef {
        name: i.intern("g1"),
        body: RegionId(99),
        exported: false,
        span: sp,
    });
    let empty_cp = zed_zir::analyze_contification(&ZirModule::new())?;
    assert_eq!(count_contified_per_func(&z_gam, &empty_cp), vec![0, 0]);
    assert!(
        prepare_module_with_overrides(&bad_body, &ModuleRcPlan::default(), None, None, 0).is_err()
    );
    assert!(
        remap_backend_bundle_opt(
            Some(&[Some(FuncId(0))]),
            Some(&crate::ssa_vec_backends::BackendKernelBundle::default())
        )
        .is_none()
    );
    let mut bad_for_rc = bad_body.clone();
    assert!(plan_apply_verify_rc(&mut bad_for_rc).is_err());
    assert_eq!(
        (
            invert_func_remap(&[Some(FuncId(5)), None], 1),
            remap_share_roots(&sr, &[Some(FuncId(2))])
                .parallel_funcs
                .contains(&FuncId(2)),
            remap_backend_bundle_opt(Some(&[Some(FuncId(3))]), Some(&bkb)).is_some(),
            defensive_shake_if_needed(&bad_body).is_err(),
            r1,
            r2,
        ),
        (vec![FuncId(0)], true, true, true, true, true)
    );
    Ok(())
}
