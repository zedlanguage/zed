//! Cranelift `JITModule`, relocatable AOT `ObjectModule`, CLIF dump, and native
//! JIT execution drivers for [`WavefrontTiled2DPlan`] (`W7` / `O20`).

use cranelift_codegen::ir::{Function, types};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_rt::WavefrontError;

use crate::abi_map::make_sig;
use crate::loop_gen::LoopGenError;
use crate::loop_gen_body::LoopBodyKind;
use crate::ssa_gen::register_gen_rt_symbols;
use crate::wavefront_tiled::extract::ExtractedWavefront2DFamily;
use crate::wavefront_tiled::family_ir::{
    build_wavefront_col0_cb_ir, build_wavefront_tile_2d_family_cb_ir,
};
use crate::wavefront_tiled::o20_ir::build_wavefront_tile_2d_cb_ir_typed;
use crate::wavefront_tiled::{
    WavefrontDispatchPolicy, WavefrontEditEnv, WavefrontElemKind, WavefrontFlatI64Env,
    WavefrontTiled2DPlan,
};
use crate::wavefront_tiled_ir::{
    ParallelDispatchTarget, build_wavefront_auto_dispatch_ir, build_wavefront_serial_ring2_ir,
};
use crate::{CodegenError, OptLevel, backend_err, host_isa, host_isa_pic};

fn new_pic_obj_module(name: &str, opt: OptLevel) -> Result<ObjectModule, CodegenError> {
    let isa = host_isa_pic(opt)?;
    let builder = ObjectBuilder::new(isa, name, default_libcall_names())?;
    Ok(ObjectModule::new(builder))
}

fn validate_plan_body(plan: &WavefrontTiled2DPlan) -> Result<(), CodegenError> {
    if let Some(ref body) = plan.body {
        body.validate_structural()
            .map_err(|e| CodegenError::Backend(e.to_string()))?;
        if body.kind != LoopBodyKind::Wavefront2D || body.param_count != 7 {
            return Err(CodegenError::Backend(
                "tiled 2D wavefront body must be LoopBodyKind::Wavefront2D with 7 params"
                    .to_owned(),
            ));
        }
    }
    Ok(())
}

fn define_wf_func<M: Module>(
    module: &mut M,
    name: &str,
    linkage: Linkage,
    param_count: usize,
    build: &mut dyn FnMut(&mut M, &mut Function),
) -> Result<ClifFuncId, CodegenError> {
    let params = vec![types::I64; param_count];
    let sig = make_sig(module, &params, &[types::I64]);
    let fid = module.declare_function(name, linkage, &sig)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build(module, &mut ctx.func);
    module.define_function(fid, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(fid)
}

fn dump_wf_func_clif(
    module: &mut ObjectModule,
    name: &str,
    header: &str,
    linkage: Linkage,
    param_count: usize,
    out: &mut String,
    build: &mut dyn FnMut(&mut ObjectModule, &mut Function),
) -> Result<ClifFuncId, CodegenError> {
    let params = vec![types::I64; param_count];
    let sig = make_sig(module, &params, &[types::I64]);
    let fid = module.declare_function(name, linkage, &sig)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build(module, &mut ctx.func);
    out.push_str(header);
    out.push_str(&ctx.func.display().to_string());
    out.push('\n');
    module.clear_context(&mut ctx);
    Ok(fid)
}

fn resolve_par_target<M: Module>(
    module: &mut M,
    rt_tiled_2d_fid: Option<ClifFuncId>,
    cb_fid: ClifFuncId,
    policy: WavefrontDispatchPolicy,
    allow_parallel: bool,
) -> Result<Option<ParallelDispatchTarget>, CodegenError> {
    if !allow_parallel {
        return Ok(None);
    }
    let rt_fid = match rt_tiled_2d_fid {
        Some(fid) => fid,
        None => {
            let sig = make_sig(module, &[types::I64; 14], &[types::I64]);
            module.declare_function("zed_rt_wavefront_tiled_2d_run", Linkage::Import, &sig)?
        }
    };
    Ok(Some(ParallelDispatchTarget {
        rt_tiled_2d_fid: rt_fid,
        tile_cb_fid: cb_fid,
        tile_r: policy.tile_r,
        tile_c: policy.tile_c,
        min_work_quantum: policy.min_work_quantum,
    }))
}

fn lower_wavefront_tiled_2d_inner<M: Module>(
    module: &mut M,
    rt_tiled_2d_fid: Option<ClifFuncId>,
    plan: &WavefrontTiled2DPlan,
    elem_kind: WavefrontElemKind,
    cryptosafe: bool,
) -> Result<ClifFuncId, CodegenError> {
    validate_plan_body(plan)?;
    let cb_name = format!("{}_tile_cb", plan.symbol);
    let cb_fid = define_wf_func(module, &cb_name, Linkage::Local, 9, &mut |m, f| {
        build_wavefront_tile_2d_cb_ir_typed(f, m.target_config(), plan.body.as_ref(), elem_kind);
    })?;
    let ser_name = format!("{}_serial", plan.symbol);
    let ser_fid = define_wf_func(module, &ser_name, Linkage::Local, 9, &mut |m, f| {
        build_wavefront_serial_ring2_ir(m, f, cb_fid);
    })?;
    let par_target = resolve_par_target(
        module,
        rt_tiled_2d_fid,
        cb_fid,
        plan.policy,
        plan.should_emit_parallel_dispatch_guarded(cryptosafe),
    )?;
    let disp_name = format!("{}_dispatch", plan.symbol);
    define_wf_func(module, &disp_name, Linkage::Export, 11, &mut |m, f| {
        build_wavefront_auto_dispatch_ir(m, f, ser_fid, par_target);
    })
}

/// Lowers an extracted declarative 2D `Ring2` hyperplane family (`col0` + unswitched
/// `tile_cb` + `serial` + `dispatch` wrapper) into `module`, returning `(disp_fid, col0_fid)`.
pub(crate) fn lower_wavefront_tiled_2d_family_into_module<M: Module>(
    module: &mut M,
    rt_tiled_2d_fid: Option<ClifFuncId>,
    symbol: &str,
    policy: WavefrontDispatchPolicy,
    fam: &ExtractedWavefront2DFamily,
) -> Result<(ClifFuncId, ClifFuncId), CodegenError> {
    let spec = fam.input_spec();
    let col0_name = format!("{symbol}_col0");
    let col0_fid = define_wf_func(module, &col0_name, Linkage::Local, 2, &mut |m, f| {
        build_wavefront_col0_cb_ir(f, m.target_config(), &fam.col0_body, spec.extra_count);
    })?;
    let cb_name = format!("{symbol}_tile_cb");
    let cb_fid = define_wf_func(module, &cb_name, Linkage::Local, 9, &mut |m, f| {
        build_wavefront_tile_2d_family_cb_ir(f, m.target_config(), Some(&fam.cell_body), spec);
    })?;
    let ser_name = format!("{symbol}_serial");
    let ser_fid = define_wf_func(module, &ser_name, Linkage::Local, 9, &mut |m, f| {
        build_wavefront_serial_ring2_ir(m, f, cb_fid);
    })?;
    let allow_par = policy.allows_parallel() && policy.tile_r > 0 && policy.tile_c > 0;
    let par_target = resolve_par_target(module, rt_tiled_2d_fid, cb_fid, policy, allow_par)?;
    let disp_name = format!("{symbol}_dispatch");
    let disp_fid = define_wf_func(module, &disp_name, Linkage::Local, 11, &mut |m, f| {
        build_wavefront_auto_dispatch_ir(m, f, ser_fid, par_target);
    })?;
    Ok((disp_fid, col0_fid))
}

/// Lowers `plan` into Cranelift module `module`, returning the `FuncId` of the
/// auto-dispatch entrypoint (`{symbol}_dispatch`).
pub fn lower_wavefront_tiled_2d_into_module<M: Module>(
    module: &mut M,
    rt_tiled_2d_fid: Option<ClifFuncId>,
    plan: &WavefrontTiled2DPlan,
) -> Result<ClifFuncId, CodegenError> {
    lower_wavefront_tiled_2d_inner(
        module,
        rt_tiled_2d_fid,
        plan,
        WavefrontElemKind::BytesU8,
        false,
    )
}

type TiledDispatchFn = unsafe extern "C" fn(
    m: usize,
    n: usize,
    top_row: *const i64,
    left_col: *const i64,
    last_row_out: *mut i64,
    last_col_out: *mut i64,
    workers: usize,
    env_ptr: *const u8,
    result_out: *mut i64,
    fail_wave_out: *mut usize,
    fail_cell_out: *mut usize,
) -> i64;

/// Finalized native Cranelift JIT kernel for automatic tiled/serial 2D wavefront dispatch.
pub struct CompiledWavefrontTiled2DKernel {
    _jit: JITModule,
    plan: WavefrontTiled2DPlan,
    dispatch_fn: TiledDispatchFn,
    emitted_parallel_path: bool,
    elem_kind: WavefrontElemKind,
}

impl CompiledWavefrontTiled2DKernel {
    /// Returns the plan that produced this kernel.
    #[must_use]
    pub const fn plan(&self) -> &WavefrontTiled2DPlan {
        &self.plan
    }

    /// Returns `true` iff this kernel emits a parallel `zed_rt_wavefront_tiled_2d_run` path.
    #[must_use]
    pub const fn emitted_parallel_path(&self) -> bool {
        self.emitted_parallel_path
    }

    /// Returns the sequence element representation compiled into this kernel.
    #[must_use]
    pub const fn elem_kind(&self) -> WavefrontElemKind {
        self.elem_kind
    }
}

/// Compiles `plan` into native host machine code via Cranelift [`JITModule`] (`BytesU8`).
pub fn compile_wavefront_tiled_2d_jit(
    plan: &WavefrontTiled2DPlan,
    opt: OptLevel,
) -> Result<CompiledWavefrontTiled2DKernel, LoopGenError> {
    compile_wavefront_tiled_2d_jit_ex(plan, WavefrontElemKind::BytesU8, false, opt)
}

/// Compiles `plan` with explicit `elem_kind` (`BytesU8` or `DenseI64`) and `cryptosafe` barrier.
pub fn compile_wavefront_tiled_2d_jit_ex(
    plan: &WavefrontTiled2DPlan,
    elem_kind: WavefrontElemKind,
    cryptosafe: bool,
    opt: OptLevel,
) -> Result<CompiledWavefrontTiled2DKernel, LoopGenError> {
    compile_jit_inner(plan, elem_kind, cryptosafe, opt).map_err(LoopGenError::Codegen)
}

fn compile_jit_inner(
    plan: &WavefrontTiled2DPlan,
    elem_kind: WavefrontElemKind,
    cryptosafe: bool,
    opt: OptLevel,
) -> Result<CompiledWavefrontTiled2DKernel, CodegenError> {
    let isa = host_isa(opt)?;
    let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
    register_gen_rt_symbols(&mut builder);
    let mut jit = JITModule::new(builder);
    let disp_fid = lower_wavefront_tiled_2d_inner(&mut jit, None, plan, elem_kind, cryptosafe)?;
    jit.finalize_definitions()?;
    let ptr = jit.get_finalized_function(disp_fid);
    #[expect(
        unsafe_code,
        reason = "transmuting finalized Cranelift JIT tiled wavefront auto-dispatch entrypoint"
    )]
    // SAFETY: `disp_fid` was compiled with 11 `I64` params -> `I64` and finalized above.
    let dispatch_fn: TiledDispatchFn = unsafe { std::mem::transmute(ptr) };
    Ok(CompiledWavefrontTiled2DKernel {
        _jit: jit,
        plan: plan.clone(),
        dispatch_fn,
        emitted_parallel_path: plan.should_emit_parallel_dispatch_guarded(cryptosafe),
        elem_kind,
    })
}

/// Emits a relocatable PIC ELF `.o` object containing the lowered tiled/serial wavefront kernel.
pub fn emit_wavefront_tiled_2d_object(
    plan: &WavefrontTiled2DPlan,
    opt: OptLevel,
) -> Result<Vec<u8>, LoopGenError> {
    emit_wavefront_tiled_2d_object_ex(plan, WavefrontElemKind::BytesU8, false, opt)
}

/// Emits a relocatable PIC ELF `.o` object with explicit `elem_kind` and `cryptosafe` barrier.
pub fn emit_wavefront_tiled_2d_object_ex(
    plan: &WavefrontTiled2DPlan,
    elem_kind: WavefrontElemKind,
    cryptosafe: bool,
    opt: OptLevel,
) -> Result<Vec<u8>, LoopGenError> {
    (|| -> Result<Vec<u8>, CodegenError> {
        let mut obj = new_pic_obj_module("zed_wf_tiled_2d", opt)?;
        let _ = lower_wavefront_tiled_2d_inner(&mut obj, None, plan, elem_kind, cryptosafe)?;
        obj.finish().emit().map_err(backend_err)
    })()
    .map_err(LoopGenError::Codegen)
}

/// Returns formatted Cranelift CLIF IR for `plan` (`BytesU8`, non-cryptosafe).
pub fn dump_wavefront_tiled_2d_clif(plan: &WavefrontTiled2DPlan) -> Result<String, LoopGenError> {
    dump_wavefront_tiled_2d_clif_ex(plan, WavefrontElemKind::BytesU8, false)
}

/// Returns formatted Cranelift CLIF IR for `plan` with explicit `elem_kind` and `cryptosafe`.
pub fn dump_wavefront_tiled_2d_clif_ex(
    plan: &WavefrontTiled2DPlan,
    elem_kind: WavefrontElemKind,
    cryptosafe: bool,
) -> Result<String, LoopGenError> {
    (|| -> Result<String, CodegenError> {
        validate_plan_body(plan)?;
        let mut obj = new_pic_obj_module("zed_wf_tiled_clif", OptLevel::Speed)?;
        let mut out = String::new();
        let cb_name = format!("{}_tile_cb", plan.symbol);
        let cb_hdr = format!("; {cb_name}\n");
        let cb_fid = dump_wf_func_clif(
            &mut obj,
            &cb_name,
            &cb_hdr,
            Linkage::Local,
            9,
            &mut out,
            &mut |m, f| {
                build_wavefront_tile_2d_cb_ir_typed(
                    f,
                    m.target_config(),
                    plan.body.as_ref(),
                    elem_kind,
                );
            },
        )?;
        let ser_name = format!("{}_serial", plan.symbol);
        let ser_hdr = format!("; {ser_name}\n");
        let ser_fid = dump_wf_func_clif(
            &mut obj,
            &ser_name,
            &ser_hdr,
            Linkage::Local,
            9,
            &mut out,
            &mut |m, f| build_wavefront_serial_ring2_ir(m, f, cb_fid),
        )?;
        let par_target = resolve_par_target(
            &mut obj,
            None,
            cb_fid,
            plan.policy,
            plan.should_emit_parallel_dispatch_guarded(cryptosafe),
        )?;
        let disp_name = format!("{}_dispatch", plan.symbol);
        let disp_hdr = match par_target {
            Some(p) => format!(
                "; {disp_name} -> zed_rt_wavefront_tiled_2d_run (tile={}x{}, min_quantum={})\n",
                p.tile_r, p.tile_c, p.min_work_quantum
            ),
            None => format!("; {disp_name} -> inline_serial_ring2\n"),
        };
        let _ = dump_wf_func_clif(
            &mut obj,
            &disp_name,
            &disp_hdr,
            Linkage::Export,
            11,
            &mut out,
            &mut |m, f| build_wavefront_auto_dispatch_ir(m, f, ser_fid, par_target),
        )?;
        Ok(out)
    })()
    .map_err(LoopGenError::Codegen)
}

fn run_compiled_kernel_with_env(
    kernel: &CompiledWavefrontTiled2DKernel,
    m: usize,
    n: usize,
    workers: usize,
    env_ptr: *const u8,
) -> Result<(i64, Vec<i64>, Vec<i64>), WavefrontError> {
    let top_row: Vec<i64> = (0..=n).map(|j| j as i64).collect();
    let left_col: Vec<i64> = (0..=m).map(|i| i as i64).collect();
    let mut last_row = vec![0i64; n + 1];
    let mut last_col = vec![0i64; m + 1];
    let mut corner = 0i64;
    let mut fail_w = 0usize;
    let mut fail_c = 0usize;
    #[expect(
        unsafe_code,
        reason = "invoking finalized Cranelift JIT tiled wavefront auto-dispatch entrypoint"
    )]
    // SAFETY: Slices have exact lengths `m + 1` / `n + 1`; `env_ptr` and `kernel` outlive call.
    let rc = unsafe {
        (kernel.dispatch_fn)(
            m,
            n,
            top_row.as_ptr(),
            left_col.as_ptr(),
            last_row.as_mut_ptr(),
            last_col.as_mut_ptr(),
            workers,
            env_ptr,
            &raw mut corner,
            &raw mut fail_w,
            &raw mut fail_c,
        )
    };
    if rc == -1 {
        Ok((corner, last_row, last_col))
    } else if rc >= 0 {
        Err(WavefrontError::FailureAtom {
            wave: fail_w,
            cell_idx: fail_c,
            atom_id: rc as u32,
        })
    } else {
        Err(WavefrontError::InvalidHyperplane {
            reason: "tiled wavefront runtime dispatch returned error",
        })
    }
}

/// Executes a compiled [`CompiledWavefrontTiled2DKernel`] over byte slices `(a, b)`,
/// returning `(corner, last_row, last_col)`.
pub fn exec_wavefront_tiled_edit_jit(
    kernel: &CompiledWavefrontTiled2DKernel,
    a: &[u8],
    b: &[u8],
    workers: usize,
) -> Result<(i64, Vec<i64>, Vec<i64>), WavefrontError> {
    if kernel.elem_kind != WavefrontElemKind::BytesU8 {
        return Err(WavefrontError::InvalidHyperplane {
            reason: "kernel compiled for DenseI64 cannot execute BytesU8 slices",
        });
    }
    let env = WavefrontEditEnv {
        a_ptr: a.as_ptr(),
        b_ptr: b.as_ptr(),
        cols_stride: b.len() + 1,
    };
    run_compiled_kernel_with_env(kernel, a.len(), b.len(), workers, (&raw const env).cast())
}

/// Executes a compiled `DenseI64` [`CompiledWavefrontTiled2DKernel`] over dense unboxed `i64`
/// slices `(a, b)`, returning `(corner, last_row, last_col)`.
pub fn exec_wavefront_tiled_flat_i64_jit(
    kernel: &CompiledWavefrontTiled2DKernel,
    a: &[i64],
    b: &[i64],
    workers: usize,
) -> Result<(i64, Vec<i64>, Vec<i64>), WavefrontError> {
    if kernel.elem_kind != WavefrontElemKind::DenseI64 {
        return Err(WavefrontError::InvalidHyperplane {
            reason: "kernel compiled for BytesU8 cannot execute DenseI64 slices",
        });
    }
    let env = WavefrontFlatI64Env {
        a_ptr: a.as_ptr(),
        b_ptr: b.as_ptr(),
        cols_stride: b.len() + 1,
    };
    run_compiled_kernel_with_env(kernel, a.len(), b.len(), workers, (&raw const env).cast())
}
