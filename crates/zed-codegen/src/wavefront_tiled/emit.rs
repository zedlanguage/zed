//! Cranelift `JITModule`, relocatable AOT `ObjectModule`, CLIF dump, and native
//! JIT execution drivers for [`WavefrontTiled2DPlan`] (`W7`).

use cranelift_codegen::ir::{Function, types};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_rt::WavefrontError;

use crate::abi_map::make_sig;
use crate::loop_gen::LoopGenError;
use crate::loop_gen_body::LoopBodyKind;
use crate::ssa_gen::register_gen_rt_symbols;
use crate::wavefront_tiled::{WavefrontEditEnv, WavefrontTiled2DPlan};
use crate::wavefront_tiled_ir::{
    ParallelDispatchTarget, build_wavefront_auto_dispatch_ir, build_wavefront_serial_ring2_ir,
    build_wavefront_tile_2d_cb_ir,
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

fn declare_and_define_wf<M: Module>(
    module: &mut M,
    name: &str,
    header: &str,
    linkage: Linkage,
    param_count: usize,
    clif_out: Option<&mut String>,
    build: impl FnOnce(&mut M, &mut Function),
) -> Result<ClifFuncId, CodegenError> {
    let params = vec![types::I64; param_count];
    let sig = make_sig(module, &params, &[types::I64]);
    let fid = module.declare_function(name, linkage, &sig)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build(module, &mut ctx.func);
    if let Some(out) = clif_out {
        out.push_str(header);
        out.push_str(&ctx.func.display().to_string());
        out.push('\n');
    } else {
        module.define_function(fid, &mut ctx)?;
    }
    module.clear_context(&mut ctx);
    Ok(fid)
}

fn lower_wavefront_tiled_2d_inner<M: Module>(
    module: &mut M,
    rt_tiled_2d_fid: Option<ClifFuncId>,
    plan: &WavefrontTiled2DPlan,
    mut clif_out: Option<&mut String>,
) -> Result<ClifFuncId, CodegenError> {
    validate_plan_body(plan)?;
    let cb_name = format!("{}_tile_cb", plan.symbol);
    let cb_hdr = format!("; {cb_name}\n");
    let cb_fid = declare_and_define_wf(
        module,
        &cb_name,
        &cb_hdr,
        Linkage::Local,
        9,
        clif_out.as_deref_mut(),
        |m, f| build_wavefront_tile_2d_cb_ir(f, m.target_config(), plan.body.as_ref()),
    )?;
    let ser_name = format!("{}_serial", plan.symbol);
    let ser_hdr = format!("; {ser_name}\n");
    let ser_fid = declare_and_define_wf(
        module,
        &ser_name,
        &ser_hdr,
        Linkage::Local,
        9,
        clif_out.as_deref_mut(),
        |m, f| build_wavefront_serial_ring2_ir(m, f, cb_fid),
    )?;
    let par_target = if plan.should_emit_parallel_dispatch() {
        let rt_fid = match rt_tiled_2d_fid {
            Some(fid) => fid,
            None => {
                let sig = make_sig(module, &[types::I64; 14], &[types::I64]);
                module.declare_function("zed_rt_wavefront_tiled_2d_run", Linkage::Import, &sig)?
            }
        };
        Some(ParallelDispatchTarget {
            rt_tiled_2d_fid: rt_fid,
            tile_cb_fid: cb_fid,
            tile_r: plan.policy.tile_r,
            tile_c: plan.policy.tile_c,
            min_work_quantum: plan.policy.min_work_quantum,
        })
    } else {
        None
    };
    let disp_name = format!("{}_dispatch", plan.symbol);
    let disp_hdr = match par_target {
        Some(p) => format!(
            "; {disp_name} -> zed_rt_wavefront_tiled_2d_run (tile={}x{}, min_quantum={})\n",
            p.tile_r, p.tile_c, p.min_work_quantum
        ),
        None => format!("; {disp_name} -> inline_serial_ring2\n"),
    };
    declare_and_define_wf(
        module,
        &disp_name,
        &disp_hdr,
        Linkage::Export,
        11,
        clif_out,
        |m, f| build_wavefront_auto_dispatch_ir(m, f, ser_fid, par_target),
    )
}

/// Lowers `plan` into Cranelift module `module`, returning the `FuncId` of the
/// auto-dispatch entrypoint (`{symbol}_dispatch`).
pub fn lower_wavefront_tiled_2d_into_module<M: Module>(
    module: &mut M,
    rt_tiled_2d_fid: Option<ClifFuncId>,
    plan: &WavefrontTiled2DPlan,
) -> Result<ClifFuncId, CodegenError> {
    lower_wavefront_tiled_2d_inner(module, rt_tiled_2d_fid, plan, None)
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
}

impl CompiledWavefrontTiled2DKernel {
    /// Returns the plan that produced this kernel.
    #[must_use]
    pub const fn plan(&self) -> &WavefrontTiled2DPlan {
        &self.plan
    }

    /// Returns `true` iff this kernel contains a compiled parallel `zed_rt_wavefront_tiled_2d_run` path.
    #[must_use]
    pub const fn emitted_parallel_path(&self) -> bool {
        self.emitted_parallel_path
    }
}

/// Compiles `plan` into native host machine code via Cranelift [`JITModule`].
pub fn compile_wavefront_tiled_2d_jit(
    plan: &WavefrontTiled2DPlan,
    opt: OptLevel,
) -> Result<CompiledWavefrontTiled2DKernel, LoopGenError> {
    compile_wavefront_tiled_2d_jit_inner(plan, opt).map_err(LoopGenError::Codegen)
}

fn compile_wavefront_tiled_2d_jit_inner(
    plan: &WavefrontTiled2DPlan,
    opt: OptLevel,
) -> Result<CompiledWavefrontTiled2DKernel, CodegenError> {
    let isa = host_isa(opt)?;
    let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
    register_gen_rt_symbols(&mut builder);
    let mut jit = JITModule::new(builder);
    let disp_fid = lower_wavefront_tiled_2d_into_module(&mut jit, None, plan)?;
    jit.finalize_definitions()?;
    let ptr = jit.get_finalized_function(disp_fid);
    #[expect(
        unsafe_code,
        reason = "transmuting finalized Cranelift JIT tiled wavefront auto-dispatch entrypoint matching TiledDispatchFn"
    )]
    // SAFETY: `disp_fid` was compiled with 11 `I64` params -> `I64` and finalized above.
    let dispatch_fn: TiledDispatchFn = unsafe { std::mem::transmute(ptr) };
    Ok(CompiledWavefrontTiled2DKernel {
        _jit: jit,
        plan: plan.clone(),
        dispatch_fn,
        emitted_parallel_path: plan.should_emit_parallel_dispatch(),
    })
}

/// Emits a relocatable PIC ELF `.o` object containing the lowered tiled/serial wavefront kernel.
pub fn emit_wavefront_tiled_2d_object(
    plan: &WavefrontTiled2DPlan,
    opt: OptLevel,
) -> Result<Vec<u8>, LoopGenError> {
    emit_wavefront_tiled_2d_object_inner(plan, opt).map_err(LoopGenError::Codegen)
}

fn emit_wavefront_tiled_2d_object_inner(
    plan: &WavefrontTiled2DPlan,
    opt: OptLevel,
) -> Result<Vec<u8>, CodegenError> {
    let mut obj = new_pic_obj_module("zed_wf_tiled_2d", opt)?;
    let _ = lower_wavefront_tiled_2d_into_module(&mut obj, None, plan)?;
    obj.finish().emit().map_err(backend_err)
}

/// Returns formatted Cranelift CLIF IR for `plan` (verifying presence/absence of
/// `zed_rt_wavefront_tiled_2d_run` under multi-core vs `--no-threads` / single-core targets).
pub fn dump_wavefront_tiled_2d_clif(plan: &WavefrontTiled2DPlan) -> Result<String, LoopGenError> {
    dump_wavefront_tiled_2d_clif_inner(plan).map_err(LoopGenError::Codegen)
}

fn dump_wavefront_tiled_2d_clif_inner(plan: &WavefrontTiled2DPlan) -> Result<String, CodegenError> {
    let mut obj = new_pic_obj_module("zed_wf_tiled_clif", OptLevel::Speed)?;
    let mut out = String::new();
    let _ = lower_wavefront_tiled_2d_inner(&mut obj, None, plan, Some(&mut out))?;
    Ok(out)
}

/// Executes a compiled [`CompiledWavefrontTiled2DKernel`] over `(a, b)` for edit distance
/// or a bound `Wavefront2D` cell body, returning `(corner, last_row, last_col)`.
pub fn exec_wavefront_tiled_edit_jit(
    kernel: &CompiledWavefrontTiled2DKernel,
    a: &[u8],
    b: &[u8],
    workers: usize,
) -> Result<(i64, Vec<i64>, Vec<i64>), WavefrontError> {
    let (m, n) = (a.len(), b.len());
    let top_row: Vec<i64> = (0..=n).map(|j| j as i64).collect();
    let left_col: Vec<i64> = (0..=m).map(|i| i as i64).collect();
    let mut last_row = vec![0i64; n + 1];
    let mut last_col = vec![0i64; m + 1];
    let env = WavefrontEditEnv {
        a_ptr: a.as_ptr(),
        b_ptr: b.as_ptr(),
        cols_stride: n + 1,
    };
    let mut corner = 0i64;
    let mut fail_w = 0usize;
    let mut fail_c = 0usize;
    #[expect(
        unsafe_code,
        reason = "invoking finalized Cranelift JIT tiled wavefront auto-dispatch entrypoint with validated slices"
    )]
    // SAFETY: All slices have exact required lengths `m + 1` / `n + 1`; `env` and `kernel` outlive the call.
    let rc = unsafe {
        (kernel.dispatch_fn)(
            m,
            n,
            top_row.as_ptr(),
            left_col.as_ptr(),
            last_row.as_mut_ptr(),
            last_col.as_mut_ptr(),
            workers,
            (&raw const env).cast::<u8>(),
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
