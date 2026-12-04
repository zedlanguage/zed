//! Cranelift `JITModule` and relocatable AOT `ObjectModule` emission for
//! validated [`LoopGenPlan`] descriptors (`R4-01b/par-seq-upd`).
//!
//! Isolates `unsafe` strictly to transmuting finalized Cranelift JIT machine-code
//! entrypoints to `unsafe extern "C" fn` pointers invoked under explicit bounds
//! and lifetime proofs in [`crate::loop_gen_exec`].

use cranelift_codegen::ir::Function;
use cranelift_codegen::isa::{OwnedTargetIsa, TargetFrontendConfig};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};

use crate::loop_gen::{LoopExecPlan, LoopGenError, LoopGenPlan};
use crate::loop_gen_body::LoopBodyProgram;
use crate::loop_gen_ir::{
    build_direct_ring_ir, build_edit_2d_cell_ir, build_patch_range_ir,
    build_stencil_1d_boundary_ir, build_stencil_1d_interior_ir, init_i64_sig,
};
use crate::{OptLevel, backend_err, host_isa, host_isa_pic};

pub(crate) type DirectRingFn =
    unsafe extern "C" fn(*const i64, *const i64, *mut i64, i64, i64) -> i64;
pub(crate) type StencilInteriorFn =
    unsafe extern "C" fn(*const i64, *mut i64, i64, i64, *mut i64) -> i64;
pub(crate) type StencilBoundaryFn = unsafe extern "C" fn(*const i64, i64, i64, *mut i64) -> i64;
pub(crate) type Edit2dCellFn =
    unsafe extern "C" fn(*const u8, *const u8, *const i64, i64, i64, i64) -> i64;
pub(crate) type PatchRangeFn =
    unsafe extern "C" fn(*const i64, *mut i64, i64, i64, *mut i64) -> i64;

#[derive(Clone, Copy)]
pub(crate) enum CompiledEntry {
    DirectRing(DirectRingFn),
    Stencil1D {
        interior: StencilInteriorFn,
        boundary: StencilBoundaryFn,
    },
    Wavefront2DEdit(Edit2dCellFn),
    ParallelPatch(PatchRangeFn),
}

/// Finalized native Cranelift JIT kernel bundle owned alongside its [`JITModule`].
pub struct CompiledLoopKernel {
    _jit: JITModule,
    plan: LoopGenPlan,
    entry: CompiledEntry,
}

impl CompiledLoopKernel {
    /// Returns the validated [`LoopGenPlan`] that produced this kernel.
    #[must_use]
    pub const fn plan(&self) -> &LoopGenPlan {
        &self.plan
    }

    pub(crate) const fn entry(&self) -> CompiledEntry {
        self.entry
    }
}

#[derive(Clone, Copy)]
pub(crate) enum KernelIrKind {
    DirectRing,
    Stencil1DInterior {
        weights: [i64; 3],
        divisor: i64,
        fail_threshold: Option<(i64, u32)>,
    },
    Stencil1DBoundary {
        weights: [i64; 3],
        divisor: i64,
        fail_threshold: Option<(i64, u32)>,
    },
    Edit2dCell,
    PatchRange {
        scale: i64,
        bias: i64,
        fail_on_val: Option<(i64, u32)>,
    },
}

#[derive(Clone, Copy)]
pub(crate) struct KernelSpec<'a> {
    pub(crate) name: &'static str,
    pub(crate) param_count: usize,
    pub(crate) kind: KernelIrKind,
    pub(crate) body: Option<&'a LoopBodyProgram>,
}

fn plan_kernel_specs<'a>(
    exec_plan: LoopExecPlan,
    body: Option<&'a LoopBodyProgram>,
) -> (KernelSpec<'a>, Option<KernelSpec<'a>>) {
    match exec_plan {
        LoopExecPlan::DirectRingBuffer { .. } => (
            KernelSpec {
                name: "zed_loop_direct_ring",
                param_count: 5,
                kind: KernelIrKind::DirectRing,
                body,
            },
            None,
        ),
        LoopExecPlan::Unswitched1DStencil {
            weights,
            divisor,
            fail_threshold,
            ..
        } => (
            KernelSpec {
                name: "zed_loop_stencil1d_interior",
                param_count: 5,
                kind: KernelIrKind::Stencil1DInterior {
                    weights,
                    divisor,
                    fail_threshold,
                },
                body,
            },
            Some(KernelSpec {
                name: "zed_loop_stencil1d_boundary",
                param_count: 4,
                kind: KernelIrKind::Stencil1DBoundary {
                    weights,
                    divisor,
                    fail_threshold,
                },
                body,
            }),
        ),
        LoopExecPlan::Skewed2DWavefront { .. } => (
            KernelSpec {
                name: "zed_loop_edit2d_cell",
                param_count: 6,
                kind: KernelIrKind::Edit2dCell,
                body,
            },
            None,
        ),
        LoopExecPlan::ParallelPatchUpdate {
            scale,
            bias,
            fail_on_val,
            ..
        } => (
            KernelSpec {
                name: "zed_loop_patch_range",
                param_count: 5,
                kind: KernelIrKind::PatchRange {
                    scale,
                    bias,
                    fail_on_val,
                },
                body,
            },
            None,
        ),
    }
}

fn build_spec_ir(func: &mut Function, target_cfg: TargetFrontendConfig, spec: KernelSpec<'_>) {
    match spec.kind {
        KernelIrKind::DirectRing => build_direct_ring_ir(func, target_cfg, spec.body),
        KernelIrKind::Stencil1DInterior {
            weights,
            divisor,
            fail_threshold,
        } => build_stencil_1d_interior_ir(
            func,
            target_cfg,
            weights,
            divisor,
            fail_threshold,
            spec.body,
        ),
        KernelIrKind::Stencil1DBoundary {
            weights,
            divisor,
            fail_threshold,
        } => {
            build_stencil_1d_boundary_ir(
                func,
                target_cfg,
                weights,
                divisor,
                fail_threshold,
                spec.body,
            );
        }
        KernelIrKind::Edit2dCell => build_edit_2d_cell_ir(func, target_cfg, spec.body),
        KernelIrKind::PatchRange {
            scale,
            bias,
            fail_on_val,
        } => build_patch_range_ir(func, target_cfg, scale, bias, fail_on_val, spec.body),
    }
}

pub(crate) fn declare_and_define<M: Module>(
    module: &mut M,
    spec: KernelSpec<'_>,
) -> Result<ClifFuncId, crate::CodegenError> {
    let mut sig = module.make_signature();
    init_i64_sig(&mut sig, spec.param_count);
    let fid = module.declare_function(spec.name, Linkage::Export, &sig)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_spec_ir(&mut ctx.func, module.target_config(), spec);
    module.define_function(fid, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(fid)
}

pub(crate) fn lower_plan_into_module<M: Module>(
    module: &mut M,
    exec_plan: LoopExecPlan,
    body: Option<&LoopBodyProgram>,
) -> Result<(ClifFuncId, Option<ClifFuncId>), crate::CodegenError> {
    let (spec_a, spec_b) = plan_kernel_specs(exec_plan, body);
    let fid_a = declare_and_define(module, spec_a)?;
    let fid_b = match spec_b {
        Some(spec) => Some(declare_and_define(module, spec)?),
        None => None,
    };
    Ok((fid_a, fid_b))
}

fn validate_exec_plan(exec_plan: LoopExecPlan) -> Result<(), LoopGenError> {
    match exec_plan {
        LoopExecPlan::DirectRingBuffer {
            var_count,
            max_lookback,
            ..
        } => {
            if var_count == 0 || max_lookback == 0 {
                return Err(LoopGenError::InvalidSpec {
                    reason: "DirectRingBuffer requires var_count >= 1 and max_lookback >= 1",
                });
            }
        }
        LoopExecPlan::Unswitched1DStencil {
            width,
            halo,
            divisor,
            ..
        } => {
            if width == 0
                || divisor <= 0
                || halo.max_lookback != 1
                || halo.left_halo > 1
                || halo.right_halo > 1
            {
                return Err(LoopGenError::InvalidSpec {
                    reason: "Unswitched1DStencil requires width >= 1, divisor >= 1, dt == 1, |dx| <= 1",
                });
            }
        }
        LoopExecPlan::Skewed2DWavefront {
            rows,
            cols,
            schedule,
        } => {
            if rows == 0 || cols == 0 || rows.checked_mul(cols).is_none() {
                return Err(LoopGenError::InvalidSpec {
                    reason: "Skewed2DWavefront requires non-zero, non-overflowing rows x cols",
                });
            }
            let _ = schedule.checked_total_waves(rows, cols)?;
        }
        LoopExecPlan::ParallelPatchUpdate { len, .. } => {
            if len == 0 {
                return Err(LoopGenError::InvalidSpec {
                    reason: "ParallelPatchUpdate requires len >= 1",
                });
            }
        }
    }
    Ok(())
}

fn verified_host_isa(
    plan: &LoopGenPlan,
    opt: OptLevel,
    pic: bool,
) -> Result<OwnedTargetIsa, LoopGenError> {
    if !plan.verify_digest() {
        return Err(LoopGenError::DigestMismatch);
    }
    validate_exec_plan(plan.exec_plan)?;
    if let Some(ref body) = plan.body {
        body.validate_for_plan(plan.exec_plan)?;
    }
    let res = if pic {
        host_isa_pic(opt)
    } else {
        host_isa(opt)
    };
    res.map_err(LoopGenError::from)
}

/// Compiles a verified [`LoopGenPlan`] directly into finalized native x86_64
/// machine code via Cranelift [`JITModule`].
pub fn compile_loop_kernel_jit(
    plan: &LoopGenPlan,
    opt: OptLevel,
) -> Result<CompiledLoopKernel, LoopGenError> {
    let isa = verified_host_isa(plan, opt, false)?;
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    let mut jit = JITModule::new(builder);
    let (fid_a, fid_b) = lower_plan_into_module(&mut jit, plan.exec_plan, plan.body.as_ref())?;
    jit.finalize_definitions()
        .map_err(crate::CodegenError::from)?;

    let ptr_a = jit.get_finalized_function(fid_a);
    let entry = match plan.exec_plan {
        LoopExecPlan::DirectRingBuffer { .. } => {
            #[expect(
                unsafe_code,
                reason = "Cranelift JIT returns finalized entrypoint matching DirectRingFn C-ABI signature"
            )]
            // SAFETY: `zed_loop_direct_ring` was declared and finalized with 5 I64 params -> I64.
            let f = unsafe { std::mem::transmute::<*const u8, DirectRingFn>(ptr_a) };
            CompiledEntry::DirectRing(f)
        }
        LoopExecPlan::Unswitched1DStencil { .. } => {
            let Some(fb) = fid_b else {
                return Err(LoopGenError::Codegen(crate::CodegenError::Backend(
                    "Unswitched1DStencil missing finalized boundary kernel function id".to_owned(),
                )));
            };
            let ptr_b = jit.get_finalized_function(fb);
            #[expect(
                unsafe_code,
                reason = "Cranelift JIT returns finalized entrypoints matching StencilInteriorFn and StencilBoundaryFn C-ABI signatures"
            )]
            // SAFETY: Both functions were declared with matching I64 C-ABI signatures and finalized above.
            let (interior, boundary) = unsafe {
                (
                    std::mem::transmute::<*const u8, StencilInteriorFn>(ptr_a),
                    std::mem::transmute::<*const u8, StencilBoundaryFn>(ptr_b),
                )
            };
            CompiledEntry::Stencil1D { interior, boundary }
        }
        LoopExecPlan::Skewed2DWavefront { .. } => {
            #[expect(
                unsafe_code,
                reason = "Cranelift JIT returns finalized entrypoint matching Edit2dCellFn C-ABI signature"
            )]
            // SAFETY: `zed_loop_edit2d_cell` was declared and finalized with 6 I64 params -> I64.
            let f = unsafe { std::mem::transmute::<*const u8, Edit2dCellFn>(ptr_a) };
            CompiledEntry::Wavefront2DEdit(f)
        }
        LoopExecPlan::ParallelPatchUpdate { .. } => {
            #[expect(
                unsafe_code,
                reason = "Cranelift JIT returns finalized entrypoint matching PatchRangeFn C-ABI signature"
            )]
            // SAFETY: `zed_loop_patch_range` was declared and finalized with 5 I64 params -> I64.
            let f = unsafe { std::mem::transmute::<*const u8, PatchRangeFn>(ptr_a) };
            CompiledEntry::ParallelPatch(f)
        }
    };
    Ok(CompiledLoopKernel {
        _jit: jit,
        plan: plan.clone(),
        entry,
    })
}

/// Emits a relocatable PIC ELF `.o` object file containing the lowered native
/// Cranelift loop kernel(s) for `plan`.
pub fn emit_loop_kernel_object(plan: &LoopGenPlan, opt: OptLevel) -> Result<Vec<u8>, LoopGenError> {
    let isa = verified_host_isa(plan, opt, true)?;
    let builder = ObjectBuilder::new(isa, "zed_loop_kernel", default_libcall_names())
        .map_err(crate::CodegenError::from)?;
    let mut obj = ObjectModule::new(builder);
    let _ = lower_plan_into_module(&mut obj, plan.exec_plan, plan.body.as_ref())?;
    obj.finish()
        .emit()
        .map_err(backend_err)
        .map_err(LoopGenError::from)
}

/// Returns the formatted Cranelift CLIF IR emitted for `plan` (used for static
/// inspection verifying zero boundary guards in the unswitched interior kernel).
pub fn dump_loop_kernel_clif(plan: &LoopGenPlan) -> Result<String, LoopGenError> {
    let isa = verified_host_isa(plan, OptLevel::Speed, false)?;
    let target_cfg = isa.frontend_config();
    let (spec_a, spec_b) = plan_kernel_specs(plan.exec_plan, plan.body.as_ref());
    let mut out = String::new();
    for spec in [Some(spec_a), spec_b].into_iter().flatten() {
        let mut func = Function::new();
        init_i64_sig(&mut func.signature, spec.param_count);
        build_spec_ir(&mut func, target_cfg, spec);
        out.push_str("; ");
        out.push_str(spec.name);
        out.push('\n');
        out.push_str(&func.display().to_string());
        out.push('\n');
    }
    Ok(out)
}
