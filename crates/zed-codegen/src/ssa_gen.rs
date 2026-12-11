//! Modular Cranelift SSA lowering for `R4` generations:
//! - `O(|Delta| log n)` `PrimOp::CollPatch` (`zed_rt_pvec_patch`, `zed_rt_pvec_splice`,
//!   `zed_rt_pmap_patch`),
//! - `FrameRing` / `FrameBank` C-ABI native lowering (`ZirModule.frame_plans`),
//! - `Theta` scalar `loop_gen` & `d`-D hyperplane wavefront JIT/AOT lowering
//!   (`R4-01b/frame-ring`, `R4-01b/patch-splice`, `R4-01b/par-seq-upd`, `R5-03/ddg-rt-wave`).

#[path = "ssa_gen_rt.rs"]
mod ssa_gen_rt;

use cranelift_codegen::ir::{
    Function, InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_rt::{HyperplaneSchedule, RtContext, WavefrontCellCb, Word, abi};
use zed_zir::{
    COLL_PATCH_FLAG_MAP, COLL_PATCH_FLAG_SPLICE, ConstVal, FrameWindowPlan, NodeId, NodeKind,
    PrimOp, RegionId, ThetaRetentionSpec, ValueId, ValueOrigin, ZirModule,
};

pub use self::ssa_gen_rt::GenRtSymbols;
pub(crate) use self::ssa_gen_rt::{declare_gen_rt_symbols, register_gen_rt_symbols};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::loop_gen::LoopGenError;
use crate::loop_gen_body::LoopBodyProgram;
use crate::loop_gen_body_ssa::{FailSink, emit_body_ssa};
use crate::ssa_lower::FuncLowerCtx;
use crate::{CodegenError, OptLevel, backend_err, host_isa, host_isa_pic};

fn const_val_of(zir: &ZirModule, vid: ValueId) -> Option<&ConstVal> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    zir.const_val(cid)
}

fn const_int_of(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    match const_val_of(zir, vid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

fn const_atom_id_of(zir: &ZirModule, vid: ValueId) -> Option<u32> {
    match const_val_of(zir, vid)? {
        ConstVal::Atom(sym) => Some(sym.0),
        _ => None,
    }
}

fn store_u32_array(builder: &mut FunctionBuilder<'_>, vals: &[u32; 7]) -> Value {
    let slot =
        builder.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 28, 2));
    for (idx, &v) in vals.iter().enumerate() {
        let iv = builder.ins().iconst(types::I32, i64::from(v));
        builder
            .ins()
            .stack_store(types::I64, iv, slot, (idx * 4) as i32);
    }
    builder.ins().stack_addr(types::I64, slot, 0)
}

/// Lowers [`PrimOp::CollPatch`] directly into an `O(|Delta| log n)` C-ABI call
/// to `zed_rt_pvec_patch`, `zed_rt_pvec_splice`, or `zed_rt_pmap_patch`.
pub(crate) fn try_emit_gen_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    _nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if op != PrimOp::CollPatch || inputs.len() < 3 {
        return None;
    }
    let flags = const_int_of(fl.mctx.zir, inputs[2]).unwrap_or(0) as u32;
    let mut atom_ids = [0u32; 7];
    for (slot_i, dest) in atom_ids.iter_mut().enumerate() {
        if let Some(&vid) = inputs.get(3 + slot_i) {
            *dest = const_atom_id_of(fl.mctx.zir, vid).unwrap_or(0);
        }
    }
    let coll_v = fl.val(inputs[0]);
    let delta_v = fl.val(inputs[1]);
    let (ct, cp) = box_to_word(&mut fl.builder, coll_v);
    let (dt, dp) = box_to_word(&mut fl.builder, delta_v);
    let flags_v = fl.builder.ins().iconst(types::I32, i64::from(flags));
    let atoms_ptr = store_u32_array(&mut fl.builder, &atom_ids);
    let sym = if (flags & COLL_PATCH_FLAG_MAP) != 0 {
        fl.mctx.rt.gen_ops.pmap_patch
    } else if (flags & COLL_PATCH_FLAG_SPLICE) != 0 {
        fl.mctx.rt.gen_ops.pvec_splice
    } else {
        fl.mctx.rt.gen_ops.pvec_patch
    };
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, ct, cp, dt, dp, flags_v, atoms_ptr]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    Some(unbox_from_word(&mut fl.builder, out_repr, rt, rp))
}

/// Modular `ssa_ctrl::emit_theta` hook wiring scalar `loop_gen` and attached
/// generation / frame-window loop optimizations cleanly into SSA lowering.
pub(crate) fn try_lower_theta_gen<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
) -> Option<Vec<SsaVal>> {
    crate::loop_gen_body_ssa::try_lower_theta_loop_gen(fl, body, body_params)
}

/// Finalized native Cranelift JIT kernel for a `d`-D hyperplane wavefront cell
/// body (`WavefrontCellCb`), driven via `zed_rt_wavefront_hyperplane_run`.
pub struct CompiledWavefrontHyperplaneKernel {
    _jit: JITModule,
    schedule: HyperplaneSchedule,
    cell_fn: WavefrontCellCb,
}

impl CompiledWavefrontHyperplaneKernel {
    /// Borrows the validated `d`-D [`HyperplaneSchedule`].
    #[must_use]
    pub const fn schedule(&self) -> &HyperplaneSchedule {
        &self.schedule
    }

    /// Returns the compiled C-ABI [`WavefrontCellCb`] entrypoint.
    #[must_use]
    pub const fn cell_fn(&self) -> WavefrontCellCb {
        self.cell_fn
    }
}

fn build_wavefront_cell_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    body: &LoopBodyProgram,
    dims: usize,
) {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps = b.block_params(entry);
    let (coords_ptr, flat_idx, grid_ptr, fail_atom_out) = (ps[0], ps[2], ps[3], ps[5]);
    let mut args = Vec::with_capacity(body.param_count as usize);
    let coord_n = dims.min(body.param_count as usize);
    for d in 0..coord_n {
        let off = (d * std::mem::size_of::<usize>()) as i32;
        let c = b
            .ins()
            .load(types::I64, MachMemFlags::trusted(), coords_ptr, off);
        args.push(c);
    }
    if args.len() < body.param_count as usize {
        args.push(flat_idx);
    }
    if args.len() < body.param_count as usize {
        let cur_off = b.ins().ishl_imm_u(flat_idx, 3);
        let cur_addr = b.ins().iadd(grid_ptr, cur_off);
        let cur = b
            .ins()
            .load(types::I64, MachMemFlags::trusted(), cur_addr, 0);
        args.push(cur);
    }
    while args.len() < body.param_count as usize {
        args.push(b.ins().iconst(types::I64, 0));
    }
    let val = emit_body_ssa(&mut b, body, &args, FailSink::BoundaryOut { fail_atom_out });
    b.ins().return_(&[val]);
    b.finalize(target_cfg);
}

fn make_wavefront_cell_sig<M: Module>(m: &M) -> cranelift_codegen::ir::Signature {
    make_sig(m, &[types::I64; 6], &[types::I64])
}

fn compile_wavefront_hyperplane_jit_inner(
    schedule: HyperplaneSchedule,
    body: &LoopBodyProgram,
    opt: OptLevel,
) -> Result<CompiledWavefrontHyperplaneKernel, CodegenError> {
    let isa = host_isa(opt)?;
    let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
    register_gen_rt_symbols(&mut builder);
    let mut jit = JITModule::new(builder);
    let sig = make_wavefront_cell_sig(&jit);
    let fid = jit.declare_function("zed_wf_hyperplane_cell", Linkage::Export, &sig)?;
    let mut ctx = jit.make_context();
    ctx.func.signature = sig;
    build_wavefront_cell_ir(&mut ctx.func, jit.target_config(), body, schedule.dims());
    jit.define_function(fid, &mut ctx)?;
    jit.clear_context(&mut ctx);
    jit.finalize_definitions()?;
    let ptr = jit.get_finalized_function(fid);
    #[expect(
        unsafe_code,
        reason = "transmuting finalized Cranelift JIT WavefrontCellCb matching make_wavefront_cell_sig"
    )]
    // SAFETY: `zed_wf_hyperplane_cell` was compiled with exact `WavefrontCellCb` ABI and finalized.
    let cell_fn: WavefrontCellCb = unsafe { std::mem::transmute(ptr) };
    Ok(CompiledWavefrontHyperplaneKernel {
        _jit: jit,
        schedule,
        cell_fn,
    })
}

/// Compiles a verified [`LoopBodyProgram`] into a native Cranelift JIT
/// [`WavefrontCellCb`] paired with a validated `d`-D [`HyperplaneSchedule`].
pub fn compile_wavefront_hyperplane_jit(
    schedule: HyperplaneSchedule,
    body: &LoopBodyProgram,
    opt: OptLevel,
) -> Result<CompiledWavefrontHyperplaneKernel, LoopGenError> {
    body.validate_structural()?;
    compile_wavefront_hyperplane_jit_inner(schedule, body, opt).map_err(LoopGenError::Codegen)
}

fn emit_wavefront_hyperplane_object_inner(
    schedule: &HyperplaneSchedule,
    body: &LoopBodyProgram,
    opt: OptLevel,
) -> Result<Vec<u8>, CodegenError> {
    let isa = host_isa_pic(opt)?;
    let builder = ObjectBuilder::new(isa, "zed_wf_hyperplane", default_libcall_names())?;
    let mut obj = ObjectModule::new(builder);
    let sig = make_wavefront_cell_sig(&obj);
    let fid = obj.declare_function("zed_wf_hyperplane_cell", Linkage::Export, &sig)?;
    let mut ctx = obj.make_context();
    ctx.func.signature = sig;
    build_wavefront_cell_ir(&mut ctx.func, obj.target_config(), body, schedule.dims());
    obj.define_function(fid, &mut ctx)?;
    obj.clear_context(&mut ctx);
    obj.finish().emit().map_err(backend_err)
}

/// Emits a standalone relocatable AOT ELF `.o` object containing the compiled
/// `d`-D hyperplane wavefront cell kernel.
pub fn emit_wavefront_hyperplane_object(
    schedule: &HyperplaneSchedule,
    body: &LoopBodyProgram,
    opt: OptLevel,
) -> Result<Vec<u8>, LoopGenError> {
    body.validate_structural()?;
    emit_wavefront_hyperplane_object_inner(schedule, body, opt).map_err(LoopGenError::Codegen)
}

/// Executes `kernel` over `dims` and `grid` via `zed_rt_wavefront_hyperplane_run`
/// across `workers` (`1` = sequential, `> 1` = parallel `HeartbeatScheduler`),
/// returning `Ok(())`, or `Err(atom_id)` on cell failure / invalid schedule.
pub fn exec_wavefront_hyperplane_jit(
    kernel: &CompiledWavefrontHyperplaneKernel,
    dims: &[usize],
    deps: &[&[i32]],
    grid: &mut [i64],
    workers: usize,
) -> Result<(), i64> {
    let normal = kernel.schedule.normal();
    let d = normal.len();
    let mut flat_deps = Vec::with_capacity(deps.len() * d);
    for dep in deps {
        if dep.len() != d {
            return Err(-2);
        }
        flat_deps.extend_from_slice(dep);
    }
    let mut fail_w = 0usize;
    let mut fail_c = 0usize;
    #[expect(
        unsafe_code,
        reason = "invoking zed_rt_wavefront_hyperplane_run with validated slices and JIT WavefrontCellCb"
    )]
    // SAFETY: All slices are valid and live; `kernel` owns the finalized JIT code for this call.
    let rc = unsafe {
        abi::zed_rt_wavefront_hyperplane_run(
            dims.as_ptr(),
            dims.len(),
            normal.as_ptr(),
            flat_deps.as_ptr(),
            deps.len(),
            grid.as_mut_ptr(),
            grid.len(),
            workers,
            kernel.cell_fn,
            std::ptr::null(),
            &raw mut fail_w,
            &raw mut fail_c,
        )
    };
    if rc == -1 { Ok(()) } else { Err(rc) }
}

/// Encodes a [`ThetaRetentionSpec`] into the `(tag, cap)` C-ABI pair accepted by
/// [`abi::zed_rt_frame_ring_new`].
#[must_use]
pub const fn retention_to_abi_tag_cap(ret: ThetaRetentionSpec) -> (u8, u32) {
    match ret {
        ThetaRetentionSpec::InPlaceZero => (0, 0),
        ThetaRetentionSpec::FixedRing(k) => (1, k),
        ThetaRetentionSpec::BoundedHistory(n) => (2, n),
        ThetaRetentionSpec::FullHistory => (3, 0),
    }
}

/// Executes a validated [`FrameWindowPlan`] end-to-end against `zed-rt`'s C-ABI
/// `zed_rt_frame_ring_*` symbols (preloading `sentinels`, pushing `frames`,
/// querying `frames[-query_k]` slot `query_slot`, and releasing cleanly so
/// `ctx.heap.live_objects() == 0`).
pub fn exec_frame_plan_via_cabi(
    ctx: &mut RtContext,
    plan: &FrameWindowPlan,
    sentinels: &[&[Word]],
    frames: &[&[Word]],
    query_k: u64,
    query_slot: usize,
    oob_atom: u32,
) -> Result<Word, CodegenError> {
    let slot_count = plan.vars.len();
    let ret = plan
        .vars
        .first()
        .map_or(ThetaRetentionSpec::InPlaceZero, |v| v.retention);
    let (tag, cap) = retention_to_abi_tag_cap(ret);
    let ring = abi::zed_rt_frame_ring_new(tag, cap, slot_count);
    if ring.is_null() {
        return Err(CodegenError::Runtime(
            "zed_rt_frame_ring_new returned null".to_owned(),
        ));
    }
    let ctx_ptr = ctx as *mut RtContext;
    #[expect(
        unsafe_code,
        reason = "exercising FrameRing C-ABI lifecycle with valid exclusive RtContext and live ring"
    )]
    // SAFETY: `ring` is non-null from `zed_rt_frame_ring_new`; `ctx_ptr` is exclusively borrowed;
    // every frame slice has length checked by `zed_rt_frame_ring_push*`; `ring` is freed before return.
    let result = unsafe {
        for s in sentinels {
            let r = abi::zed_rt_frame_ring_push_sentinel(ctx_ptr, ring, s.as_ptr(), s.len());
            if !r.is_unit() {
                abi::zed_rt_frame_ring_free(ctx_ptr, ring);
                return Ok(r);
            }
        }
        for f in frames {
            let r = abi::zed_rt_frame_ring_push(ctx_ptr, ring, f.as_ptr(), f.len());
            if !r.is_unit() {
                abi::zed_rt_frame_ring_free(ctx_ptr, ring);
                return Ok(r);
            }
        }
        let got = abi::zed_rt_frame_ring_get_rel(ctx_ptr, ring, query_k, query_slot, oob_atom);
        abi::zed_rt_frame_ring_free(ctx_ptr, ring);
        got
    };
    Ok(result)
}

#[cfg(test)]
#[path = "ssa_gen_tests.rs"]
mod tests;
