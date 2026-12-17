//! Cranelift SSA fast-path call emitter for extracted declarative 2D `Ring2`
//! hyperplane families (`Wave O3-B` / `P0-5`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use core::mem::{offset_of, size_of};

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, InstBuilder, MachMemFlags, StackSlot, StackSlotData, StackSlotKind, Value,
    types,
};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::abi::{
    WF_FAM_A_IS_U8, WF_FAM_B_IS_U8, WF_FAM_HAS_A, WF_FAM_HAS_A_DEFAULT, WF_FAM_HAS_B,
    WF_FAM_HAS_B_DEFAULT, WF_FAM_NEEDS_LAST_COL, WF_FAM_UNBOXED_PROVEN, WavefrontFamily2DCallArgs,
};
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{
    SsaVal, ValRepr, box_to_word, convert_repr, jump_with_results, unbox_from_word,
};
use crate::loop_gen_body::LoopBodyProgram;
use crate::loop_gen_body_ssa::{FailSink, emit_body_ssa};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_flat_vec::{FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_vec_backends::BackendKernelBundle;
use crate::strategy::TargetKind;
use crate::wavefront_tiled::extract::{ExtractedWavefront2DFamily, extract_wavefront_2d_families};
use crate::wavefront_tiled::unswitch::SeqElemKind;
use crate::wavefront_tiled::{
    WavefrontDispatchPolicy, WavefrontEmitOut, detect_certified_wavefront_2d_thetas,
    lower_wavefront_tiled_2d_family_into_module, lower_wavefront_tiled_2d_into_module,
};

/// Lowered Cranelift handles for one certified declarative 2D `Ring2` family.
#[derive(Clone, Debug)]
pub struct LoweredWavefront2DFamily {
    /// Extracted ZIR family descriptor (bounds, sequences, captures, bodies).
    pub extracted: ExtractedWavefront2DFamily,
    /// Compiled `{symbol}_dispatch` Cranelift function ID.
    pub disp_fid: ClifFuncId,
    /// Compiled `{symbol}_col0` Cranelift function ID.
    pub col0_fid: ClifFuncId,
    /// True when `--no-threads` or single-core target forces `workers = 1`.
    pub force_single_worker: bool,
}

fn as_i64<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vid: ValueId) -> Value {
    let v = fl.val(vid);
    match convert_repr(&mut fl.builder, v, ValRepr::UnboxedI64) {
        SsaVal::I64(v) => v,
        _ => fl.builder.ins().iconst(types::I64, 0),
    }
}

fn store_i64_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slot: StackSlot,
    off: usize,
    v: Value,
) {
    fl.builder
        .ins()
        .stack_store(types::I64, v, slot, off as i32);
}

fn store_word_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slot: StackSlot,
    off: usize,
    val: SsaVal,
) {
    let (tag_v, payload) = box_to_word(&mut fl.builder, val);
    store_i64_slot(fl, slot, off, tag_v);
    store_i64_slot(fl, slot, off + 8, payload);
}

fn load_word_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slot: StackSlot,
    repr: ValRepr,
) -> SsaVal {
    let tag_v = fl.builder.ins().stack_load(types::I64, types::I64, slot, 0);
    let payload = fl.builder.ins().stack_load(types::I64, types::I64, slot, 8);
    unbox_from_word(&mut fl.builder, repr, tag_v, payload)
}

fn build_flags(fam: &ExtractedWavefront2DFamily) -> u64 {
    let mut flags = 0u64;
    if fam.needs_last_col {
        flags |= WF_FAM_NEEDS_LAST_COL;
    }
    if let Some(a) = fam.a_seq {
        flags |= WF_FAM_HAS_A;
        if a.kind == SeqElemKind::U8 {
            flags |= WF_FAM_A_IS_U8;
        }
        if a.default_val.is_some() {
            flags |= WF_FAM_HAS_A_DEFAULT;
        }
    }
    if let Some(b) = fam.b_seq {
        flags |= WF_FAM_HAS_B;
        if b.kind == SeqElemKind::U8 {
            flags |= WF_FAM_B_IS_U8;
        }
        if b.default_val.is_some() {
            flags |= WF_FAM_HAS_B_DEFAULT;
        }
    }
    if fam.unboxed_proven {
        flags |= WF_FAM_UNBOXED_PROVEN;
    }
    flags
}

fn build_extras<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    extra_vals: &[ValueId],
) -> (Value, Vec<Value>) {
    if extra_vals.is_empty() {
        return (fl.builder.ins().iconst(types::I64, 0), Vec::new());
    }
    let bytes = (extra_vals.len() * 8) as u32;
    let slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        bytes,
        3,
    ));
    let mut loaded = Vec::with_capacity(extra_vals.len());
    for (idx, &ev) in extra_vals.iter().enumerate() {
        let iv = as_i64(fl, ev);
        store_i64_slot(fl, slot, idx * 8, iv);
        loaded.push(iv);
    }
    (fl.builder.ins().stack_addr(types::I64, slot, 0), loaded)
}

/// For zero-origin 2D DPs (`start_idx == 0`), initializes unique `FlatI64` `row0[0..=n]`
/// inline with `row0_body(j, extras...)` before calling `wf_tiled_2d_family_run`.
/// Branches to `fb_blk` without mutation if `m <= 0`, `n < 0`, or `row0` is not a unique
/// `FlatI64` of length `>= n + 1`.
fn emit_row0_init_guard<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    row0_prog: &LoopBodyProgram,
    row0_val: SsaVal,
    m_val: Value,
    n_val: Value,
    extras: &[Value],
    fb_blk: Block,
) {
    let mf = MachMemFlags::trusted();
    let (w_tag, w_ptr) = box_to_word(&mut fl.builder, row0_val);
    let m_pos = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThan, m_val, 0);
    let n_nn = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, n_val, 0);
    let is_hp = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, w_tag, tag::HEAP_PTR as i64);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, w_ptr, 0);
    let ok0 = fl.builder.ins().band(m_pos, n_nn);
    let ok1 = fl.builder.ins().band(is_hp, non_null);
    let ok_pre = fl.builder.ins().band(ok0, ok1);

    let (hdr_chk, loop_hdr, loop_body, after_blk) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    fl.builder.ins().brif(ok_pre, hdr_chk, &[], fb_blk, &[]);

    fl.builder.switch_to_block(hdr_chk);
    fl.builder.seal_block(hdr_chk);
    let rc = fl.builder.ins().load(types::I64, mf, w_ptr, FLAT_RC_OFF);
    let otag = fl.builder.ins().uload8(types::I64, mf, w_ptr, FLAT_TAG_OFF);
    let len = fl.builder.ins().uload32(mf, w_ptr, FLAT_LEN_OFF);
    let rc1 = fl.builder.ins().icmp_imm_s(IntCC::Equal, rc, 1);
    let is_flat = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, i64::from(ObjTag::FlatI64 as u8));
    let len_ok = fl.builder.ins().icmp(IntCC::SignedGreaterThan, len, n_val);
    let h0 = fl.builder.ins().band(rc1, is_flat);
    let h_ok = fl.builder.ins().band(h0, len_ok);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let data_ptr = fl.builder.ins().iadd_imm_s(w_ptr, i64::from(FLAT_DATA_OFF));
    fl.builder.append_block_param(loop_hdr, types::I64);
    fl.builder.append_block_param(loop_hdr, types::I64);
    fl.builder.ins().brif(
        h_ok,
        loop_hdr,
        &[BlockArg::Value(zero), BlockArg::Value(data_ptr)],
        fb_blk,
        &[],
    );

    fl.builder.switch_to_block(loop_hdr);
    let (j, ptr) = (
        fl.builder.block_params(loop_hdr)[0],
        fl.builder.block_params(loop_hdr)[1],
    );
    let cont = fl
        .builder
        .ins()
        .icmp(IntCC::SignedLessThanOrEqual, j, n_val);
    fl.builder.ins().brif(cont, loop_body, &[], after_blk, &[]);

    fl.builder.switch_to_block(loop_body);
    fl.builder.seal_block(loop_body);
    let mut args = Vec::with_capacity(1 + extras.len());
    args.push(j);
    args.extend_from_slice(extras);
    let val = emit_body_ssa(&mut fl.builder, row0_prog, &args, FailSink::None);
    fl.builder.ins().store(mf, val, ptr, 0);
    let next_j = fl.builder.ins().iadd_imm_s(j, 1);
    let next_p = fl.builder.ins().iadd_imm_s(ptr, 8);
    fl.builder.ins().jump(
        loop_hdr,
        &[BlockArg::Value(next_j), BlockArg::Value(next_p)],
    );
    fl.builder.seal_block(loop_hdr);

    fl.builder.switch_to_block(after_blk);
    fl.builder.seal_block(after_blk);
}

pub(crate) fn emit_wavefront_2d_fast_path<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wf: &LoweredWavefront2DFamily,
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<(), CodegenError> {
    let fam = &wf.extracted;
    let m_val = as_i64(fl, fam.hi0_v);
    let n_val = as_i64(fl, fam.hi1_v);
    let (extras_ptr, extras_vals) = build_extras(fl, &fam.extra_vals);
    let (ok_blk, fb_blk) = (fl.builder.create_block(), fl.builder.create_block());

    if let Some(row0_prog) = fam.row0_body.as_ref() {
        emit_row0_init_guard(
            fl,
            row0_prog,
            init_vals[1],
            m_val,
            n_val,
            &extras_vals,
            fb_blk,
        );
    }

    let out_row_slot =
        fl.builder
            .create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
    let out_col_slot =
        fl.builder
            .create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
    let out_row_ptr = fl.builder.ins().stack_addr(types::I64, out_row_slot, 0);
    let out_col_ptr = if fam.needs_last_col {
        fl.builder.ins().stack_addr(types::I64, out_col_slot, 0)
    } else {
        fl.builder.ins().iconst(types::I64, 0)
    };

    let args_bytes = size_of::<WavefrontFamily2DCallArgs>() as u32;
    let args_slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        args_bytes,
        3,
    ));
    populate_call_args_slot(
        fl,
        wf,
        args_slot,
        (m_val, n_val, extras_ptr, out_row_ptr, out_col_ptr),
        init_vals,
    );
    let args_ptr = fl.builder.ins().stack_addr(types::I64, args_slot, 0);
    let bridge_ref = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.gen_ops.wf_tiled_2d_family_run, fl.builder.func);
    let call = fl.builder.ins().call(bridge_ref, &[fl.ctx_val, args_ptr]);
    let rc = fl.builder.inst_results(call)[0];
    let ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, rc, 0);
    fl.builder.ins().brif(ok, ok_blk, &[], fb_blk, &[]);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    let next_i = fl.builder.ins().iadd_imm_s(m_val, 1);
    let final_i = convert_repr(&mut fl.builder, SsaVal::I64(next_i), out_reprs[0]);
    let final_row = load_word_slot(fl, out_row_slot, out_reprs[1]);
    let prev_row = convert_repr(&mut fl.builder, init_vals[1], out_reprs[2]);
    let mut fast_outs = vec![final_i, final_row, prev_row];
    if fam.needs_last_col {
        fast_outs.push(load_word_slot(fl, out_col_slot, out_reprs[3]));
    }
    for k in fast_outs.len()..out_reprs.len() {
        fast_outs.push(convert_repr(&mut fl.builder, init_vals[k], out_reprs[k]));
    }
    jump_with_results(&mut fl.builder, exit_blk, &fast_outs, out_reprs);

    fl.builder.switch_to_block(fb_blk);
    fl.builder.seal_block(fb_blk);
    jump_with_results(&mut fl.builder, header_blk, init_vals, param_reprs);
    Ok(())
}

fn populate_call_args_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wf: &LoweredWavefront2DFamily,
    args_slot: StackSlot,
    ptrs: (Value, Value, Value, Value, Value),
    init_vals: &[SsaVal],
) {
    let fam = &wf.extracted;
    let (m_val, n_val, extras_ptr, out_row_ptr, out_col_ptr) = ptrs;
    let init_col_v = if fam.needs_last_col {
        init_vals[3]
    } else {
        SsaVal::Unit
    };
    let a_val = fam.a_seq.map_or(SsaVal::Unit, |s| fl.val(s.value));
    let b_val = fam.b_seq.map_or(SsaVal::Unit, |s| fl.val(s.value));
    for (off, val) in [
        (offset_of!(WavefrontFamily2DCallArgs, row0), init_vals[1]),
        (
            offset_of!(WavefrontFamily2DCallArgs, scratch_row),
            init_vals[2],
        ),
        (offset_of!(WavefrontFamily2DCallArgs, init_col), init_col_v),
        (offset_of!(WavefrontFamily2DCallArgs, a_seq), a_val),
        (offset_of!(WavefrontFamily2DCallArgs, b_seq), b_val),
    ] {
        store_word_slot(fl, args_slot, off, val);
    }
    let a_def = fl.builder.ins().iconst(
        types::I64,
        fam.a_seq.and_then(|s| s.default_val).unwrap_or(0),
    );
    let b_def = fl.builder.ins().iconst(
        types::I64,
        fam.b_seq.and_then(|s| s.default_val).unwrap_or(0),
    );
    let flags_v = fl.builder.ins().iconst(types::I64, build_flags(fam) as i64);
    let workers_v = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(wf.force_single_worker));
    let col0_ref = fl
        .mctx
        .clif
        .declare_func_in_func(wf.col0_fid, fl.builder.func);
    let col0_addr = fl.builder.ins().func_addr(types::I64, col0_ref);
    let disp_ref = fl
        .mctx
        .clif
        .declare_func_in_func(wf.disp_fid, fl.builder.func);
    let disp_addr = fl.builder.ins().func_addr(types::I64, disp_ref);
    let elen_v = fl
        .builder
        .ins()
        .iconst(types::I64, fam.extra_vals.len() as i64);
    for (off, val) in [
        (offset_of!(WavefrontFamily2DCallArgs, m), m_val),
        (offset_of!(WavefrontFamily2DCallArgs, n), n_val),
        (offset_of!(WavefrontFamily2DCallArgs, a_default), a_def),
        (offset_of!(WavefrontFamily2DCallArgs, b_default), b_def),
        (offset_of!(WavefrontFamily2DCallArgs, flags), flags_v),
        (offset_of!(WavefrontFamily2DCallArgs, workers), workers_v),
        (offset_of!(WavefrontFamily2DCallArgs, col0_fn), col0_addr),
        (offset_of!(WavefrontFamily2DCallArgs, disp_fn), disp_addr),
        (
            offset_of!(WavefrontFamily2DCallArgs, extras_ptr),
            extras_ptr,
        ),
        (offset_of!(WavefrontFamily2DCallArgs, extras_len), elen_v),
        (
            offset_of!(WavefrontFamily2DCallArgs, out_final_row),
            out_row_ptr,
        ),
        (
            offset_of!(WavefrontFamily2DCallArgs, out_last_col),
            out_col_ptr,
        ),
    ] {
        store_i64_slot(fl, args_slot, off, val);
    }
}

/// Keeps legacy `wavefront_tiled::emit_wavefront_tiled_kernels` linked without touching `wavefront_tiled.rs`.
type LegacyWfEmitFn = fn(
    &ZirModule,
    &ModuleOptPlan,
    &mut cranelift_object::ObjectModule,
    Option<ClifFuncId>,
    TargetKind,
    Option<&BackendKernelBundle>,
) -> Result<WavefrontEmitOut, CodegenError>;
const _: LegacyWfEmitFn = crate::wavefront_tiled::emit_wavefront_tiled_kernels;

/// Lowers only live-dispatched 2D `Ring2` wavefront families (plus any explicitly
/// configured `bundle.wavefront_tiled_plans`), eliminating dead `zed_wf_auto_t*` stubs.
pub(crate) fn emit_real_wavefront_tiled_kernels<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt_wf_tiled: Option<ClifFuncId>,
    target: TargetKind,
    bundle: Option<&BackendKernelBundle>,
) -> Result<WavefrontEmitOut, CodegenError> {
    let no_threads = bundle.is_some_and(|b| b.no_threads);
    let policy = WavefrontDispatchPolicy::for_target(target, no_threads);
    let certified = detect_certified_wavefront_2d_thetas(zir);
    let extracted = extract_wavefront_2d_families(zir, opt);
    let mut families = zed_hash::FastHashMap::default();
    let mut lowered = 0usize;
    for (idx, fam) in extracted.into_iter().enumerate() {
        let sym = format!("zed_wf_fam_t{}_{idx}", fam.outer_theta.0);
        let (disp_fid, col0_fid) =
            lower_wavefront_tiled_2d_family_into_module(clif, rt_wf_tiled, &sym, policy, &fam)?;
        let outer = fam.outer_theta;
        families.insert(
            outer,
            LoweredWavefront2DFamily {
                extracted: fam,
                disp_fid,
                col0_fid,
                force_single_worker: !policy.allows_parallel(),
            },
        );
        lowered += 1;
    }
    if let Some(b) = bundle {
        for plan in &b.wavefront_tiled_plans {
            let _ = lower_wavefront_tiled_2d_into_module(clif, rt_wf_tiled, plan)?;
            lowered += 1;
        }
    }
    Ok((certified.len(), lowered, families))
}

/// Dispatches a `Theta` entry through the lowered 2D wavefront fast path when `nid`
/// was extracted, otherwise jumps straight to `header_blk` with `init_vals`.
pub(crate) fn emit_theta_entry_or_wf_fast_path<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<(), CodegenError> {
    if let Some(wf) = fl.mctx.wavefront_2d_families.get(&nid).cloned() {
        fl.mctx.loop_gen_thetas_lowered += 1;
        emit_wavefront_2d_fast_path(
            fl,
            &wf,
            init_vals,
            param_reprs,
            out_reprs,
            header_blk,
            exit_blk,
        )
    } else {
        jump_with_results(&mut fl.builder, header_blk, init_vals, param_reprs);
        Ok(())
    }
}

#[cfg(test)]
#[path = "o3b_dispatch_cov_tests.rs"]
mod o3b_dispatch_cov_tests;
