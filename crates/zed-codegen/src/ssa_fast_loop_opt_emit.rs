//! Cranelift IR emission for fast-loop strength reduction and scalar shift-register
//! forwarding (`ssa_fast_loop_opt` emission submodule).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, DataFlowGraph, InstBuilder, InstructionData, MachMemFlags, Opcode, Value,
    ValueDef, types,
};
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};

use super::{
    FastHeaderOptScope, FastLoopOptPlan, FastLoopOptState, MAX_SHIFT_OFFSET, ShiftReadAction,
};
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::ssa_flat_licm::HoistedFlatArray;
use crate::ssa_flat_vec::{FLAT_DATA_OFF, emit_flat_get_load};
use crate::ssa_lower::FuncLowerCtx;

pub(crate) fn append_fast_header_opt_params<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    fast_header: Block,
    opt_plan: &FastLoopOptPlan,
) {
    for _ in &opt_plan.pinned_arr_ptrs {
        fl.builder.append_block_param(fast_header, types::I64);
    }
    for _ in &opt_plan.pinned_pushes {
        fl.builder.append_block_param(fast_header, types::I64);
    }
    for &(_, sv) in &opt_plan.pinned_scalars {
        let ty = match sv {
            SsaVal::F64(_) => types::F64,
            _ => types::I64,
        };
        fl.builder.append_block_param(fast_header, ty);
    }
    for sh in &opt_plan.shifts {
        let ty = if sh.want_tag == ObjTag::FlatF64 {
            types::F64
        } else {
            types::I64
        };
        fl.builder.append_block_param(fast_header, ty);
    }
}

/// Emits pre-offset push bases and initial shift-register loads in `fast_entry`,
/// returning the extra `BlockArg`s to append to the `fast_entry -> fast_header` jump.
pub(crate) fn emit_fast_entry_opt_args<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    iv0: Value,
    opt_plan: &FastLoopOptPlan,
) -> Vec<BlockArg> {
    let mut args = Vec::with_capacity(
        opt_plan.pinned_arr_ptrs.len()
            + opt_plan.pinned_pushes.len()
            + opt_plan.pinned_scalars.len()
            + opt_plan.shifts.len(),
    );
    for &aptr in &opt_plan.pinned_arr_ptrs {
        args.push(BlockArg::Value(aptr));
    }
    for &(_, ap, base_off) in &opt_plan.pinned_pushes {
        let off_bytes = fl.builder.ins().ishl_imm_s(base_off, 3);
        let with_off = fl.builder.ins().iadd(ap, off_bytes);
        let write_base = fl
            .builder
            .ins()
            .iadd_imm_s(with_off, i64::from(FLAT_DATA_OFF));
        args.push(BlockArg::Value(write_base));
    }
    for &(_, sv) in &opt_plan.pinned_scalars {
        match sv {
            SsaVal::I64(v) | SsaVal::F64(v) => args.push(BlockArg::Value(v)),
            _ => {}
        }
    }
    let mf = MachMemFlags::trusted();
    for sh in &opt_plan.shifts {
        let off = fl.builder.ins().ishl_imm_s(iv0, 3);
        let ptr = fl.builder.ins().iadd(sh.arr_ptr, off);
        let disp = FLAT_DATA_OFF + (sh.lo_off * 8) as i32;
        let ty = if sh.want_tag == ObjTag::FlatF64 {
            types::F64
        } else {
            types::I64
        };
        let init_v = fl.builder.ins().load(ty, mf, ptr, disp);
        args.push(BlockArg::Value(init_v));
    }
    args
}

/// Installs pinned block parameters and shift-register state inside `fast_header`.
pub(crate) fn enter_fast_header_opt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    fast_header: Block,
    base_param_count: usize,
    opt_plan: &FastLoopOptPlan,
) -> FastHeaderOptScope {
    let extra: Vec<Value> = fl.builder.block_params(fast_header)[base_param_count..].to_vec();
    let mut cursor = 0usize;
    let iv_val = opt_plan.iv_pvid.and_then(|v| match fl.val(v) {
        SsaVal::I64(x) => Some(x),
        _ => None,
    });
    let mut state = FastLoopOptState {
        iv_val,
        ..FastLoopOptState::default()
    };
    let mut invariant_params = Vec::new();
    for &orig_ptr in &opt_plan.pinned_arr_ptrs {
        let p = extra[cursor];
        cursor += 1;
        state.pinned_arr_ptrs.insert(orig_ptr, p);
        invariant_params.push(p);
    }
    for &(pvid, _, _) in &opt_plan.pinned_pushes {
        let p = extra[cursor];
        cursor += 1;
        state.pinned_push_bases.insert(pvid, p);
        invariant_params.push(p);
    }
    let mut saved_scalars = Vec::with_capacity(opt_plan.pinned_scalars.len());
    for &(vid, orig_sv) in &opt_plan.pinned_scalars {
        let p = extra[cursor];
        cursor += 1;
        invariant_params.push(p);
        saved_scalars.push((vid, orig_sv));
        let pinned_sv = match orig_sv {
            SsaVal::F64(_) => SsaVal::F64(p),
            _ => SsaVal::I64(p),
        };
        fl.set_val(vid, pinned_sv);
    }
    let mut shift_params = Vec::with_capacity(opt_plan.shifts.len());
    for (slot, sh) in opt_plan.shifts.iter().enumerate() {
        let p = extra[cursor];
        cursor += 1;
        shift_params.push(p);
        state.shift_reads.insert(
            (sh.arr_ptr, sh.lo_off),
            ShiftReadAction::UseCarried(p, sh.want_tag),
        );
        let hi_disp = FLAT_DATA_OFF + ((sh.lo_off + 1) * 8) as i32;
        state.shift_reads.insert(
            (sh.arr_ptr, sh.lo_off + 1),
            ShiftReadAction::LoadAndFeed {
                slot,
                disp: hi_disp,
                want_tag: sh.want_tag,
            },
        );
        state.shift_next.push(None);
    }
    let prev_state = std::mem::replace(&mut fl.mctx.ext.o15b.fast_loop_opt, state);
    FastHeaderOptScope {
        prev_state,
        saved_scalars,
        invariant_params,
        shift_params,
    }
}

/// Emits a zero-branch, zero-slow-block `FlatI64`/`FlatF64` load inside a
/// preheader-verified `FastLoopPlan`, applying shift-register promotion,
/// constant index-offset folding, and pinned base pointers when available.
pub(crate) fn emit_fast_loop_array_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    h: HoistedFlatArray,
    idx_reg: Value,
    out_repr: ValRepr,
) -> SsaVal {
    let base_ptr = fl
        .mctx
        .ext
        .o15b
        .fast_loop_opt
        .pinned_arr_ptrs
        .get(&h.ptr)
        .copied()
        .unwrap_or(h.ptr);
    let iv_val = fl.mctx.ext.o15b.fast_loop_opt.iv_val;
    let iv_off = iv_val.and_then(|iv| match_clif_iv_plus_const(&fl.builder.func.dfg, idx_reg, iv));

    if let (Some(iv), Some(off)) = (iv_val, iv_off) {
        if let Some(action) = fl
            .mctx
            .ext
            .o15b
            .fast_loop_opt
            .shift_reads
            .get(&(h.ptr, off))
            .copied()
        {
            match action {
                ShiftReadAction::UseCarried(v, want_tag) => {
                    return wrap_flat_scalar(fl, v, want_tag, out_repr);
                }
                ShiftReadAction::LoadAndFeed {
                    slot,
                    disp,
                    want_tag,
                } => {
                    let mf = MachMemFlags::trusted();
                    let bytes = fl.builder.ins().ishl_imm_s(iv, 3);
                    let ptr = fl.builder.ins().iadd(base_ptr, bytes);
                    let ty = if want_tag == ObjTag::FlatF64 {
                        types::F64
                    } else {
                        types::I64
                    };
                    let v = fl.builder.ins().load(ty, mf, ptr, disp);
                    if let Some(cell) = fl.mctx.ext.o15b.fast_loop_opt.shift_next.get_mut(slot) {
                        *cell = Some(v);
                    }
                    return wrap_flat_scalar(fl, v, want_tag, out_repr);
                }
            }
        }
        if off > 0 {
            let mf = MachMemFlags::trusted();
            let bytes = fl.builder.ins().ishl_imm_s(iv, 3);
            let ptr = fl.builder.ins().iadd(base_ptr, bytes);
            let disp = FLAT_DATA_OFF + (off * 8) as i32;
            let ty = if h.want_tag == ObjTag::FlatF64 {
                types::F64
            } else {
                types::I64
            };
            let v = fl.builder.ins().load(ty, mf, ptr, disp);
            return wrap_flat_scalar(fl, v, h.want_tag, out_repr);
        }
    }
    let tag_val = fl.builder.ins().iconst(types::I64, h.want_tag as i64);
    emit_flat_get_load(&mut fl.builder, base_ptr, idx_reg, tag_val, out_repr)
}

fn wrap_flat_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    val: Value,
    want_tag: ObjTag,
    out_repr: ValRepr,
) -> SsaVal {
    match (want_tag, out_repr) {
        (_, ValRepr::UnboxedI64) => SsaVal::I64(val),
        (_, ValRepr::UnboxedF64) => SsaVal::F64(val),
        (ObjTag::FlatF64, _) => {
            let wt = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
            let bits = fl
                .builder
                .ins()
                .bitcast(types::I64, MachMemFlags::new(), val);
            SsaVal::Word(wt, bits)
        }
        _ => {
            let wt = fl.builder.ins().iconst(types::I64, tag::INT as i64);
            SsaVal::Word(wt, val)
        }
    }
}

pub(crate) fn match_clif_iv_plus_const(
    dfg: &DataFlowGraph,
    val: Value,
    iv_val: Value,
) -> Option<i64> {
    let v = dfg.resolve_aliases(val);
    let iv = dfg.resolve_aliases(iv_val);
    if v == iv {
        return Some(0);
    }
    let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
        return None;
    };
    match dfg.insts[inst] {
        InstructionData::Binary {
            opcode: Opcode::Iadd,
            args: [a, b],
        } => {
            let ra = dfg.resolve_aliases(a);
            let rb = dfg.resolve_aliases(b);
            if ra == iv {
                clif_small_iconst(dfg, rb)
            } else if rb == iv {
                clif_small_iconst(dfg, ra)
            } else {
                None
            }
        }

        _ => None,
    }
}

fn clif_small_iconst(dfg: &DataFlowGraph, v: Value) -> Option<i64> {
    let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
        return None;
    };
    let InstructionData::UnaryImm {
        opcode: Opcode::Iconst,
        imm,
    } = dfg.insts[inst]
    else {
        return None;
    };
    let k = i64::from(imm);
    (0..=MAX_SHIFT_OFFSET).contains(&k).then_some(k)
}

/// Emits an alias-inequality check (`arr_ptr != push_ptr`) into `ok` for every
/// shift-register pair that coexists with a `FastPushGuard`.
pub(crate) fn and_shift_alias_guards<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mut ok: Value,
    opt_plan: &FastLoopOptPlan,
) -> Value {
    for &(arr_ptr, push_ptr) in &opt_plan.alias_check_pairs {
        let ne = fl.builder.ins().icmp(IntCC::NotEqual, arr_ptr, push_ptr);
        ok = fl.builder.ins().band(ok, ne);
    }
    ok
}

/// Packs `vals` into `BlockArg`s for `reprs` (helper for `fast_header` edges).
pub(crate) fn pack_ssa_block_args<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vals: &[SsaVal],
    reprs: &[ValRepr],
) -> Vec<BlockArg> {
    let mut raw = Vec::with_capacity(reprs.len() * 2);
    for (&v, &r) in vals.iter().zip(reprs) {
        convert_repr(&mut fl.builder, v, r).push_values(&mut raw);
    }
    raw.into_iter().map(BlockArg::Value).collect()
}

/// Emits the fast-loop backedge/exit branch when extra strength-reduced / shift-register
/// header parameters are active.
#[expect(
    clippy::too_many_arguments,
    reason = "fast-loop branch threads header/exit blocks, reprs, and opt scope"
)]
pub(crate) fn emit_fast_branch_with_opt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: zed_zir::RegionId,
    cond_b: Value,
    next_carried: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    fast_header: Block,
    fast_exit: Block,
    opt_scope: FastHeaderOptScope,
) {
    crate::ssa_lower_frame::drop_frame_scope_slots(fl, body);
    let mut back_args = pack_ssa_block_args(fl, next_carried, param_reprs);
    opt_scope.append_backedge_args(fl, &mut back_args);
    let exit_args = pack_ssa_block_args(fl, next_carried, out_reprs);
    fl.builder
        .ins()
        .brif(cond_b, fast_header, &back_args, fast_exit, &exit_args);
    opt_scope.restore(fl);
}
