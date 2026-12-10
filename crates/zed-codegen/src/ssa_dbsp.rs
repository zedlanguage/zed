//! Native Cranelift SSA lowering and C-ABI symbol registration for DBSP
//! `ZSet`, bounded `Z^-1` delay, integrate (`I`), differentiate (`D`),
//! `.window(...)`, scoped wave, and nested fixpoint operations
//! (`R5-02a`, `R5-03`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;
use zed_zir::{PrimOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::ssa_lower::FuncLowerCtx;

/// Declared Cranelift `FuncId` handles for DBSP C-ABI runtime entrypoints.
#[derive(Clone, Copy, Debug)]
pub struct DbspRtSymbols {
    /// `zed_rt_dbsp_apply(ctx, atoms_lo, atoms_hi, op_t, op_p, a_t, a_p, b_t, b_p, c_t, c_p) -> Word`
    pub dbsp_apply: ClifFuncId,
}

const I64: Type = types::I64;
const WORD: &[Type] = &[I64, I64];
const DBSP_APPLY_ARGS: &[Type] = &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64];

macro_rules! reg_dbsp {
    ($builder:expr => [$($sym:ident),* $(,)?]) => {
        $( $builder.symbol(stringify!($sym), abi::$sym as *const u8); )*
    };
}

/// Registers all DBSP / Z-set / wave / nested-fix C-ABI symbols with Cranelift JIT.
pub(crate) fn register_dbsp_rt_symbols(builder: &mut JITBuilder) {
    reg_dbsp!(builder => [
        zed_rt_dbsp_apply,
        zed_rt_dbsp_live_handles,
        zed_rt_dbsp_handle_free,
        zed_rt_zset_new,
        zed_rt_zset_insert,
        zed_rt_zset_insert_batch,
        zed_rt_zset_add,
        zed_rt_zset_negate,
        zed_rt_zset_filter,
        zed_rt_zset_map,
        zed_rt_zset_join,
        zed_rt_zset_distinct,
        zed_rt_zset_count,
        zed_rt_zset_len,
        zed_rt_zset_weight_of,
        zed_rt_dbsp_delay_new,
        zed_rt_dbsp_delay_step,
        zed_rt_dbsp_integrator_new,
        zed_rt_dbsp_integrator_step,
        zed_rt_dbsp_integrator_len,
        zed_rt_dbsp_integrator_weight_of,
        zed_rt_dbsp_differentiator_new,
        zed_rt_dbsp_differentiator_step,
        zed_rt_dbsp_window_new,
        zed_rt_dbsp_window_push,
        zed_rt_dbsp_window_active,
        zed_rt_dbsp_sliding_window_new,
        zed_rt_dbsp_sliding_window_push,
        zed_rt_dbsp_wave_new,
        zed_rt_dbsp_wave_enter_scope,
        zed_rt_dbsp_wave_leave_scope,
        zed_rt_dbsp_wave_advance,
        zed_rt_dbsp_wave_depth,
        zed_rt_dbsp_wave_validate_graph,
        zed_rt_dbsp_fix_new,
        zed_rt_dbsp_fix_step_reach,
    ]);
}

/// Declares DBSP runtime symbols as external imports in `module`.
pub(crate) fn declare_dbsp_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<DbspRtSymbols, CodegenError> {
    let sig = make_sig(module, DBSP_APPLY_ARGS, WORD);
    let dbsp_apply = module.declare_function("zed_rt_dbsp_apply", Linkage::Import, &sig)?;
    Ok(DbspRtSymbols { dbsp_apply })
}

/// Lowers [`PrimOp::DbspApply`] into a direct C-ABI call to `zed_rt_dbsp_apply`,
/// returning `None` for unrelated primitives.
pub(crate) fn try_emit_dbsp_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if op != PrimOp::DbspApply {
        return None;
    }
    let (ot, op_p) = box_in(fl, inputs, 0);
    let (at, ap) = box_in(fl, inputs, 1);
    let (bt, bp) = box_in(fl, inputs, 2);
    let (ct, cp) = box_in(fl, inputs, 3);
    let atoms = fl.mctx.atoms;
    let lo_bits = u64::from(atoms.invalid) | (u64::from(atoms.out_of_bounds) << 32);
    let hi_bits = u64::from(atoms.boundary) | (u64::from(atoms.alloc_failed) << 32);
    let atoms_lo = fl.builder.ins().iconst(types::I64, lo_bits.cast_signed());
    let atoms_hi = fl.builder.ins().iconst(types::I64, hi_bits.cast_signed());
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.dbsp.dbsp_apply, fl.builder.func);
    let call = fl.builder.ins().call(
        callee,
        &[
            fl.ctx_val, atoms_lo, atoms_hi, ot, op_p, at, ap, bt, bp, ct, cp,
        ],
    );
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    Some(unbox_from_word(&mut fl.builder, out_repr, rt, rp))
}

fn box_in<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: usize,
) -> (cranelift_codegen::ir::Value, cranelift_codegen::ir::Value) {
    let v = inputs.get(idx).map_or(SsaVal::Unit, |&vid| fl.val(vid));
    box_to_word(&mut fl.builder, v)
}
