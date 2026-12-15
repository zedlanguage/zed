//! Native Cranelift SSA lowering and C-ABI symbol wiring for typed persistent
//! WAL/snapshot store operations (`PrimOp::StoreOp`, `R7-03b/persist-store`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;
use zed_zir::ValueId;

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_lower::FuncLowerCtx;

const I64: Type = types::I64;
const WORD: &[Type] = &[I64, I64];
const STORE_OP_PARAMS: &[Type] = &[I64, I64, I64, I64, I64, I64, I64];

/// Declared Cranelift `FuncId` handles for persistent store runtime dispatch.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PersistStoreRtSymbols {
    /// `zed_rt_persist_store_op(ctx, p0, p1, p2, p3, args_ptr, args_len) -> Word`
    pub(crate) store_op: ClifFuncId,
}

/// Registers persistent store C-ABI symbols with Cranelift JIT.
pub(crate) fn register_persist_store_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_rt_persist_store_op",
        abi::zed_rt_persist_store_op as *const u8,
    );
}

/// Declares persistent store C-ABI symbols as imports in `module`.
pub(crate) fn declare_persist_store_symbols<M: Module>(
    module: &mut M,
) -> Result<PersistStoreRtSymbols, CodegenError> {
    let sig = make_sig(module, STORE_OP_PARAMS, WORD);
    let store_op = module.declare_function("zed_rt_persist_store_op", Linkage::Import, &sig)?;
    Ok(PersistStoreRtSymbols { store_op })
}

/// Lowers `PrimOp::StoreOp` into a C-ABI call to `zed_rt_persist_store_op`.
pub(crate) fn emit_persist_store_op<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let arg_vals = fl.vals(inputs);
    let (args_ptr, args_len) = pack_words_to_slot(&mut fl.builder, &arg_vals);
    let at = fl.mctx.atoms;
    let pack0 = u64::from(at.not_found) | (u64::from(at.collision) << 32);
    let pack1 = u64::from(at.io_error) | (u64::from(at.invalid) << 32);
    let pack2 = u64::from(at.none) | (u64::from(at.alloc_failed) << 32);
    let p0 = fl.builder.ins().iconst(types::I64, pack0.cast_signed());
    let p1 = fl.builder.ins().iconst(types::I64, pack1.cast_signed());
    let p2 = fl.builder.ins().iconst(types::I64, pack2.cast_signed());
    let p3 = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(at.permission_denied));
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.r7.persist_store.store_op, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, p0, p1, p2, p3, args_ptr, args_len]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}
