//! Native Cranelift SSA lowering and C-ABI symbol wiring for in-language `.zed`
//! `compile(...)` expressions (`PrimOp::RtCompile`, `R7-01/rt-compile`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;
use zed_zir::{PrimOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_persist_store::{
    PersistStoreRtSymbols, declare_persist_store_symbols, emit_persist_store_op,
    register_persist_store_symbols,
};
use crate::ssa_user_grammar::{
    UserGrammarRtSymbols, declare_user_grammar_symbols, register_user_grammar_symbols,
    try_emit_user_grammar_prim,
};

const I64: Type = types::I64;
const I32: Type = types::I32;
const WORD: &[Type] = &[I64, I64];
const RT_COMPILE_PARAMS: &[Type] = &[I64, I64, I64, I32, I64, I64, I64];

/// Grouped Cranelift `FuncId` handles for `R7` `rt-compile`, `user-grammar`,
/// and `persist-store` runtime C-ABI symbols.
#[derive(Clone, Copy, Debug)]
pub(crate) struct R7RtSymbols {
    /// `zed_rt_compile_bind(...) -> Word`
    pub(crate) compile_bind: ClifFuncId,
    /// `R7-03b` embedded PEG user-grammar runtime symbols.
    pub(crate) user_grammar: UserGrammarRtSymbols,
    /// `R7-03b` persistent WAL/snapshot store runtime symbols.
    pub(crate) persist_store: PersistStoreRtSymbols,
}

/// Registers all `R7` `rt-compile`, `user-grammar`, and `persist-store` C-ABI symbols.
pub(crate) fn register_r7_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol("zed_rt_compile_bind", abi::zed_rt_compile_bind as *const u8);
    register_user_grammar_symbols(builder);
    register_persist_store_symbols(builder);
}

/// Declares all `R7` `rt-compile`, `user-grammar`, and `persist-store` C-ABI symbols.
pub(crate) fn declare_r7_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<R7RtSymbols, CodegenError> {
    let sig = make_sig(module, RT_COMPILE_PARAMS, WORD);
    let compile_bind = module.declare_function("zed_rt_compile_bind", Linkage::Import, &sig)?;
    Ok(R7RtSymbols {
        compile_bind,
        user_grammar: declare_user_grammar_symbols(module)?,
        persist_store: declare_persist_store_symbols(module)?,
    })
}

/// Lowers `PrimOp::RtCompile`, `Grammar*`, or `StoreOp`, returning `None` otherwise.
pub(crate) fn try_emit_r7_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    match op {
        PrimOp::RtCompile => Some(emit_rt_compile(fl, inputs, out_repr)),
        PrimOp::StoreOp => Some(emit_persist_store_op(fl, inputs, out_repr)),
        _ => try_emit_user_grammar_prim(fl, op, inputs, out_repr),
    }
}

/// Lowers `PrimOp::RtCompile` into a call to `zed_rt_compile_bind`, returning
/// a native closure handle (or fail-closed error atom).
pub(crate) fn emit_rt_compile<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let fid_ssa = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let fid_val = match convert_repr(&mut fl.builder, fid_ssa, ValRepr::UnboxedI64) {
        SsaVal::I64(v) => v,
        _ => fl.builder.ins().iconst(types::I64, -1),
    };
    let rest_vals = if inputs.len() > 1 {
        fl.vals(&inputs[1..])
    } else {
        Vec::new()
    };
    let (args_ptr, args_len) = pack_words_to_slot(&mut fl.builder, &rest_vals);
    let at = fl.mctx.atoms;
    let pack0 = u64::from(at.permission_denied) | (u64::from(at.invalid_limit) << 32);
    let pack1 = u64::from(at.type_mismatch) | (u64::from(at.arity_mismatch) << 32);
    let p0 = fl.builder.ins().iconst(types::I64, pack0.cast_signed());
    let p1 = fl.builder.ins().iconst(types::I64, pack1.cast_signed());
    let alloc = fl
        .builder
        .ins()
        .iconst(types::I32, i64::from(at.alloc_failed));
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.r7.compile_bind, fl.builder.func);
    let call = fl.builder.ins().call(
        callee,
        &[fl.ctx_val, p0, p1, alloc, fid_val, args_ptr, args_len],
    );
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}
