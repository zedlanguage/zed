//! Native Cranelift SSA lowering and C-ABI symbol wiring for embedded PEG user
//! grammars (`PrimOp::GrammarParse`, `GrammarSerialize`, `GrammarParseRecover`,
//! `R7-03b/user-grammar`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;
use zed_zir::{PrimOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_lower::FuncLowerCtx;

const I64: Type = types::I64;
const I32: Type = types::I32;
const WORD: &[Type] = &[I64, I64];
const GRAMMAR_ARGS: &[Type] = &[I64, I32, I32, I64, I64];

/// Declared Cranelift `FuncId` handles for embedded user-grammar C-ABI shims.
#[derive(Clone, Copy, Debug)]
pub(crate) struct UserGrammarRtSymbols {
    /// `zed_rt_user_grammar_parse(ctx, invalid, alloc_failed, args_ptr, args_len) -> Word`
    pub(crate) parse: ClifFuncId,
    /// `zed_rt_user_grammar_serialize(ctx, invalid, alloc_failed, args_ptr, args_len) -> Word`
    pub(crate) serialize: ClifFuncId,
    /// `zed_rt_user_grammar_parse_recover(ctx, invalid, alloc_failed, args_ptr, args_len) -> Word`
    pub(crate) parse_recover: ClifFuncId,
}

/// Registers embedded user-grammar C-ABI symbols with Cranelift JIT.
pub(crate) fn register_user_grammar_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_rt_user_grammar_parse",
        abi::zed_rt_user_grammar_parse as *const u8,
    );
    builder.symbol(
        "zed_rt_user_grammar_serialize",
        abi::zed_rt_user_grammar_serialize as *const u8,
    );
    builder.symbol(
        "zed_rt_user_grammar_parse_recover",
        abi::zed_rt_user_grammar_parse_recover as *const u8,
    );
}

/// Declares embedded user-grammar C-ABI symbols as imports in `module`.
pub(crate) fn declare_user_grammar_symbols<M: Module>(
    module: &mut M,
) -> Result<UserGrammarRtSymbols, CodegenError> {
    let sig = make_sig(module, GRAMMAR_ARGS, WORD);
    Ok(UserGrammarRtSymbols {
        parse: module.declare_function("zed_rt_user_grammar_parse", Linkage::Import, &sig)?,
        serialize: module.declare_function(
            "zed_rt_user_grammar_serialize",
            Linkage::Import,
            &sig,
        )?,
        parse_recover: module.declare_function(
            "zed_rt_user_grammar_parse_recover",
            Linkage::Import,
            &sig,
        )?,
    })
}

/// Lowers `PrimOp::GrammarParse`, `GrammarSerialize`, or `GrammarParseRecover`
/// into Cranelift SSA, returning `None` for unrelated primitives.
pub(crate) fn try_emit_user_grammar_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let syms = fl.mctx.rt.r7.user_grammar;
    let sym = match op {
        PrimOp::GrammarParse => syms.parse,
        PrimOp::GrammarSerialize => syms.serialize,
        PrimOp::GrammarParseRecover => syms.parse_recover,
        _ => return None,
    };
    Some(emit_grammar_call(fl, sym, inputs, out_repr))
}

fn emit_grammar_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let arg_vals = fl.vals(inputs);
    let (args_ptr, args_len) = pack_words_to_slot(&mut fl.builder, &arg_vals);
    let at = fl.mctx.atoms;
    let invalid = fl.builder.ins().iconst(types::I32, i64::from(at.invalid));
    let alloc = fl
        .builder
        .ins()
        .iconst(types::I32, i64::from(at.alloc_failed));
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, invalid, alloc, args_ptr, args_len]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}
