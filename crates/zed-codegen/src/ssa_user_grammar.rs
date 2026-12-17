//! Native Cranelift SSA lowering and C-ABI symbol wiring for embedded PEG user
//! grammars (`PrimOp::GrammarParse`, `GrammarSerialize`, `GrammarParseRecover`,
//! `R7-03b/user-grammar`).
//!
//! When `inputs[0]` is a compile-time constant `ZUG1` `ConstVal::Bytes` blob and
//! `inputs[1]` is a constant rule index, deterministic binary (`StructBinary`) and
//! linear-scan text (`StructPhrase` / `Token`) rules are lowered directly to inline
//! Cranelift SSA instructions with zero runtime bytecode decoding and cold C-ABI
//! fallback for errors or unsupported dynamic constructs.

#![forbid(unsafe_code)]

mod bin_parse;
mod bin_ser;
mod plan;
mod text_parse;
mod text_ser;

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;
use zed_rt::user_grammar_rt::{RtGrammarMode, RtGrammarProgram, decode_zug1};
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};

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
/// into specialized Cranelift SSA when the `ZUG1` program and rule index are
/// compile-time constants, falling back to C-ABI runtime shims otherwise.
pub(crate) fn try_emit_user_grammar_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let syms = fl.mctx.rt.r7.user_grammar;
    match op {
        PrimOp::GrammarParse => {
            if let Some((prog, rule_idx)) = extract_const_zug1(fl.mctx.zir, inputs) {
                let spec = match prog.mode {
                    RtGrammarMode::Binary => {
                        bin_parse::try_emit_binary_parse(fl, &prog, rule_idx, inputs, out_repr)
                    }
                    RtGrammarMode::Text => {
                        text_parse::try_emit_text_parse(fl, &prog, rule_idx, inputs, out_repr)
                    }
                };
                if let Some(val) = spec {
                    return Some(val);
                }
            }
            Some(emit_grammar_call(fl, syms.parse, inputs, out_repr))
        }
        PrimOp::GrammarSerialize => {
            if let Some((prog, rule_idx)) = extract_const_zug1(fl.mctx.zir, inputs) {
                let spec = match prog.mode {
                    RtGrammarMode::Binary => {
                        bin_ser::try_emit_binary_serialize(fl, &prog, rule_idx, inputs, out_repr)
                    }
                    RtGrammarMode::Text => {
                        text_ser::try_emit_text_serialize(fl, &prog, rule_idx, inputs, out_repr)
                    }
                };
                if let Some(val) = spec {
                    return Some(val);
                }
            }
            Some(emit_grammar_call(fl, syms.serialize, inputs, out_repr))
        }
        PrimOp::GrammarParseRecover => {
            Some(emit_grammar_call(fl, syms.parse_recover, inputs, out_repr))
        }
        _ => None,
    }
}

fn extract_const_zug1(zir: &ZirModule, inputs: &[ValueId]) -> Option<(RtGrammarProgram, u32)> {
    let [blob_vid, rule_vid, ..] = *inputs else {
        return None;
    };
    let ConstVal::Bytes(blob) = resolve_const_val(zir, blob_vid)? else {
        return None;
    };
    let ConstVal::Int(raw_rule) = resolve_const_val(zir, rule_vid)? else {
        return None;
    };
    let rule_idx = raw_rule.to_i64().and_then(|v| u32::try_from(v).ok())?;
    let prog = decode_zug1(blob)?;
    Some((prog, rule_idx))
}

fn resolve_const_val(zir: &ZirModule, mut vid: ValueId) -> Option<&ConstVal> {
    for _ in 0..8 {
        let vdef = zir.values.get(vid)?;
        match vdef.origin {
            ValueOrigin::NodeOutput { node, .. } => {
                if let Some(n) = zir.nodes.get(node)
                    && let NodeKind::Const(cid) = n.kind
                {
                    return zir.const_val(cid);
                }
                return None;
            }
            ValueOrigin::RegionParam { region, index } => {
                vid = resolve_outer_region_input(zir, region, index)?;
            }
        }
    }
    None
}

fn resolve_outer_region_input(
    zir: &ZirModule,
    target_region: zed_zir::RegionId,
    param_idx: u32,
) -> Option<ValueId> {
    let idx = param_idx as usize;
    for raw_idx in 0..zir.nodes.len() {
        let nid = zed_zir::NodeId(raw_idx as u32);
        if let (Some(node), Some(inputs)) = (zir.nodes.get(nid), zir.node_inputs(nid)) {
            match node.kind {
                NodeKind::Theta { body } if body == target_region => {
                    return inputs.get(idx).copied();
                }
                NodeKind::Gamma { branches } => {
                    if zir
                        .gamma_branches(branches)
                        .is_some_and(|bs| bs.contains(&target_region))
                    {
                        return inputs.get(idx + 1).copied();
                    }
                }
                NodeKind::ElseHandle { body, .. } if body == target_region => {
                    return inputs.get(idx).copied();
                }
                _ => {}
            }
        }
    }
    None
}

pub(super) fn emit_grammar_call<M: Module>(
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
