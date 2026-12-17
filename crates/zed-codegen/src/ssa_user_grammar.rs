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
/// into specialized Cranelift SSA when proof opts are enabled and the `ZUG1`
/// program and rule index are compile-time constants, falling back to C-ABI
/// runtime shims otherwise.
pub(crate) fn try_emit_user_grammar_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let syms = fl.mctx.rt.r7.user_grammar;
    match op {
        PrimOp::GrammarParse => {
            if fl.mctx.opt.enabled
                && let Some((prog, rule_idx)) = extract_const_zug1(fl.mctx.zir, inputs)
            {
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
            if fl.mctx.opt.enabled
                && let Some((prog, rule_idx)) = extract_const_zug1(fl.mctx.zir, inputs)
            {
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

pub(super) fn resolve_const_val(zir: &ZirModule, mut vid: ValueId) -> Option<&ConstVal> {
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

#[cfg(test)]
mod tests {
    use zed_intern::{Interner, SymId};
    use zed_num::{CanonF64, Int};
    use zed_rt::user_grammar_rt::{RtEndian, ZUG1_MAGIC};
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc,
    };

    use crate::{AtomTable, JitConfig, JitModule, OptLevel};

    fn mk_bin_blob(i: &mut Interner, specs: &[(u32, u8, RtEndian)]) -> Vec<u8> {
        let mut o = Vec::from(ZUG1_MAGIC);
        o.push(1);
        for n in ["syntaxError", "pos", "expected", "none"] {
            o.extend_from_slice(&i.intern(n).0.to_le_bytes());
        }
        o.extend_from_slice(&1u32.to_le_bytes());
        o.extend_from_slice(&1u16.to_le_bytes());
        o.push(b'S');
        o.extend_from_slice(&[1, 0]);
        let seq_id = (specs.len() * 2) as u32;
        o.extend_from_slice(&seq_id.to_le_bytes());
        o.extend_from_slice(&(specs.len() as u16).to_le_bytes());
        for &(sym, _, _) in specs {
            o.extend_from_slice(&sym.to_le_bytes());
        }
        o.extend_from_slice(&(seq_id + 1).to_le_bytes());
        for (idx, &(sym, sc_tag, end)) in specs.iter().enumerate() {
            o.extend_from_slice(&[3, sc_tag, 7]);
            o.extend_from_slice(&sym.to_le_bytes());
            o.extend_from_slice(&((idx * 2) as u32).to_le_bytes());
            o.push(0);
            o.extend_from_slice(&u32::MAX.to_le_bytes());
            o.push(match end {
                RtEndian::None => 0,
                RtEndian::Big => 1,
                RtEndian::Little => 2,
            });
            o.extend_from_slice(&u32::MAX.to_le_bytes());
            o.extend_from_slice(&u32::MAX.to_le_bytes());
            o.extend_from_slice(&0u32.to_le_bytes());
            o.extend_from_slice(&0u16.to_le_bytes());
        }
        o.push(5);
        o.extend_from_slice(&0u32.to_le_bytes());
        o.extend_from_slice(&(specs.len() as u16).to_le_bytes());
        o.extend_from_slice(&(specs.len() as u32).to_le_bytes());
        for idx in 0..specs.len() {
            o.extend_from_slice(&((idx * 2 + 1) as u32).to_le_bytes());
        }
        o.extend_from_slice(&0u32.to_le_bytes());
        o
    }

    fn run_ser_parse(
        ctx: &mut RtContext,
        i: &mut Interner,
        blob: Vec<u8>,
        fields: &[(u32, ZirType, ConstVal)],
        enable_opt: bool,
    ) -> (OwnedWord, OwnedWord) {
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let (f_sym, p_sym) = (i.intern("ser"), i.intern("prs"));
        let (r_ser, _) = b.create_region(RegionKind::Function, &[]).expect("reg");
        let (_, blob_v) = b
            .emit_const(
                r_ser,
                ConstVal::Bytes(blob.clone()),
                EdgeFact::unknown(),
                sp,
            )
            .expect("blob");
        let (_, rule_v) = b
            .emit_const(
                r_ser,
                ConstVal::Int(Int::from(0i64)),
                EdgeFact::unknown(),
                sp,
            )
            .expect("rule");
        let mut rec_ins = Vec::with_capacity(fields.len() * 2);
        for (sym, ty, cv) in fields {
            let (_, k) = b
                .emit_const(r_ser, ConstVal::Atom(SymId(*sym)), EdgeFact::unknown(), sp)
                .expect("key");
            let mut ef = EdgeFact::unknown();
            ef.ty = ty.clone();
            let (_, v) = b.emit_const(r_ser, cv.clone(), ef, sp).expect("val");
            rec_ins.extend([k, v]);
        }
        let (_, rec_v) = b
            .emit_prim(r_ser, PrimOp::RecordMake, &rec_ins, EdgeFact::unknown(), sp)
            .expect("rec");
        let (_, ser_v) = b
            .emit_prim(
                r_ser,
                PrimOp::GrammarSerialize,
                &[blob_v, rule_v, rec_v],
                EdgeFact::unknown(),
                sp,
            )
            .expect("ser");
        b.set_region_results(r_ser, &[ser_v]).expect("res");
        let fid_s = b.add_function(f_sym, r_ser, true, sp).expect("fn");

        let (r_prs, ps) = b
            .create_region(RegionKind::Function, &[ParamSpec::new(EdgeFact::unknown())])
            .expect("reg");
        let (_, bv2) = b
            .emit_const(r_prs, ConstVal::Bytes(blob), EdgeFact::unknown(), sp)
            .expect("blob2");
        let (_, rv2) = b
            .emit_const(
                r_prs,
                ConstVal::Int(Int::from(0i64)),
                EdgeFact::unknown(),
                sp,
            )
            .expect("rule2");
        let (_, prs_v) = b
            .emit_prim(
                r_prs,
                PrimOp::GrammarParse,
                &[bv2, rv2, ps[0]],
                EdgeFact::unknown(),
                sp,
            )
            .expect("prs");
        b.set_region_results(r_prs, &[prs_v]).expect("res2");
        let fid_p = b.add_function(p_sym, r_prs, true, sp).expect("fn2");

        let m = b.finish();
        let rc = plan_module_rc(&m).expect("rc");
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                atoms: AtomTable::from_interner(i),
                opt_level: OptLevel::Speed,
                enable_proof_opts: enable_opt,
            },
        )
        .expect("jit");
        let bytes = jit.call_func_owned(fid_s, ctx, &[]).expect("call_ser");
        let parsed = jit
            .call_func_owned(fid_p, ctx, &[&bytes])
            .expect("call_prs");
        (bytes, parsed)
    }

    #[test]
    fn small_bytes_reg_straddle_record_make_and_u64_guards() {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let mut i = Interner::new();
        let (a, b, c, d) = (
            i.intern("a").0,
            i.intern("b").0,
            i.intern("c").0,
            i.intern("d").0,
        );
        // U8=1, U16=2, U32=3, U64=4, I16=6, I32=7, F32=9, F64=10, Bool=11
        let blob1 = mk_bin_blob(
            &mut i,
            &[
                (a, 1, RtEndian::None),
                (b, 6, RtEndian::Little),
                (c, 3, RtEndian::Big),
                (d, 11, RtEndian::None),
            ],
        );
        let f1 = [
            (a, ZirType::Int, ConstVal::Int(Int::from(7i64))),
            (b, ZirType::Int, ConstVal::Int(Int::from(-1234i64))),
            (c, ZirType::Int, ConstVal::Int(Int::from(0x1234_5678i64))),
            (d, ZirType::Bool, ConstVal::Bool(true)),
        ];
        for (fields, opt) in [(&f1[..], true), (&f1[..], false), (&f1[..3], true)] {
            let (bs, rec) = run_ser_parse(&mut ctx, &mut i, blob1.clone(), fields, opt);
            ctx.heap.release(bs).expect("rel");
            ctx.heap.release(rec).expect("rel");
        }
        let wk = [
            (
                i.intern("z").0,
                ZirType::Int,
                ConstVal::Int(Int::from(1i64)),
            ),
            f1[1].clone(),
            f1[2].clone(),
            f1[3].clone(),
        ];
        let (bs, rec) = run_ser_parse(&mut ctx, &mut i, blob1, &wk, true);
        ctx.heap.release(bs).expect("rel");
        ctx.heap.release(rec).expect("rel");

        let blob2 = mk_bin_blob(
            &mut i,
            &[
                (a, 2, RtEndian::Big),
                (b, 7, RtEndian::Little),
                (c, 4, RtEndian::Big),
            ],
        );
        let f2 = [
            (a, ZirType::Int, ConstVal::Int(Int::from(0x5A4Ci64))),
            (b, ZirType::Int, ConstVal::Int(Int::from(-42i64))),
            (c, ZirType::Int, ConstVal::Int(Int::from(999_999i64))),
        ];
        let (bs, rec) = run_ser_parse(&mut ctx, &mut i, blob2.clone(), &f2, true);
        ctx.heap.release(bs).expect("rel");
        ctx.heap.release(rec).expect("rel");
        let neg = [
            f2[0].clone(),
            f2[1].clone(),
            (c, ZirType::Int, ConstVal::Int(Int::from(-1i64))),
        ];
        let (bs, rec) = run_ser_parse(&mut ctx, &mut i, blob2, &neg, true);
        ctx.heap.release(bs).expect("rel");
        ctx.heap.release(rec).expect("rel");

        let blob3 = mk_bin_blob(&mut i, &[(a, 9, RtEndian::Big), (b, 10, RtEndian::Little)]);
        let f3 = [
            (a, ZirType::F64, ConstVal::F64(CanonF64::new(1.5))),
            (b, ZirType::F64, ConstVal::F64(CanonF64::new(2.25))),
        ];
        let (bs, rec) = run_ser_parse(&mut ctx, &mut i, blob3, &f3, true);
        ctx.heap.release(bs).expect("rel");
        ctx.heap.release(rec).expect("rel");
    }
}
