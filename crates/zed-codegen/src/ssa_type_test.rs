//! Cranelift SSA lowering for canonical dynamic `ZEDTY\x01\x00\x00` type-test
//! descriptors (`R1-07b/lower-expr`).
//!
//! Emits branchless zero-call inline tag comparisons for immediate scalar tags
//! (`Unit`, `Bool`, `Float`) and already-unboxed SSA values, falling back to
//! the zero-allocation `.rodata`-pinned `zed_jit_type_test` runtime shim for
//! compound/heap/interval predicates.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{TypeTestCarrier, TypeTestNode, TypeTestSpec, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_lower::FuncLowerCtx;

/// Lowers a dynamic `ZEDTY\x01\x00\x00` type-test descriptor on `scrut_vid`
/// into `out_repr`.
pub(crate) fn emit_type_test_ssa<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    raw_bytes: &[u8],
    scrut_vid: ValueId,
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    let val = fl.val(scrut_vid);
    if let Some(spec) = TypeTestSpec::decode(raw_bytes)
        && let Some(fast) = try_emit_inline_fast_path(fl, &spec, val)
    {
        return Ok(convert_repr(&mut fl.builder, SsaVal::Bool(fast), out_repr));
    }
    let (pv, lv) = fl.intern_blob_val(raw_bytes)?;
    let (wt, wp) = box_to_word(&mut fl.builder, val);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.str_ops.type_test, fl.builder.func);
    let call = fl.builder.ins().call(callee, &[fl.ctx_val, pv, lv, wt, wp]);
    let b = fl.builder.inst_results(call)[0];
    Ok(convert_repr(&mut fl.builder, SsaVal::Bool(b), out_repr))
}

fn try_emit_inline_fast_path<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    spec: &TypeTestSpec,
    val: SsaVal,
) -> Option<cranelift_codegen::ir::Value> {
    let TypeTestNode::Carrier(carrier) = spec.nodes.get(spec.root as usize)? else {
        return None;
    };
    let raw_hit = match val {
        SsaVal::Unit => const_bool(
            fl,
            matches!(carrier, TypeTestCarrier::Unit | TypeTestCarrier::Any),
        ),
        SsaVal::Bool(_) => const_bool(
            fl,
            matches!(carrier, TypeTestCarrier::Bool | TypeTestCarrier::Any),
        ),
        SsaVal::I64(_) => const_bool(
            fl,
            matches!(carrier, TypeTestCarrier::Int | TypeTestCarrier::Any),
        ),
        SsaVal::F32(_) | SsaVal::F64(_) => const_bool(
            fl,
            matches!(carrier, TypeTestCarrier::Float | TypeTestCarrier::Any),
        ),
        SsaVal::NichedPtr(_, _) => return None,
        SsaVal::Atom(_) => const_bool(
            fl,
            matches!(carrier, TypeTestCarrier::AnyAtom | TypeTestCarrier::Any),
        ),
        SsaVal::Word(wt, _) => match carrier {
            TypeTestCarrier::Unit => {
                fl.builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, wt, tag::UNIT as i64)
            }
            TypeTestCarrier::Bool => {
                fl.builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, wt, tag::BOOL as i64)
            }
            TypeTestCarrier::Float => {
                fl.builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, wt, tag::F64 as i64)
            }
            TypeTestCarrier::Any => const_bool(fl, true),
            TypeTestCarrier::Never => const_bool(fl, false),
            _ => return None,
        },
    };
    if spec.negated {
        let one = fl.builder.ins().iconst(types::I8, 1);
        Some(fl.builder.ins().bxor(raw_hit, one))
    } else {
        Some(raw_hit)
    }
}

fn const_bool<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    v: bool,
) -> cranelift_codegen::ir::Value {
    fl.builder.ins().iconst(types::I8, i64::from(v))
}
