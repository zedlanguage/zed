//! Coverage tests exercising all simple primitive arms in `elab/zir_to_kernel_ops.rs`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::zir_module_to_kernel_oracle;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn zir_to_kernel_ops_covers_all_simple_prims_and_string_concat() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let any_f = EdgeFact::unknown();
    let str_f = EdgeFact::typed(ZirType::Str);

    let mut b = ModuleBuilder::new();
    let ps = vec![
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Str),
    ];
    let (fid, rid, params) =
        b.begin_function(interner.intern("all_simple_prims"), &ps, true, sp)?;

    let unary = [
        PrimOp::Neg,
        PrimOp::Abs,
        PrimOp::Not,
        PrimOp::BitNot,
        PrimOp::ArrayLen,
        PrimOp::ArrayPop,
        PrimOp::BytesMake,
        PrimOp::BytesLen,
        PrimOp::StrFromCodepoint,
        PrimOp::StrLen,
        PrimOp::StrByteLen,
        PrimOp::StrBytes,
        PrimOp::StrFromBytes,
        PrimOp::StrCodepoints,
        PrimOp::StrLower,
        PrimOp::StrUpper,
        PrimOp::StrTrim,
        PrimOp::CastToInt,
        PrimOp::CastToF64,
        PrimOp::CastToF32,
        PrimOp::CastToStr,
        PrimOp::CastF32ToStr,
    ];
    for op in unary {
        let _ = b.emit_prim(rid, op, &params[..1], any_f.clone(), sp)?;
    }

    let binary = [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::Mod,
        PrimOp::Pow,
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Xor,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
        PrimOp::And,
        PrimOp::Or,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
        PrimOp::ArrayPush,
        PrimOp::ArrayConcat,
        PrimOp::BytesGet,
        PrimOp::BytesConcat,
        PrimOp::StrCharAt,
        PrimOp::StrByteAt,
        PrimOp::StrSplit,
        PrimOp::CastFloatFormat,
    ];
    for op in binary {
        let _ = b.emit_prim(rid, op, &params[..2], any_f.clone(), sp)?;
    }

    let ternary = [
        PrimOp::ArraySet,
        PrimOp::ArraySlice,
        PrimOp::BytesSlice,
        PrimOp::StrSlice,
    ];
    for op in ternary {
        let _ = b.emit_prim(rid, op, &params[..3], any_f.clone(), sp)?;
    }

    // String-typed `PrimOp::Add` lowers to `Prim::Concat`.
    let (_, concat_v) = b.emit_prim(rid, PrimOp::Add, &[params[3], params[3]], str_f, sp)?;
    b.set_region_results(rid, &[concat_v])?;
    b.set_entry(fid);

    let oracle = zir_module_to_kernel_oracle(&b.finish(), &interner)?;
    assert!(!oracle.functions.is_empty());
    Ok(())
}
