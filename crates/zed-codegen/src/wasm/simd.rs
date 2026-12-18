//! SIMD128 overrides for the canonical byte-vector intrinsics.
#![forbid(unsafe_code)]
use std::fmt::Write as _;
use zed_zir::{IntrinsicId, Region, ZirModule, ZirType};

pub(super) fn kernel(id: IntrinsicId) -> Option<&'static str> {
    match id {
        IntrinsicId::SimdSwizzleU8x16 => Some("$swizzle16"),
        IntrinsicId::SimdDotI8 => Some("$dot16"),
        _ => None,
    }
}

pub(super) fn dispatch(
    code: &mut String,
    kernel: &str,
    module: &ZirModule,
    region: &Region,
) -> super::lower::Result {
    let ([a, b], [ret]) = (region.params.as_slice(), region.results.as_slice()) else {
        return Err(super::WasmLowerError::Invalid("byte intrinsic signature"));
    };
    let expected = if kernel == "$dot16" {
        ZirType::Int
    } else {
        ZirType::Bytes
    };
    if region
        .params
        .iter()
        .any(|v| module.edge_facts[v.0 as usize].ty != ZirType::Bytes)
        || module.edge_facts[ret.0 as usize].ty != expected
    {
        return Err(super::WasmLowerError::Invalid(
            "byte intrinsic type mismatch",
        ));
    }
    let _ = writeln!(
        code,
        concat!(
            "local.get ${a} call $len i32.const 16 i32.eq\n",
            "local.get ${b} call $len i32.const 16 i32.eq i32.and\n",
            "if local.get ${a} local.get ${b} call {kernel} return end"
        ),
        a = a,
        b = b,
        kernel = kernel,
    );
    Ok(())
}
