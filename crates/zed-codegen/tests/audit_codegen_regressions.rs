//! Regression tests for zed-codegen @cryptosafe constant-time lowering and Wasm emitter bugs.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::wasm::{WasmHost, WasmLowerError, lower_wat};
use zed_codegen::{AtomTable, OptLevel, dump_module_clif};
use zed_intern::Interner;
use zed_num::{CanonF64, FloatFormat};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind,
    TestIntervalSetSpec, ZirInterval, ZirType, emit_test_interval_set, plan_module_rc,
};

type Res = Result<(), Box<dyn Error>>;

#[test]
fn cryptosafe_func_disables_rodata_bitset_in_interval_set_lowering() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    // 6 intervals spanning 100..605 normally lowers to a secret-indexed `.rodata`
    // bitset load (`symbol_value` + `load`) when not in a `@cryptosafe` scope.
    let spec = TestIntervalSetSpec::new(
        (0..6)
            .map(|i| ZirInterval {
                lo: 100 + i * 100,
                hi: 105 + i * 100,
            })
            .collect(),
        false,
    );
    let (_, res) = emit_test_interval_set(&mut mb, rid, params[0], &spec, sp)?;
    mb.set_region_results(rid, &[res])?;
    let fid = mb.add_function(interner.intern("ct_classify"), rid, true, sp)?;
    mb.set_entry(fid);
    let mut zir = mb.finish();
    zir.cryptosafe_funcs.push(fid);

    let rc = plan_module_rc(&zir)?;
    let clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    assert!(
        !clif.contains("symbol_value"),
        "@cryptosafe function emitted secret-indexed .rodata lookup:\n{clif}"
    );
    Ok(())
}

#[test]
fn wasm_lower_rejects_cast_float_format_instead_of_truncating_to_f32() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (_, val) = mb.emit_const(
        rid,
        ConstVal::F64(CanonF64::new(1.5_f64)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, fmt_tag) = mb.emit_const(
        rid,
        ConstVal::Int(i64::from(FloatFormat::Bf16.tag()).into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cast_out) = mb.emit_prim(
        rid,
        PrimOp::CastFloatFormat,
        &[val, fmt_tag],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(rid, &[cast_out])?;
    let fid = mb.add_function(interner.intern("main"), rid, true, sp)?;
    mb.set_entry(fid);
    let zir = mb.finish();

    let res = lower_wat(&zir, &interner, AtomTable::default(), WasmHost::Standalone);
    match res {
        Err(WasmLowerError::Unsupported(_, NodeKind::Prim(PrimOp::CastFloatFormat))) => Ok(()),
        Ok(wat) => Err(format!(
            "expected WasmLowerError::Unsupported for CastFloatFormat, but lower_wat succeeded (contains call $as32 call $f32: {})",
            wat.contains("call $as32 call $f32")
        )
        .into()),
        Err(other) => Err(format!(
            "expected WasmLowerError::Unsupported for CastFloatFormat, got Err({other:?})"
        )
        .into()),
    }
}
