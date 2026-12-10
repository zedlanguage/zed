//! Integration tests for `zed_codegen::ssa_reactive` covering static LUT `.rodata`
//! object emission, reactive symbol registration, and Cranelift SSA lowering helpers.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::ssa_reactive::{emit_reactive_lut_object, encode_static_lut_bytes};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ZirType, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn reactive_lut_object_emits_valid_elf_and_clif_with_rodata_table() -> TestRes {
    let table = [100_i64, 200, 300, -400, 500];
    let bytes = encode_static_lut_bytes(&table);
    assert_eq!(bytes.len(), 40);
    assert_eq!(i64::from_le_bytes(bytes[0..8].try_into()?), 100);
    assert_eq!(i64::from_le_bytes(bytes[24..32].try_into()?), -400);

    for opt in [OptLevel::Fast, OptLevel::Speed] {
        let obj = emit_reactive_lut_object("zed_lut_probe", &table, 3, opt)?;
        assert_eq!(obj.entries, 5);
        assert_eq!(obj.rodata_bytes, 40);
        assert!(obj.clif.contains("call fn"));
        assert!(
            obj.object_bytes
                .windows(b"zed_rt_reactive_lut_index".len())
                .any(|w| w == b"zed_rt_reactive_lut_index")
        );
        assert!(obj.object_bytes.starts_with(b"\x7fELF"));
    }

    // Degenerate empty LUT also lowers cleanly without panicking.
    let empty_obj = emit_reactive_lut_object("zed_lut_empty", &[], 3, OptLevel::Fast)?;
    assert_eq!(empty_obj.entries, 0);
    assert_eq!(empty_obj.rodata_bytes, 0);
    assert!(empty_obj.object_bytes.starts_with(b"\x7fELF"));
    Ok(())
}

#[test]
fn jit_module_compiles_with_reactive_rt_symbols_registered() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(
        body,
        ConstVal::Int(Int::from(42)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(body, &[c])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(&module, &rc, JitConfig::default())?;
    let mut ctx = zed_rt::RtContext::default();
    let out = jit.call_entry_owned(&mut ctx)?;
    assert_eq!(out.as_int(), Some(42));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
