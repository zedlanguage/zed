//! Unit tests for `ssa_ports_ext` Phase-2 `PortOp::Sync` op-code dispatch.

#![forbid(unsafe_code)]

use crate::{JitConfig, JitModule};
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::port_ops::{OP_CLOCK_NOW, OP_FS_READ, OP_STDIN_READ_BYTES, OP_STDIN_READ_LINE};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PortOp, RegionKind, ZirType,
    plan_module_rc,
};

#[test]
fn resolve_sync_symbol_rejects_unknown_and_codegen_rejects_bad_arity()
-> Result<(), Box<dyn std::error::Error>> {
    let mut b = ModuleBuilder::new();
    let (r, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::State(SymId(1))))],
    )?;
    let (_, bad_op) = b.emit_const(
        r,
        ConstVal::Int(Int::from(9999i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, outs) = b.emit_node(
        r,
        NodeKind::PortCall {
            port: SymId(1),
            op: PortOp::Sync,
        },
        &[ps[0], bad_op],
        &[
            EdgeFact::typed(ZirType::State(SymId(1))),
            EdgeFact::unknown(),
        ],
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[outs[1]])?;
    let _ = b.add_function(SymId(2), r, true, Span::synthetic())?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    assert!(JitModule::compile(&m, &rc, JitConfig::default()).is_err());

    let mut b2 = ModuleBuilder::new();
    let (r2, ps2) = b2.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::State(SymId(1))))],
    )?;
    let (_, op_fs) = b2.emit_const(
        r2,
        ConstVal::Int(Int::from(OP_FS_READ as i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, outs2) = b2.emit_node(
        r2,
        NodeKind::PortCall {
            port: SymId(1),
            op: PortOp::Sync,
        },
        &[ps2[0], op_fs],
        &[
            EdgeFact::typed(ZirType::State(SymId(1))),
            EdgeFact::unknown(),
        ],
        Span::synthetic(),
    )?;
    b2.set_region_results(r2, &[outs2[1]])?;
    let _ = b2.add_function(SymId(2), r2, true, Span::synthetic())?;
    let m2 = b2.finish();
    let rc2 = plan_module_rc(&m2)?;
    assert!(JitModule::compile(&m2, &rc2, JitConfig::default()).is_err());

    // Exercise op == 0, 1-output discard (`emit_port_word_dec`), multi-output (`rc_inc`),
    // plus `OP_CLOCK_NOW`, `OP_STDIN_READ_LINE`, and `OP_STDIN_READ_BYTES` dispatch arms.
    let mut b3 = ModuleBuilder::new();
    let (r3, ps3) = b3.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::State(SymId(1))))],
    )?;
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let (_, c0) = b3.emit_const(
        r3,
        ConstVal::Int(Int::from(0i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, o0) = b3.emit_node(
        r3,
        NodeKind::PortCall {
            port: SymId(1),
            op: PortOp::Sync,
        },
        &[ps3[0], c0],
        std::slice::from_ref(&st_f),
        Span::synthetic(),
    )?;
    let (_, c_clk) = b3.emit_const(
        r3,
        ConstVal::Int(Int::from(OP_CLOCK_NOW as i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, o1) = b3.emit_node(
        r3,
        NodeKind::PortCall {
            port: SymId(1),
            op: PortOp::Sync,
        },
        &[o0[0], c_clk],
        std::slice::from_ref(&st_f),
        Span::synthetic(),
    )?;
    let (_, c_line) = b3.emit_const(
        r3,
        ConstVal::Int(Int::from(OP_STDIN_READ_LINE as i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, o2) = b3.emit_node(
        r3,
        NodeKind::PortCall {
            port: SymId(1),
            op: PortOp::Sync,
        },
        &[o1[0], c_line],
        &[st_f.clone(), EdgeFact::unknown(), EdgeFact::unknown()],
        Span::synthetic(),
    )?;
    let (_, c_bytes) = b3.emit_const(
        r3,
        ConstVal::Int(Int::from(OP_STDIN_READ_BYTES as i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, c_four) = b3.emit_const(
        r3,
        ConstVal::Int(Int::from(4i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, o3) = b3.emit_node(
        r3,
        NodeKind::PortCall {
            port: SymId(1),
            op: PortOp::Sync,
        },
        &[o2[0], c_bytes, c_four],
        &[st_f, EdgeFact::unknown()],
        Span::synthetic(),
    )?;
    b3.set_region_results(r3, &[o3[1]])?;
    let _ = b3.add_function(SymId(2), r3, true, Span::synthetic())?;
    let m3 = b3.finish();
    let rc3 = plan_module_rc(&m3)?;
    assert!(JitModule::compile(&m3, &rc3, JitConfig::default()).is_ok());
    Ok(())
}
