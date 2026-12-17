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

#[test]
fn resolve_sync_symbol_covers_all_43_opcodes() -> Result<(), Box<dyn std::error::Error>> {
    use zed_zir::port_ops::*;
    let specs: &[(u32, usize)] = &[
        (OP_FS_READ, 1),
        (OP_FS_WRITE, 2),
        (OP_FS_READ_BYTES, 1),
        (OP_FS_WRITE_BYTES, 2),
        (OP_FS_EXISTS, 1),
        (OP_FS_LIST, 1),
        (OP_CLOCK_NOW, 0),
        (OP_CLOCK_WALL_NS, 0),
        (OP_CLOCK_MONOTONIC_NS, 0),
        (OP_STDIN_READ_LINE, 0),
        (OP_STDIN_READ_BYTES, 1),
        (OP_NET_TCP_LISTEN, 1),
        (OP_NET_TCP_CONNECT, 1),
        (OP_NET_TCP_ACCEPT, 1),
        (OP_NET_TCP_SEND, 2),
        (OP_NET_TCP_RECV, 2),
        (OP_NET_TCP_SEND_BYTES, 2),
        (OP_NET_TCP_RECV_BYTES, 2),
        (OP_NET_LOCAL_ADDR, 1),
        (OP_NET_UDP_BIND, 1),
        (OP_NET_UDP_SEND_TO, 3),
        (OP_NET_UDP_RECV_FROM, 2),
        (OP_NET_CLOSE, 1),
        (OP_PROC_RUN, 2),
        (OP_LOG_WRITE, 1),
        (OP_STORE_NEW, 1),
        (OP_STORE_BEGIN, 1),
        (OP_STORE_GET, 3),
        (OP_STORE_PUT, 4),
        (OP_STORE_DELETE, 3),
        (OP_STORE_COMMIT, 2),
        (OP_STORE_ROLLBACK, 2),
        (OP_STORE_GEN, 1),
        (OP_POLICY_TIMEOUT, 2),
        (OP_POLICY_RETRY, 4),
        (OP_POLICY_HEDGE, 4),
        (OP_POLICY_BREAKER_NEW, 2),
        (OP_POLICY_BREAKER_CALL, 3),
        (OP_POLICY_RATE_NEW, 3),
        (OP_POLICY_RATE_ALLOW, 2),
        (OP_POLICY_BOUND_NEW, 2),
        (OP_POLICY_BOUND_PUSH, 2),
        (OP_POLICY_BOUND_POP, 1),
    ];
    let sp = Span::synthetic();
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let mut b = ModuleBuilder::new();
    let (r, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(st_f.clone())])?;
    let (_, arg_v) = b.emit_const(
        r,
        ConstVal::Int(Int::from(1i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let mut st = ps[0];
    let mut last_out = arg_v;
    for &(op, arity) in specs {
        let (_, op_v) = b.emit_const(
            r,
            ConstVal::Int(Int::from(i64::from(op))),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let mut ins = Vec::with_capacity(2 + arity);
        ins.push(st);
        ins.push(op_v);
        for _ in 0..arity {
            ins.push(arg_v);
        }
        let (_, outs) = b.emit_node(
            r,
            NodeKind::PortCall {
                port: SymId(1),
                op: PortOp::Sync,
            },
            &ins,
            &[st_f.clone(), EdgeFact::unknown()],
            sp,
        )?;
        st = outs[0];
        last_out = outs[1];
    }
    b.set_region_results(r, &[last_out])?;
    let _ = b.add_function(SymId(2), r, true, sp)?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    assert!(JitModule::compile(&m, &rc, JitConfig::default()).is_ok());
    Ok(())
}

#[test]
fn port_call_covers_read_push_and_legacy_sync_paths() -> Result<(), Box<dyn std::error::Error>> {
    use crate::AtomTable;
    use zed_intern::Interner;
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let bad_port = interner.intern("bogus_port");
    let cfg = JitConfig {
        atoms,
        ..JitConfig::default()
    };
    let st_clk = EdgeFact::typed(ZirType::State(SymId(atoms.clock_port)));
    let st_err = EdgeFact::typed(ZirType::State(SymId(atoms.stderr_port)));
    let st_log = EdgeFact::typed(ZirType::State(SymId(atoms.log_port)));
    let st_f = st_clk.clone();

    // 1. Valid Read(clock), Push(stderr), Push(log), and legacy Sync (1-out, 3-out + extra arg).
    let mut b = ModuleBuilder::new();
    let (r, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(st_clk.clone()),
            ParamSpec::new(st_err.clone()),
            ParamSpec::new(st_log.clone()),
        ],
    )?;
    let (_, msg) = b.emit_const(r, ConstVal::Str("hi".into()), EdgeFact::unknown(), sp)?;
    let (_, o_clk) = b.emit_node(
        r,
        NodeKind::PortCall {
            port: SymId(atoms.clock_port),
            op: PortOp::Read,
        },
        &[ps[0]],
        &[EdgeFact::unknown(), st_clk.clone()],
        sp,
    )?;
    let (_, _o_err) = b.emit_node(
        r,
        NodeKind::PortCall {
            port: SymId(atoms.stderr_port),
            op: PortOp::Push,
        },
        &[ps[1], msg],
        std::slice::from_ref(&st_err),
        sp,
    )?;
    let (_, _o_log) = b.emit_node(
        r,
        NodeKind::PortCall {
            port: SymId(atoms.log_port),
            op: PortOp::Push,
        },
        &[ps[2], msg],
        std::slice::from_ref(&st_log),
        sp,
    )?;
    let (_, o_s1) = b.emit_node(
        r,
        NodeKind::PortCall {
            port: SymId(atoms.clock_port),
            op: PortOp::Sync,
        },
        &[o_clk[1], msg],
        std::slice::from_ref(&st_clk),
        sp,
    )?;
    let (_, o_s3) = b.emit_node(
        r,
        NodeKind::PortCall {
            port: SymId(atoms.clock_port),
            op: PortOp::Sync,
        },
        &[o_s1[0], msg],
        &[st_f.clone(), EdgeFact::unknown(), EdgeFact::unknown()],
        sp,
    )?;
    b.set_region_results(r, &[o_s3[2]])?;
    let _ = b.add_function(interner.intern("ports_ok"), r, true, sp)?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    assert!(JitModule::compile(&m, &rc, cfg).is_ok());

    // 2. Rejected Read, Push, and legacy Sync on unknown port.
    let st_bad = EdgeFact::typed(ZirType::State(bad_port));
    for op in [PortOp::Read, PortOp::Push, PortOp::Sync] {
        let mut bx = ModuleBuilder::new();
        let (rx, px) = bx.create_region(RegionKind::Function, &[ParamSpec::new(st_bad.clone())])?;
        let outs_f = match op {
            PortOp::Read => vec![EdgeFact::unknown(), st_bad.clone()],
            PortOp::Push => vec![st_bad.clone()],
            PortOp::Sync => vec![st_bad.clone(), EdgeFact::unknown()],
        };
        let msgx = bx
            .emit_const(rx, ConstVal::Str("x".into()), EdgeFact::unknown(), sp)?
            .1;
        let insx: Vec<_> = if matches!(op, PortOp::Push) {
            vec![px[0], msgx]
        } else {
            vec![px[0]]
        };
        let (_, ox) = bx.emit_node(
            rx,
            NodeKind::PortCall { port: bad_port, op },
            &insx,
            &outs_f,
            sp,
        )?;
        bx.set_region_results(rx, &[ox[0]])?;
        let _ = bx.add_function(interner.intern("bad_p"), rx, true, sp)?;
        let mx = bx.finish();
        let rcx = plan_module_rc(&mx)?;
        assert!(JitModule::compile(&mx, &rcx, cfg).is_err());
    }
    Ok(())
}
