//! Wave 2 coverage closure tests (part 2) for `zed-zir`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::intrinsics::IntrinsicId;
use zed_zir::port_ops::{
    atom_bubble_guarded_val, is_store_txn_borrower, is_store_txn_consumer, port_sync_op_code,
};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ZirType};

#[test]
fn ir_ops_arity_and_port_ops_helpers() {
    for op in [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::Div,
        PrimOp::Mod,
        PrimOp::Neg,
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
        PrimOp::Not,
        PrimOp::And,
        PrimOp::Or,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
        PrimOp::BitNot,
        PrimOp::Shl,
        PrimOp::Shr,
        PrimOp::SeqMake,
        PrimOp::MapMake,
        PrimOp::TupleMake,
        PrimOp::TupleGet(0),
        PrimOp::RecordMake,
        PrimOp::RecordGet(SymId(1)),
        PrimOp::AtomTag,
        PrimOp::CastFloatFormat,
        PrimOp::Join3,
        PrimOp::JoinDiff,
        PrimOp::JoinNWay,
        PrimOp::PrefixScan,
        PrimOp::SeqSort,
        PrimOp::TargetHasIntrinsic(IntrinsicId::from_u16(0).expect("ok")),
        PrimOp::DbspApply,
        PrimOp::RtCompile,
    ] {
        let _ = op.arity();
    }

    for op in 0u32..=12 {
        let _ = is_store_txn_consumer(op);
        let _ = is_store_txn_borrower(op);
    }
}

#[test]
fn port_ops_sync_code_and_atom_bubble_guard() {
    let mut b = ModuleBuilder::new();
    let (_fid, r, params) = b
        .begin_function(
            SymId(2),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
            true,
            Span::synthetic(),
        )
        .expect("ok");
    let (_, is_a) = b
        .emit_prim(
            r,
            PrimOp::AtomTag,
            &[params[0]],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("ok");
    let (_, and_v) = b
        .emit_prim(
            r,
            PrimOp::And,
            &[is_a, is_a],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("ok");
    let (_, or_v) = b
        .emit_prim(
            r,
            PrimOp::Or,
            &[and_v, is_a],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("ok");
    let (or_node, _) = b
        .emit_prim(
            r,
            PrimOp::Not,
            &[or_v],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("ok");
    let (r_then, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ok");
    let (r_else, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ok");
    let (gamma_node, _) = b
        .emit_gamma(
            r,
            or_v,
            &[params[0]],
            &[r_then, r_else],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .expect("ok");
    let m = b.finish();
    let _ = atom_bubble_guarded_val(&m, NodeId(0), &[]);
    let _ = atom_bubble_guarded_val(&m, or_node, &[]);
    let _ = atom_bubble_guarded_val(&m, gamma_node, &[r_then, r_else]);
}

#[test]
fn port_sync_op_code_cases() {
    let mut b = ModuleBuilder::new();
    let (_fid, r, params) = b
        .begin_function(
            SymId(3),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
            true,
            Span::synthetic(),
        )
        .expect("ok");
    let (_, c0) = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(3i64)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )
        .expect("ok");
    let (_, c_neg) = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(-1i64)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )
        .expect("ok");
    let (_, c_str) = b
        .emit_const(
            r,
            ConstVal::Str("x".into()),
            EdgeFact::typed(ZirType::Str),
            Span::synthetic(),
        )
        .expect("ok");
    let module = b.finish();
    assert_eq!(port_sync_op_code(&module, &[c0, c0]), Some(3));
    assert!(port_sync_op_code(&module, &[c0, c_neg]).is_none());
    assert!(port_sync_op_code(&module, &[c0, c_str]).is_none());
    assert!(port_sync_op_code(&module, &[]).is_none());
    assert!(port_sync_op_code(&module, &[c0, params[0]]).is_none());
}
