//! ZIR primitive/carrier/identity mapping and identity emission helpers backing
//! [`crate::fold_plan_zir`].

use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::OptError;
use crate::fold_plan::{
    Determinism, FoldCarrier, FoldIdentity, FoldPolicy, MonoidOp, MonoidSpec, auto_policy,
};

/// Maps a ZIR primitive to a monoid combiner (`None` for non-monoid primitives).
#[must_use]
pub const fn monoid_op_of(op: PrimOp) -> Option<MonoidOp> {
    match op {
        PrimOp::Add => Some(MonoidOp::Add),
        PrimOp::Mul => Some(MonoidOp::Mul),
        PrimOp::And => Some(MonoidOp::And),
        PrimOp::Or => Some(MonoidOp::Or),
        PrimOp::BitAnd => Some(MonoidOp::BitAnd),
        PrimOp::BitOr => Some(MonoidOp::BitOr),
        PrimOp::BitXor => Some(MonoidOp::BitXor),
        PrimOp::ArrayConcat | PrimOp::BytesConcat => Some(MonoidOp::Concat),
        _ => None,
    }
}

/// Inverse mapping from a classified `(MonoidOp, FoldCarrier)` back to its ZIR
/// [`PrimOp`] when a direct primitive exists (`None` for `Min`/`Max` or `Str` concat).
#[must_use]
pub const fn prim_op_of(op: MonoidOp, carrier: FoldCarrier) -> Option<PrimOp> {
    match (op, carrier) {
        (
            MonoidOp::Add,
            FoldCarrier::Int | FoldCarrier::Rat | FoldCarrier::F64 | FoldCarrier::F32,
        ) => Some(PrimOp::Add),
        (
            MonoidOp::Mul,
            FoldCarrier::Int | FoldCarrier::Rat | FoldCarrier::F64 | FoldCarrier::F32,
        ) => Some(PrimOp::Mul),
        (MonoidOp::And, FoldCarrier::Bool) => Some(PrimOp::And),
        (MonoidOp::Or, FoldCarrier::Bool) => Some(PrimOp::Or),
        (MonoidOp::BitAnd, FoldCarrier::Int) => Some(PrimOp::BitAnd),
        (MonoidOp::BitOr, FoldCarrier::Int) => Some(PrimOp::BitOr),
        (MonoidOp::BitXor, FoldCarrier::Int) => Some(PrimOp::BitXor),
        (MonoidOp::Concat, FoldCarrier::Array) => Some(PrimOp::ArrayConcat),
        (MonoidOp::Concat, FoldCarrier::Bytes) => Some(PrimOp::BytesConcat),
        _ => None,
    }
}

/// Maps a static ZIR type to a fold carrier (`None` for non-scalar, union, or unknown types).
#[must_use]
pub const fn carrier_of(ty: &ZirType) -> Option<FoldCarrier> {
    match ty {
        ZirType::Int => Some(FoldCarrier::Int),
        ZirType::Rat => Some(FoldCarrier::Rat),
        ZirType::Bool => Some(FoldCarrier::Bool),
        ZirType::F64 => Some(FoldCarrier::F64),
        ZirType::F32 => Some(FoldCarrier::F32),
        ZirType::Str => Some(FoldCarrier::Str),
        ZirType::Bytes => Some(FoldCarrier::Bytes),
        ZirType::Array(_) => Some(FoldCarrier::Array),
        _ => None,
    }
}

/// Semantics-preserving policy for a reduction recovered from a sequential loop.
#[must_use]
pub const fn loop_policy(spec: &MonoidSpec, determinism: Determinism) -> FoldPolicy {
    let p = spec.props;
    if p.associative && p.exact {
        auto_policy(spec, determinism)
    } else if p.commutative && matches!(determinism, Determinism::Nondeterministic) {
        FoldPolicy::UnorderedAssociative
    } else {
        FoldPolicy::LeftToRight
    }
}

/// Returns `true` when `val` is exactly the identity element `id`.
#[must_use]
pub fn const_matches_identity(val: &ConstVal, id: FoldIdentity) -> bool {
    match (id, val) {
        (FoldIdentity::IntZero, ConstVal::Int(i)) => *i == Int::zero(),
        (FoldIdentity::IntOne, ConstVal::Int(i)) => *i == Int::one(),
        (FoldIdentity::IntMinusOne, ConstVal::Int(i)) => *i == Int::from(-1),
        (FoldIdentity::RatZero, ConstVal::Rat(r)) => *r == Rat::zero(),
        (FoldIdentity::RatOne, ConstVal::Rat(r)) => *r == Rat::one(),
        (FoldIdentity::BoolTrue, ConstVal::Bool(b)) => *b,
        (FoldIdentity::BoolFalse, ConstVal::Bool(b)) => !*b,
        (FoldIdentity::FloatNegZero, ConstVal::F64(f)) => f.to_bits() == (-0.0f64).to_bits(),
        (FoldIdentity::FloatNegZero, ConstVal::F32(f)) => f.to_bits() == (-0.0f32).to_bits(),
        (FoldIdentity::FloatOne, ConstVal::F64(f)) => f.to_bits() == 1.0f64.to_bits(),
        (FoldIdentity::FloatOne, ConstVal::F32(f)) => f.to_bits() == 1.0f32.to_bits(),
        (FoldIdentity::EmptyStr, ConstVal::Str(s)) => s.is_empty(),
        (FoldIdentity::EmptyBytes, ConstVal::Bytes(b)) => b.is_empty(),
        _ => false,
    }
}

fn identity_const_val(identity: FoldIdentity, carrier: FoldCarrier) -> Option<(ConstVal, ZirType)> {
    let pair = match (identity, carrier) {
        (FoldIdentity::IntZero, FoldCarrier::Int) => (ConstVal::Int(Int::zero()), ZirType::Int),
        (FoldIdentity::IntOne, FoldCarrier::Int) => (ConstVal::Int(Int::one()), ZirType::Int),
        (FoldIdentity::IntMinusOne, FoldCarrier::Int) => {
            (ConstVal::Int(Int::from(-1)), ZirType::Int)
        }
        (FoldIdentity::RatZero, FoldCarrier::Rat) => (ConstVal::Rat(Rat::zero()), ZirType::Rat),
        (FoldIdentity::RatOne, FoldCarrier::Rat) => (ConstVal::Rat(Rat::one()), ZirType::Rat),
        (FoldIdentity::BoolTrue, FoldCarrier::Bool) => (ConstVal::Bool(true), ZirType::Bool),
        (FoldIdentity::BoolFalse, FoldCarrier::Bool) => (ConstVal::Bool(false), ZirType::Bool),
        (FoldIdentity::FloatNegZero, FoldCarrier::F64) => {
            (ConstVal::F64(CanonF64::new(-0.0)), ZirType::F64)
        }
        (FoldIdentity::FloatNegZero, FoldCarrier::F32) => {
            (ConstVal::F32(CanonF32::new(-0.0)), ZirType::F32)
        }
        (FoldIdentity::FloatOne, FoldCarrier::F64) => {
            (ConstVal::F64(CanonF64::new(1.0)), ZirType::F64)
        }
        (FoldIdentity::FloatOne, FoldCarrier::F32) => {
            (ConstVal::F32(CanonF32::new(1.0)), ZirType::F32)
        }
        (FoldIdentity::EmptyStr, FoldCarrier::Str) => (ConstVal::Str(String::new()), ZirType::Str),
        (FoldIdentity::EmptyBytes, FoldCarrier::Bytes) => {
            (ConstVal::Bytes(Vec::new()), ZirType::Bytes)
        }
        _ => return None,
    };
    Some(pair)
}

/// Emits the canonical ZIR identity value for `(identity, carrier)` into `region`.
///
/// Returns `Ok(None)` for [`FoldIdentity::NoIdentity`] or mismatched carrier pairs.
pub fn emit_identity_const(
    builder: &mut ModuleBuilder,
    region: RegionId,
    identity: FoldIdentity,
    carrier: FoldCarrier,
    span: Span,
) -> Result<Option<ValueId>, OptError> {
    if identity == FoldIdentity::EmptyArray && carrier == FoldCarrier::Array {
        let ty = ZirType::Array(Box::new(ZirType::Unknown));
        let (_, vid) =
            builder.emit_prim(region, PrimOp::ArrayMake, &[], EdgeFact::typed(ty), span)?;
        return Ok(Some(vid));
    }
    let Some((val, ty)) = identity_const_val(identity, carrier) else {
        return Ok(None);
    };
    let (_, vid) = builder.emit_const(region, val, EdgeFact::typed(ty), span)?;
    Ok(Some(vid))
}

pub(crate) fn producer(module: &ZirModule, value: ValueId) -> Option<NodeId> {
    match module.values.get(value)?.origin {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        ValueOrigin::RegionParam { .. } => None,
    }
}

pub(crate) fn init_is_identity(module: &ZirModule, init: ValueId, id: FoldIdentity) -> bool {
    let Some(node) = producer(module, init).and_then(|n| module.nodes.get(n)) else {
        return false;
    };
    match node.kind {
        NodeKind::Const(cid) => module
            .const_val(cid)
            .is_some_and(|c| const_matches_identity(c, id)),
        NodeKind::Prim(PrimOp::ArrayMake) => {
            id == FoldIdentity::EmptyArray && node.inputs.is_empty()
        }
        _ => false,
    }
}
