//! Exhaustive type-aware [`PrimOp`] aliasing and failure-atom forwarding predicates
//! shared by [`crate::share_analyze`] and [`crate::share_verify_nodes`].

use crate::facts::ZirType;
use crate::ir::{PrimOp, ValueId, ZirModule};
use crate::rc_borrow::value_needs_rc;

/// Exhaustive classification of whether operand `slot` of `op` statically aliases
/// with or stores values into/out of `op`'s output (zero wildcard fallback so new
/// [`PrimOp`] variants force explicit share classification).
#[inline]
#[must_use]
pub(crate) const fn prim_aliases_slot(op: PrimOp, slot: usize) -> bool {
    if prim_is_non_aliasing_scalar(op) {
        return false;
    }
    match op {
        PrimOp::ArraySet | PrimOp::WriteHoleSlot => slot == 0 || slot == 2,
        PrimOp::BoxAllocZeroed => slot >= 1,
        PrimOp::RtCompile => slot >= 3,
        PrimOp::JoinDiff | PrimOp::CollPatch => slot == 0 || slot == 1,
        PrimOp::SeqSort => slot == 0 || slot >= 2,
        PrimOp::SeqSliceByKey => slot == 0 || slot >= 4,
        PrimOp::ArrayGet
        | PrimOp::ArraySlice
        | PrimOp::SeqSlice
        | PrimOp::MapGet
        | PrimOp::MapRemove
        | PrimOp::SetRemove
        | PrimOp::SetDiff
        | PrimOp::BytesSlice
        | PrimOp::StrSlice
        | PrimOp::KeypathOriginShow => slot == 0,
        PrimOp::TupleMake
        | PrimOp::TupleGet(_)
        | PrimOp::ArrayMake
        | PrimOp::ArrayPush
        | PrimOp::ArrayPop
        | PrimOp::ArrayConcat
        | PrimOp::RecordMake
        | PrimOp::RecordGet(_)
        | PrimOp::RecordWith(_)
        | PrimOp::MapMake
        | PrimOp::MapSet
        | PrimOp::MapKeys
        | PrimOp::MapValues
        | PrimOp::MapInverse
        | PrimOp::MapImage
        | PrimOp::SetMake
        | PrimOp::SetInsert
        | PrimOp::SetUnion
        | PrimOp::SetInter
        | PrimOp::AtomWrap(_)
        | PrimOp::AtomPayload
        | PrimOp::BytesConcat
        | PrimOp::Reindex
        | PrimOp::Group
        | PrimOp::Discard
        | PrimOp::Classes
        | PrimOp::SeqMake
        | PrimOp::SeqConcat
        | PrimOp::SeqChunkBy
        | PrimOp::CollPartWin
        | PrimOp::SeqOrderedValues
        | PrimOp::PrefixScan
        | PrimOp::Join3
        | PrimOp::JoinNWay => true,
        _ => false,
    }
}

const fn prim_is_non_aliasing_scalar(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Mod
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Pow
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::And
            | PrimOp::Or
            | PrimOp::Not
            | PrimOp::Xor
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::Shl
            | PrimOp::Shr
            | PrimOp::ArrayLen
            | PrimOp::MapLen
            | PrimOp::MapContains
            | PrimOp::SetLen
            | PrimOp::SetContains
            | PrimOp::BytesMake
            | PrimOp::BytesLen
            | PrimOp::BytesGet
            | PrimOp::StrFromCodepoint
            | PrimOp::StrCharAt
            | PrimOp::StrByteAt
            | PrimOp::StrLen
            | PrimOp::StrByteLen
            | PrimOp::StrBytes
            | PrimOp::CodecApply
            | PrimOp::DbspApply
            | PrimOp::KeypathShow
            | PrimOp::KeypathOrigin
            | PrimOp::KeypathShard
            | PrimOp::KeypathEntries
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
            | PrimOp::StoreOp
            | PrimOp::StrFromBytes
            | PrimOp::CastToF64
            | PrimOp::CastToF32
            | PrimOp::CastFloatFormat
            | PrimOp::CastF32ToStr
            | PrimOp::StrCodepoints
            | PrimOp::StrSplit
            | PrimOp::StrJoin
            | PrimOp::StrLower
            | PrimOp::StrUpper
            | PrimOp::StrTrim
            | PrimOp::StrNfc
            | PrimOp::StrNfd
            | PrimOp::StrNfkc
            | PrimOp::StrNfkd
            | PrimOp::RangeMake { .. }
            | PrimOp::RangeMakeOpen
            | PrimOp::RangeLen
            | PrimOp::RangeGet
            | PrimOp::RangeContains
            | PrimOp::RangeSlice
            | PrimOp::SeqRangeSummary
            | PrimOp::ParFold
            | PrimOp::AtomTag
            | PrimOp::AtomIs(_)
            | PrimOp::IsAnyAtom
    )
}

/// Iteratively checks whether `val`'s static [`ZirType`] (flattening any nested
/// [`ZirType::Union`] arms without native recursion) matches `pred`.
fn value_type_any(module: &ZirModule, val: ValueId, pred: fn(&ZirType) -> bool) -> bool {
    let mut stack: Vec<&ZirType> = module.edge_fact(val).map(|f| &f.ty).into_iter().collect();
    while let Some(cur) = stack.pop() {
        if let ZirType::Union(arms) = cur {
            stack.extend(arms.iter());
        } else if pred(cur) {
            return true;
        }
    }
    false
}

/// Returns `true` when `val` may hold a heap-allocated `Str` (`Str`, `Unknown`, or union).
#[inline]
pub(crate) fn value_may_be_str(module: &ZirModule, val: ValueId) -> bool {
    value_type_any(module, val, |ty| {
        matches!(ty, ZirType::Str | ZirType::Unknown)
    })
}

/// Returns `true` when `val` may hold a persistent `Set` (`Set(_)`, `Unknown`, or union).
#[inline]
pub(crate) fn value_may_be_set(module: &ZirModule, val: ValueId) -> bool {
    value_type_any(module, val, |ty| {
        matches!(ty, ZirType::Set(_) | ZirType::Unknown)
    })
}

/// Returns `true` when `val` may hold a payload-bearing failure atom (`Atom(None)`,
/// `Unknown`, or a union containing either).
#[inline]
pub(crate) fn value_may_hold_payload_atom(module: &ZirModule, val: ValueId) -> bool {
    value_type_any(module, val, |ty| {
        matches!(ty, ZirType::Atom(None) | ZirType::Unknown)
    })
}

/// Returns `true` when `val` may hold a callback closure (`Function`, `Unknown`, or union).
#[inline]
pub(crate) fn value_may_be_function(module: &ZirModule, val: ValueId) -> bool {
    value_type_any(module, val, |ty| {
        matches!(ty, ZirType::Function { .. } | ZirType::Unknown)
    })
}

/// Type-aware aliasing check for operand `slot` of `op` with output `out`.
///
/// Unboxed scalars (`!value_needs_rc`) carry zero heap allocation and zero RC,
/// so they never create heap aliasing between containers and projections.
/// For heap/mixed values, accounts for:
/// 1. Static container/projection/wrap/callback aliasing (`prim_aliases_slot`),
/// 2. `PrimOp::Add` rope concatenation (`RopeConcat(a, b)`) on `Str`/`Unknown`,
/// 3. `PrimOp::MapGet` on `Set` returning the `key` (slot 1) directly,
/// 4. Callback operands passed to higher-order `Seq*` / `JoinDiff` primitives,
/// 5. Failure-atom forwarding on every fallible `PrimOp` except the 5 predicates
///    (`Eq`, `Ne`, `AtomTag`, `AtomIs`, `IsAnyAtom`).
pub(crate) fn prim_slot_aliases(
    module: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
    out: ValueId,
    slot: usize,
) -> bool {
    let Some(&inp) = inputs.get(slot) else {
        return false;
    };
    if !value_needs_rc(module, inp) || !value_needs_rc(module, out) {
        return false;
    }
    if prim_aliases_slot(op, slot) {
        return true;
    }
    if matches!(op, PrimOp::Add) && (value_may_be_str(module, inp) || value_may_be_str(module, out))
    {
        return true;
    }
    if matches!(op, PrimOp::CastToStr | PrimOp::CastF32ToStr) && value_may_be_str(module, inp) {
        return true;
    }
    if matches!(op, PrimOp::MapGet)
        && slot == 1
        && inputs
            .first()
            .is_some_and(|&base| value_may_be_set(module, base))
    {
        return true;
    }
    if matches!(
        op,
        PrimOp::SeqSort | PrimOp::SeqSliceByKey | PrimOp::JoinDiff
    ) && value_may_be_function(module, inp)
    {
        return true;
    }
    !matches!(
        op,
        PrimOp::Eq | PrimOp::Ne | PrimOp::AtomTag | PrimOp::AtomIs(_) | PrimOp::IsAnyAtom
    ) && value_may_hold_payload_atom(module, inp)
}
