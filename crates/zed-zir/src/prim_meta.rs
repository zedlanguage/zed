//! Centralized metadata, codec tags, S-expression names, Perceus slot
//! ownership rules, and allocation uniqueness flags for [`PrimOp`].

use crate::facts::ZirType;
use crate::ir::{ConstVal, NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};
use crate::prim_meta_ext::{prim_ext_simple_meta, prim_from_ext_tag, prim_from_ext_text};
use crate::rc_reuse::ReuseLayout;

/// Returns the `(binary_tag, text_name)` pair for every payload-free [`PrimOp`],
/// or `None` for the five payload-carrying primitives (`TupleGet`, `AtomWrap`,
/// `AtomIs`, `RecordGet`, `RecordWith`).
#[must_use]
pub(crate) const fn prim_simple_meta(op: PrimOp) -> Option<(u8, &'static str)> {
    match op {
        PrimOp::Add => Some((0, "add")),
        PrimOp::Sub => Some((1, "sub")),
        PrimOp::Mul => Some((2, "mul")),
        PrimOp::Div => Some((3, "div")),
        PrimOp::Mod => Some((4, "mod")),
        PrimOp::Neg => Some((5, "neg")),
        PrimOp::Abs => Some((6, "abs")),
        PrimOp::Pow => Some((7, "pow")),
        PrimOp::Eq => Some((8, "eq")),
        PrimOp::Ne => Some((9, "ne")),
        PrimOp::Lt => Some((10, "lt")),
        PrimOp::Le => Some((11, "le")),
        PrimOp::Gt => Some((12, "gt")),
        PrimOp::Ge => Some((13, "ge")),
        PrimOp::And => Some((14, "and")),
        PrimOp::Or => Some((15, "or")),
        PrimOp::Not => Some((16, "not")),
        PrimOp::Xor => Some((17, "xor")),
        PrimOp::BitAnd => Some((18, "bit-and")),
        PrimOp::BitOr => Some((19, "bit-or")),
        PrimOp::BitXor => Some((20, "bit-xor")),
        PrimOp::BitNot => Some((21, "bit-not")),
        PrimOp::Shl => Some((22, "shl")),
        PrimOp::Shr => Some((23, "shr")),
        PrimOp::TupleMake => Some((24, "tuple-make")),
        PrimOp::ArrayMake => Some((26, "array-make")),
        PrimOp::ArrayGet => Some((27, "array-get")),
        PrimOp::ArrayLen => Some((28, "array-len")),
        PrimOp::ArraySlice => Some((29, "array-slice")),
        PrimOp::AtomTag => Some((31, "atom-tag")),
        PrimOp::AtomPayload => Some((32, "atom-payload")),
        PrimOp::RecordMake => Some((34, "record-make")),
        PrimOp::IsAnyAtom => Some((37, "is-any-atom")),
        PrimOp::ArrayPush => Some((38, "array-push")),
        PrimOp::ArrayPop => Some((39, "array-pop")),
        PrimOp::ArraySet => Some((40, "array-set")),
        PrimOp::ArrayConcat => Some((41, "array-concat")),
        PrimOp::MapMake => Some((42, "map-make")),
        PrimOp::MapGet => Some((43, "map-get")),
        PrimOp::MapSet => Some((44, "map-set")),
        PrimOp::MapRemove => Some((45, "map-remove")),
        PrimOp::MapLen => Some((46, "map-len")),
        PrimOp::MapContains => Some((47, "map-contains")),
        PrimOp::MapKeys => Some((48, "map-keys")),
        PrimOp::MapValues => Some((49, "map-values")),
        other => prim_ext_simple_meta(other),
    }
}

/// Decodes a payload-free [`PrimOp`] from its binary wire tag.
#[must_use]
pub(crate) const fn prim_from_simple_tag(tag: u8) -> Option<PrimOp> {
    match tag {
        0 => Some(PrimOp::Add),
        1 => Some(PrimOp::Sub),
        2 => Some(PrimOp::Mul),
        3 => Some(PrimOp::Div),
        4 => Some(PrimOp::Mod),
        5 => Some(PrimOp::Neg),
        6 => Some(PrimOp::Abs),
        7 => Some(PrimOp::Pow),
        8 => Some(PrimOp::Eq),
        9 => Some(PrimOp::Ne),
        10 => Some(PrimOp::Lt),
        11 => Some(PrimOp::Le),
        12 => Some(PrimOp::Gt),
        13 => Some(PrimOp::Ge),
        14 => Some(PrimOp::And),
        15 => Some(PrimOp::Or),
        16 => Some(PrimOp::Not),
        17 => Some(PrimOp::Xor),
        18 => Some(PrimOp::BitAnd),
        19 => Some(PrimOp::BitOr),
        20 => Some(PrimOp::BitXor),
        21 => Some(PrimOp::BitNot),
        22 => Some(PrimOp::Shl),
        23 => Some(PrimOp::Shr),
        24 => Some(PrimOp::TupleMake),
        26 => Some(PrimOp::ArrayMake),
        27 => Some(PrimOp::ArrayGet),
        28 => Some(PrimOp::ArrayLen),
        29 => Some(PrimOp::ArraySlice),
        31 => Some(PrimOp::AtomTag),
        32 => Some(PrimOp::AtomPayload),
        34 => Some(PrimOp::RecordMake),
        37 => Some(PrimOp::IsAnyAtom),
        38 => Some(PrimOp::ArrayPush),
        39 => Some(PrimOp::ArrayPop),
        40 => Some(PrimOp::ArraySet),
        41 => Some(PrimOp::ArrayConcat),
        42 => Some(PrimOp::MapMake),
        43 => Some(PrimOp::MapGet),
        44 => Some(PrimOp::MapSet),
        45 => Some(PrimOp::MapRemove),
        46 => Some(PrimOp::MapLen),
        47 => Some(PrimOp::MapContains),
        48 => Some(PrimOp::MapKeys),
        49 => Some(PrimOp::MapValues),
        other => prim_from_ext_tag(other),
    }
}

/// Decodes a payload-free [`PrimOp`] from its canonical S-expression name.
#[must_use]
pub(crate) fn prim_from_simple_text(name: &str) -> Option<PrimOp> {
    match name {
        "add" => Some(PrimOp::Add),
        "sub" => Some(PrimOp::Sub),
        "mul" => Some(PrimOp::Mul),
        "div" => Some(PrimOp::Div),
        "mod" => Some(PrimOp::Mod),
        "neg" => Some(PrimOp::Neg),
        "abs" => Some(PrimOp::Abs),
        "pow" => Some(PrimOp::Pow),
        "eq" => Some(PrimOp::Eq),
        "ne" => Some(PrimOp::Ne),
        "lt" => Some(PrimOp::Lt),
        "le" => Some(PrimOp::Le),
        "gt" => Some(PrimOp::Gt),
        "ge" => Some(PrimOp::Ge),
        "and" => Some(PrimOp::And),
        "or" => Some(PrimOp::Or),
        "not" => Some(PrimOp::Not),
        "xor" => Some(PrimOp::Xor),
        "bit-and" => Some(PrimOp::BitAnd),
        "bit-or" => Some(PrimOp::BitOr),
        "bit-xor" => Some(PrimOp::BitXor),
        "bit-not" => Some(PrimOp::BitNot),
        "shl" => Some(PrimOp::Shl),
        "shr" => Some(PrimOp::Shr),
        "tuple-make" => Some(PrimOp::TupleMake),
        "array-make" => Some(PrimOp::ArrayMake),
        "array-get" => Some(PrimOp::ArrayGet),
        "array-len" => Some(PrimOp::ArrayLen),
        "array-slice" => Some(PrimOp::ArraySlice),
        "atom-tag" => Some(PrimOp::AtomTag),
        "atom-payload" => Some(PrimOp::AtomPayload),
        "record-make" => Some(PrimOp::RecordMake),
        "is-any-atom" => Some(PrimOp::IsAnyAtom),
        "array-push" => Some(PrimOp::ArrayPush),
        "array-pop" => Some(PrimOp::ArrayPop),
        "array-set" => Some(PrimOp::ArraySet),
        "array-concat" => Some(PrimOp::ArrayConcat),
        "map-make" => Some(PrimOp::MapMake),
        "map-get" => Some(PrimOp::MapGet),
        "map-set" => Some(PrimOp::MapSet),
        "map-remove" => Some(PrimOp::MapRemove),
        "map-len" => Some(PrimOp::MapLen),
        "map-contains" => Some(PrimOp::MapContains),
        "map-keys" => Some(PrimOp::MapKeys),
        "map-values" => Some(PrimOp::MapValues),
        other => prim_from_ext_text(other),
    }
}

/// Returns `true` when operand `slot` of `op` transfers ownership (`Owned`)
/// into the result or copy-on-write persistent collection root.
#[inline]
#[must_use]
pub(crate) const fn prim_consumes_slot(op: PrimOp, slot: usize) -> bool {
    match op {
        PrimOp::TupleMake
        | PrimOp::ArrayMake
        | PrimOp::AtomWrap(_)
        | PrimOp::RecordMake
        | PrimOp::RecordWith(_)
        | PrimOp::ArrayPush
        | PrimOp::ArrayPop
        | PrimOp::ArrayConcat
        | PrimOp::MapMake
        | PrimOp::MapSet
        | PrimOp::SetMake
        | PrimOp::SetInsert => true,
        PrimOp::ArraySet => slot == 0 || slot == 2,
        PrimOp::BoxAllocZeroed => slot >= 1,
        PrimOp::WriteHoleSlot => slot == 2,
        PrimOp::MapRemove | PrimOp::SetRemove => slot == 0,
        _ => false,
    }
}

/// Derives the static [`ReuseLayout`] of a [`PrimOp::BoxAllocZeroed`] node from
/// its descriptor constant (`0` -> `Tuple`, `1` -> `Array`, `#atom` -> `AtomPayload`).
#[must_use]
pub(crate) fn box_alloc_zeroed_layout(
    module: &ZirModule,
    nid: NodeId,
    in_len: u32,
) -> Option<ReuseLayout> {
    if in_len < 2 {
        return None;
    }
    let field_count = in_len - 1;
    let desc_val = *module.node_inputs(nid)?.first()?;
    let ValueOrigin::NodeOutput {
        node: desc_nid,
        index: 0,
    } = module.values.get(desc_val)?.origin
    else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(desc_nid)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        ConstVal::Int(n) if n.is_zero() => Some(ReuseLayout::Tuple(field_count)),
        ConstVal::Int(n) if n.to_i64() == Some(1) => Some(ReuseLayout::Array(field_count)),
        ConstVal::Atom(_) if field_count == 1 => Some(ReuseLayout::AtomPayload),
        _ => None,
    }
}

/// Strict allowlist of `(op, slot)` pairs whose runtime execution never retains a
/// heap reference to operand `slot` in its result (`rc(slot)` is unchanged on return).
///
/// Includes non-overloaded numeric/boolean/bitwise ops, length/membership/tag
/// predicates, non-retained index/key lookup slots, and acyclic element
/// projections (`TupleGet`, `ArrayGet`, `RecordGet`, `MapGet` container slot `0`,
/// `AtomPayload`). Excludes `Add` (on `Str`, `rope_concat` retains both operands
/// and returns the non-empty operand retained on `""`; numeric `Add` is handled
/// type-awarely by `prim_slot_is_non_retaining_read`), `MapGet` key slot `1`
/// (`PSet` self-map lookup retains and returns the probe key), and retaining
/// borrows (`Seq*`, `ArraySlice`, `SetUnion`/`Inter`/`Diff`, `BytesSlice`/`Concat`,
/// `Reindex`, `Group`, `Discard`, `MapInverse`, `MapImage`, `Classes`, `Join*`,
/// `PrefixScan`). Holds for non-atom operands only (see `mark_atom_passthrough_reads`).
const fn prim_is_non_retaining_scalar_or_coll(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Sub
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
            | PrimOp::SetLen
            | PrimOp::BytesLen
            | PrimOp::RangeLen
            | PrimOp::MapContains
            | PrimOp::SetContains
            | PrimOp::RangeContains
            | PrimOp::BytesGet
            | PrimOp::RangeGet
            | PrimOp::TupleGet(_)
            | PrimOp::ArrayGet
            | PrimOp::RecordGet(_)
            | PrimOp::AtomPayload
            | PrimOp::AtomTag
            | PrimOp::AtomIs(_)
            | PrimOp::IsAnyAtom
            | PrimOp::ParFold
    )
}

const fn prim_is_non_retaining_str_or_meta(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::StrFromCodepoint
            | PrimOp::StrCharAt
            | PrimOp::StrByteAt
            | PrimOp::StrLen
            | PrimOp::StrByteLen
            | PrimOp::StrBytes
            | PrimOp::CodecApply
            | PrimOp::DbspApply
            | PrimOp::KeypathShow
            | PrimOp::KeypathOrigin
            | PrimOp::KeypathOriginShow
            | PrimOp::KeypathShard
            | PrimOp::KeypathEntries
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
            | PrimOp::StoreOp
            | PrimOp::StrFromBytes
            | PrimOp::CastToInt
            | PrimOp::CastToF64
            | PrimOp::CastToF32
            | PrimOp::CastFloatFormat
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
    )
}

/// Returns `true` iff input `slot` of `op` is a non-retaining borrow read.
#[inline]
#[must_use]
pub const fn prim_is_non_retaining_read(op: PrimOp, slot: usize) -> bool {
    if prim_is_non_retaining_scalar_or_coll(op) || prim_is_non_retaining_str_or_meta(op) {
        return true;
    }
    match op {
        PrimOp::MapGet => slot == 0,
        PrimOp::RtCompile => slot < 3,
        PrimOp::ArraySet | PrimOp::MapRemove | PrimOp::SetRemove => slot == 1,
        _ => false,
    }
}

/// Iteratively returns `true` iff `vid` is produced by an atom node
/// (`Const(Atom)` / `AtomWrap`), lacks an `EdgeFact`, or has a type admitting
/// `Atom` or `Unknown` (including inside `Union`).
#[must_use]
pub(crate) fn value_may_be_atom(module: &ZirModule, vid: ValueId) -> bool {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|v| v.origin) {
        match module.nodes.get(node).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::AtomWrap(_))) => return true,
            Some(NodeKind::Const(cid))
                if matches!(module.const_val(cid), Some(ConstVal::Atom(_))) =>
            {
                return true;
            }
            _ => {}
        }
    }
    let Some(fact) = module.edge_fact(vid) else {
        return true;
    };
    let mut stack = vec![&fact.ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(_) | ZirType::Unknown => return true,
            ZirType::Union(elems) => stack.extend(elems.iter()),
            _ => {}
        }
    }
    false
}

/// Returns `true` iff a `RangeMake`/`RangeMakeOpen`/`RangeSlice` node has any
/// input or output edge that may carry a failure atom (in which case runtime
/// propagation returns a retained `AtomPayload` rather than a `Range` cell).
#[must_use]
pub(crate) fn range_node_has_atom_edge(module: &ZirModule, nid: NodeId) -> bool {
    module
        .node_inputs(nid)
        .unwrap_or(&[])
        .iter()
        .chain(module.node_outputs(nid).unwrap_or(&[]).iter())
        .any(|&v| value_may_be_atom(module, v))
}

/// Layout for a value whose type fact is `Range`: returns `None` for a
/// `RangeMake`/`RangeMakeOpen`/`RangeSlice` output so `alloc_layout` alone decides.
#[must_use]
pub(crate) fn range_fact_layout(module: &ZirModule, origin: ValueOrigin) -> Option<ReuseLayout> {
    use PrimOp::{RangeMake, RangeMakeOpen, RangeSlice};
    let ValueOrigin::NodeOutput { node, .. } = origin else {
        return Some(ReuseLayout::Range);
    };
    match module.nodes.get(node).map(|n| &n.kind) {
        Some(NodeKind::Prim(RangeMake { .. } | RangeMakeOpen | RangeSlice)) => None,
        _ => Some(ReuseLayout::Range),
    }
}

/// Strict allowlist of [`PrimOp`] constructors that unconditionally allocate a
/// fresh unaliased heap value (never returning a retained input collection,
/// element projection, identity operand, or propagated user atom).
#[inline]
#[must_use]
pub(crate) const fn prim_produces_unique(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::TupleMake
            | PrimOp::ArrayMake
            | PrimOp::AtomWrap(_)
            | PrimOp::RecordMake
            | PrimOp::MapMake
            | PrimOp::SetMake
            | PrimOp::BoxAllocZeroed
    )
}

/// Returns `true` for copy-on-write mutating primitives that update their
/// container in place when `rc == 1`; pending `Drop`s must execute before
/// these ops rather than being deferred into a later `TryReuse`.
#[inline]
#[must_use]
pub(crate) const fn prim_is_cow_mutator(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArrayPush
            | PrimOp::ArrayPop
            | PrimOp::ArraySet
            | PrimOp::ArrayConcat
            | PrimOp::MapSet
            | PrimOp::MapRemove
            | PrimOp::SetInsert
            | PrimOp::SetRemove
            | PrimOp::SetUnion
            | PrimOp::SetInter
            | PrimOp::SetDiff
            | PrimOp::BytesConcat
            | PrimOp::SeqConcat
            | PrimOp::CollPatch
            | PrimOp::RecordWith(_)
    )
}
