//! Centralized metadata, codec tags, S-expression names, Perceus slot
//! ownership rules, and allocation uniqueness flags for [`PrimOp`].

use crate::facts::ZirType;
use crate::ir::{ConstVal, NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};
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

const fn prim_ext_simple_meta(op: PrimOp) -> Option<(u8, &'static str)> {
    match op {
        PrimOp::SetMake => Some((50, "set-make")),
        PrimOp::SetInsert => Some((51, "set-insert")),
        PrimOp::SetRemove => Some((52, "set-remove")),
        PrimOp::SetContains => Some((53, "set-contains")),
        PrimOp::SetLen => Some((54, "set-len")),
        PrimOp::SetUnion => Some((55, "set-union")),
        PrimOp::SetInter => Some((56, "set-inter")),
        PrimOp::SetDiff => Some((57, "set-diff")),
        PrimOp::BytesMake => Some((58, "bytes-make")),
        PrimOp::BytesLen => Some((59, "bytes-len")),
        PrimOp::BytesGet => Some((60, "bytes-get")),
        PrimOp::BytesSlice => Some((61, "bytes-slice")),
        PrimOp::BytesConcat => Some((62, "bytes-concat")),
        PrimOp::RangeMake { inclusive: true } => Some((63, "range-make-incl")),
        PrimOp::RangeMake { inclusive: false } => Some((64, "range-make-excl")),
        PrimOp::RangeMakeOpen => Some((65, "range-make-open")),
        PrimOp::RangeLen => Some((66, "range-len")),
        PrimOp::RangeGet => Some((67, "range-get")),
        PrimOp::RangeContains => Some((68, "range-contains")),
        PrimOp::RangeSlice => Some((69, "range-slice")),
        PrimOp::Reindex => Some((70, "reindex")),
        PrimOp::Group => Some((71, "group")),
        PrimOp::Discard => Some((72, "discard")),
        PrimOp::MapInverse => Some((73, "map-inverse")),
        PrimOp::MapImage => Some((74, "map-image")),
        PrimOp::Classes => Some((75, "classes")),
        PrimOp::SeqMake => Some((76, "seq-make")),
        PrimOp::SeqConcat => Some((77, "seq-concat")),
        PrimOp::SeqSlice => Some((78, "seq-slice")),
        PrimOp::SeqSliceByKey => Some((79, "seq-slice-by-key")),
        PrimOp::SeqSort => Some((80, "seq-sort")),
        PrimOp::SeqChunkBy => Some((81, "seq-chunk-by")),
        PrimOp::SeqRangeSummary => Some((82, "seq-range-summary")),
        PrimOp::SeqOrderedValues => Some((83, "seq-ordered-values")),
        PrimOp::PrefixScan => Some((84, "prefix-scan")),
        PrimOp::Join3 => Some((85, "join3")),
        PrimOp::JoinDiff => Some((86, "join-diff")),
        PrimOp::JoinNWay => Some((87, "join-nway")),
        PrimOp::BoxAllocZeroed => Some((88, "box-alloc-zeroed")),
        PrimOp::WriteHoleSlot => Some((89, "write-hole-slot")),
        _ => None,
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

const fn prim_from_ext_tag(tag: u8) -> Option<PrimOp> {
    match tag {
        50 => Some(PrimOp::SetMake),
        51 => Some(PrimOp::SetInsert),
        52 => Some(PrimOp::SetRemove),
        53 => Some(PrimOp::SetContains),
        54 => Some(PrimOp::SetLen),
        55 => Some(PrimOp::SetUnion),
        56 => Some(PrimOp::SetInter),
        57 => Some(PrimOp::SetDiff),
        58 => Some(PrimOp::BytesMake),
        59 => Some(PrimOp::BytesLen),
        60 => Some(PrimOp::BytesGet),
        61 => Some(PrimOp::BytesSlice),
        62 => Some(PrimOp::BytesConcat),
        63 => Some(PrimOp::RangeMake { inclusive: true }),
        64 => Some(PrimOp::RangeMake { inclusive: false }),
        65 => Some(PrimOp::RangeMakeOpen),
        66 => Some(PrimOp::RangeLen),
        67 => Some(PrimOp::RangeGet),
        68 => Some(PrimOp::RangeContains),
        69 => Some(PrimOp::RangeSlice),
        70 => Some(PrimOp::Reindex),
        71 => Some(PrimOp::Group),
        72 => Some(PrimOp::Discard),
        73 => Some(PrimOp::MapInverse),
        74 => Some(PrimOp::MapImage),
        75 => Some(PrimOp::Classes),
        76 => Some(PrimOp::SeqMake),
        77 => Some(PrimOp::SeqConcat),
        78 => Some(PrimOp::SeqSlice),
        79 => Some(PrimOp::SeqSliceByKey),
        80 => Some(PrimOp::SeqSort),
        81 => Some(PrimOp::SeqChunkBy),
        82 => Some(PrimOp::SeqRangeSummary),
        83 => Some(PrimOp::SeqOrderedValues),
        84 => Some(PrimOp::PrefixScan),
        85 => Some(PrimOp::Join3),
        86 => Some(PrimOp::JoinDiff),
        87 => Some(PrimOp::JoinNWay),
        88 => Some(PrimOp::BoxAllocZeroed),
        89 => Some(PrimOp::WriteHoleSlot),
        _ => None,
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

fn prim_from_ext_text(name: &str) -> Option<PrimOp> {
    match name {
        "set-make" => Some(PrimOp::SetMake),
        "set-insert" => Some(PrimOp::SetInsert),
        "set-remove" => Some(PrimOp::SetRemove),
        "set-contains" => Some(PrimOp::SetContains),
        "set-len" => Some(PrimOp::SetLen),
        "set-union" => Some(PrimOp::SetUnion),
        "set-inter" => Some(PrimOp::SetInter),
        "set-diff" => Some(PrimOp::SetDiff),
        "bytes-make" => Some(PrimOp::BytesMake),
        "bytes-len" => Some(PrimOp::BytesLen),
        "bytes-get" => Some(PrimOp::BytesGet),
        "bytes-slice" => Some(PrimOp::BytesSlice),
        "bytes-concat" => Some(PrimOp::BytesConcat),
        "range-make-incl" => Some(PrimOp::RangeMake { inclusive: true }),
        "range-make-excl" => Some(PrimOp::RangeMake { inclusive: false }),
        "range-make-open" => Some(PrimOp::RangeMakeOpen),
        "range-len" => Some(PrimOp::RangeLen),
        "range-get" => Some(PrimOp::RangeGet),
        "range-contains" => Some(PrimOp::RangeContains),
        "range-slice" => Some(PrimOp::RangeSlice),
        "reindex" => Some(PrimOp::Reindex),
        "group" => Some(PrimOp::Group),
        "discard" => Some(PrimOp::Discard),
        "map-inverse" => Some(PrimOp::MapInverse),
        "map-image" => Some(PrimOp::MapImage),
        "classes" => Some(PrimOp::Classes),
        "seq-make" => Some(PrimOp::SeqMake),
        "seq-concat" => Some(PrimOp::SeqConcat),
        "seq-slice" => Some(PrimOp::SeqSlice),
        "seq-slice-by-key" => Some(PrimOp::SeqSliceByKey),
        "seq-sort" => Some(PrimOp::SeqSort),
        "seq-chunk-by" => Some(PrimOp::SeqChunkBy),
        "seq-range-summary" => Some(PrimOp::SeqRangeSummary),
        "seq-ordered-values" => Some(PrimOp::SeqOrderedValues),
        "prefix-scan" => Some(PrimOp::PrefixScan),
        "join3" => Some(PrimOp::Join3),
        "join-diff" => Some(PrimOp::JoinDiff),
        "join-nway" => Some(PrimOp::JoinNWay),
        "box-alloc-zeroed" => Some(PrimOp::BoxAllocZeroed),
        "write-hole-slot" => Some(PrimOp::WriteHoleSlot),
        _ => None,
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
#[inline]
#[must_use]
pub const fn prim_is_non_retaining_read(op: PrimOp, slot: usize) -> bool {
    match op {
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
        | PrimOp::IsAnyAtom => true,
        PrimOp::MapGet => slot == 0,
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
