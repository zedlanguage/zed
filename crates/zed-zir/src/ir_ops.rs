//! Constant literals, primitive operations, and RVSDG node opcodes.

use zed_intern::SymId;

use crate::intrinsics::IntrinsicId;
use crate::ir::{ConstId, FuncId, IdSpan, RegionId};
pub use crate::ir_const::{ConstVal, PrimArity};
pub use crate::par_bool::ParBoolOp;
pub use crate::par_fork::{ForkMode, JoinMode};

/// Primitive scalar, aggregate, and atom-payload operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PrimOp {
    /// Addition (`a + b`).
    Add,
    /// Subtraction (`a - b`).
    Sub,
    /// Multiplication (`a * b`).
    Mul,
    /// Division (`a / b`).
    Div,
    /// Remainder / modulo (`a % b`).
    Mod,
    /// Unary negation (`-a`).
    Neg,
    /// Absolute value (`|a|`).
    Abs,
    /// Exponentiation (`a ^ b`).
    Pow,
    /// Equality comparison (`a == b`).
    Eq,
    /// Inequality comparison (`a != b`).
    Ne,
    /// Less-than comparison (`a < b`).
    Lt,
    /// Less-or-equal comparison (`a <= b`).
    Le,
    /// Greater-than comparison (`a > b`).
    Gt,
    /// Greater-or-equal comparison (`a >= b`).
    Ge,
    /// Logical conjunction (`a && b`).
    And,
    /// Logical disjunction (`a || b`).
    Or,
    /// Logical negation (`!a`).
    Not,
    /// Logical exclusive-or (`a xor b`).
    Xor,
    /// Bitwise AND (`a & b`).
    BitAnd,
    /// Bitwise OR (`a | b`).
    BitOr,
    /// Bitwise XOR (`a ^ b`).
    BitXor,
    /// Bitwise NOT (`~a`).
    BitNot,
    /// Bitwise left shift (`a << b`).
    Shl,
    /// Bitwise right shift (`a >> b`).
    Shr,
    /// Tuple construction from `0..` operands.
    TupleMake,
    /// Tuple projection at compile-time field index.
    TupleGet(u32),
    /// Array construction from `0..` elements.
    ArrayMake,
    /// Array element indexing `(array, index)`.
    ArrayGet,
    /// Array element count `(array)`.
    ArrayLen,
    /// Array slice `(array, start, end)`.
    ArraySlice,
    /// Attaches one or more payload values to failure/tag atom `#sym`.
    AtomWrap(SymId),
    /// Extracts the tag atom from an atom-wrapped value.
    AtomTag,
    /// Extracts the payload from an atom-wrapped value.
    AtomPayload,
    /// Tests whether a value carries atom `#sym`.
    AtomIs(SymId),
    /// Tests whether a value is any bare or payload-carrying atom (`#_`).
    IsAnyAtom,
    /// Structural record construction from alternating `(Const(Atom(field)), value)` pairs.
    RecordMake,
    /// Structural record field projection `(record) -> field_value`.
    RecordGet(SymId),
    /// Functional structural record update `(record, new_value) -> updated_record`.
    RecordWith(SymId),
    /// Persistent array append `(array, elem) -> array`.
    ArrayPush,
    /// Persistent array pop `(array) -> (array, elem) | #empty`.
    ArrayPop,
    /// Persistent array element update `(array, index, value) -> array | #outOfBounds`.
    ArraySet,
    /// Persistent array concatenation `(lhs, rhs) -> array`.
    ArrayConcat,
    /// Persistent map construction from alternating `(k0, v0, ...)` inputs.
    MapMake,
    /// Persistent map lookup `(map, key) -> value | #notFound`.
    MapGet,
    /// Persistent map insertion/update `(map, key, value) -> map`.
    MapSet,
    /// Persistent map deletion `(map, key) -> map`.
    MapRemove,
    /// Persistent map entry count `(map) -> int`.
    MapLen,
    /// Persistent map key membership test `(map, key) -> bool`.
    MapContains,
    /// Persistent map key array extraction `(map) -> [K]`.
    MapKeys,
    /// Persistent map value array extraction `(map) -> [V]`.
    MapValues,
    /// Persistent set construction from `0..` elements.
    SetMake,
    /// Persistent set insertion `(set, elem) -> set`.
    SetInsert,
    /// Persistent set deletion `(set, elem) -> set`.
    SetRemove,
    /// Persistent set membership test `(set, elem) -> bool`.
    SetContains,
    /// Persistent set cardinality `(set) -> int`.
    SetLen,
    /// Persistent set union `(lhs, rhs) -> set`.
    SetUnion,
    /// Persistent set intersection `(lhs, rhs) -> set`.
    SetInter,
    /// Persistent set difference `(lhs, rhs) -> set`.
    SetDiff,
    /// Byte-sequence construction from `0..` byte integer inputs.
    BytesMake,
    /// Byte-sequence length `(bytes) -> int`.
    BytesLen,
    /// Byte-sequence indexing `(bytes, index) -> int[0..=255] | #outOfBounds`.
    BytesGet,
    /// Zero-copy byte slice `(bytes, start, end) -> Bytes`.
    BytesSlice,
    /// Byte-sequence concatenation `(lhs, rhs) -> Bytes`.
    BytesConcat,
    /// Finite integer range construction `(start, end) -> Range(int)`.
    RangeMake {
        /// `true` for inclusive (`start..=end`), `false` for exclusive (`start..<end`).
        inclusive: bool,
    },
    /// Open-ended integer range construction `(start) -> Range(int)`.
    RangeMakeOpen,
    /// Finite range cardinality `(range) -> int`.
    RangeLen,
    /// Range lookup `(range, key) -> int | #outOfBounds`.
    RangeGet,
    /// Range membership test `(range, val) -> bool`.
    RangeContains,
    /// Range sub-slice `(range, start, end) -> Range(int)`.
    RangeSlice,
    /// Certified key/value remap `(source, key_fn, [val_fn]) -> collection` (`R3-02a`).
    Reindex,
    /// Keyed widening group `(source, key_fn) -> Map(K2, Map(K1, V))` (`R3-02a`).
    Group,
    /// Collection filter `(source, pred_fn) -> collection` (`R3-02a`).
    Discard,
    /// Map inversion `(source) -> Map(V, K) | #collision` (`R3-02a`).
    MapInverse,
    /// Distinct value set extraction `(source) -> Set(V)` (`R3-02a`).
    MapImage,
    /// Connected-component partitioning `(links) -> Map(K, Map(K, ()))` (`R3-02a`).
    Classes,
    /// Persistent `WB(3, 2)` ordered sequence construction (`R3-02b2`).
    SeqMake,
    /// Persistent `O(log(n + m))` sequence concatenation (`R3-02b2`).
    SeqConcat,
    /// Persistent `O(log n)` positional sequence range slice `(seq, lo, hi)` (`R3-02b2`).
    SeqSlice,
    /// Key-ordered sequence/map range slice `(coll, lo, hi, flags [, key_fn])` (`R3-02b2`).
    SeqSliceByKey,
    /// Order-aware sort / reverse `(coll, flags [, key_fn])` (`R3-02b2`).
    SeqSort,
    /// Stable contiguous key-run chunking `(coll, key_fn) -> [[T]]` (`R3-02b2`).
    SeqChunkBy,
    /// Pattern collection, partitioning, prefix/suffix, windows & dedup (`§3.4.1`, Wave Q3).
    CollPartWin,
    /// `O(log n)` augmented monoid range summary `(seq, lo, hi) -> int` (`R3-02b2`).
    SeqRangeSummary,
    /// Canonical ordered value sequence materialization `(coll) -> [V]` (`R3-02b2`).
    SeqOrderedValues,
    /// Prefix scan `(coll, flags, step_fn [, init_val]) -> [S]` (`R3-02b2`).
    PrefixScan,
    /// Binary three-region relational join `(left, right, flags [, hL, hB, hR])` (`R3-02b2`).
    Join3,
    /// Structural shared-subtree map/collection diff `(old, new, mode)` (`R3-02b2`).
    JoinDiff,
    /// N-way leapfrog join, interval overlap join, or range-algebra join `(flags, c0, c1, ...)` (`R3-02b2`).
    JoinNWay,
    /// Single-pass Value-Hole TRMC constructor allocation with zeroed/`Unit` hole slot
    /// `(desc_const, field_0, ...) -> cell`, where `desc_const` is `0` (`Tuple`), `1` (`Array`),
    /// or `#atom` (`AtomPayload`) (`design/05-01 §2.4.3`).
    BoxAllocZeroed,
    /// Single-pass Value-Hole TRMC write-once hole fill `(hole_cell, slot_idx, child_val) -> ()`,
    /// borrowing `hole_cell` and transferring one owned reference of `child_val` into the unfilled
    /// `Unit` slot (`design/05-01 §2.4.3`).
    WriteHoleSlot,
    /// Stage-time / startup-feature-mask query `target::has_intrinsic("<id>") -> bool`
    /// (`design/05-04 §5b.5`, `R9-04b/target-intrinsics-rust`).
    TargetHasIntrinsic(IntrinsicId),
    /// Single-codepoint UTF-8 string construction `from_codepoint(cp) -> Utf8String`.
    StrFromCodepoint,
    /// Codepoint indexing `s.char_at(i) -> Utf8String | #outOfBounds`.
    StrCharAt,
    /// Clamped codepoint-indexed string slice `s.slice(start, end) -> Utf8String`.
    StrSlice,
    /// Raw UTF-8 byte indexing `s.byte_at(i) -> int[0..=255] | #outOfBounds`.
    StrByteAt,
    /// Unicode scalar count `s.len` / `len(s) -> int[0..]`.
    StrLen,
    /// UTF-8 byte count `s.byte_len -> int[0..]`.
    StrByteLen,
    /// UTF-8 byte extraction `s.bytes() -> Bytes`.
    StrBytes,
    /// Strict UTF-8 validation `str_from_bytes(bs) -> Utf8String | #badEncoding`.
    StrFromBytes,
    /// Numeric cast `int(x) -> int | #notFinite` (truncates finite floats/rats toward zero).
    CastToInt,
    /// Numeric cast `f64(x) -> f64` (exact IEEE 754 round-to-nearest-even).
    CastToF64,
    /// Numeric cast `f32(x) -> f32` (single-rounded IEEE 754 `f32`).
    CastToF32,
    /// Full GPU/CPU float-format cast `(x, fmt_tag) -> f64` (`f128`..`f4e2m1`, `e8m0`).
    CastFloatFormat,
    /// Canonical string cast `Utf8String(x)` for `int | f64 | bool | Utf8String | rat`.
    CastToStr,
    /// Canonical string cast `Utf8String(x: f32)` preserving `f32` decimal precision.
    CastF32ToStr,
    /// Unicode scalar array view `s::codepoints -> [int[0..=0xD7FF] | int[0xE000..=0x10FFFF]]`.
    StrCodepoints,
    /// String split `s.split(sep) -> [Utf8String]`.
    StrSplit,
    /// Single-pass string join `[Utf8String].concat(sep) -> Utf8String`.
    StrJoin,
    /// Unicode lowercase mapping `s.lower() -> Utf8String`.
    StrLower,
    /// Unicode uppercase mapping `s.upper() -> Utf8String`.
    StrUpper,
    /// Unicode whitespace trim `s.trim() -> Utf8String`.
    StrTrim,
    /// Unicode UAX #15 NFC normalization `s::nfc -> Utf8String`.
    StrNfc,
    /// Unicode UAX #15 NFD normalization `s::nfd -> Utf8String`.
    StrNfd,
    /// Unicode UAX #15 NFKC normalization `s::nfkc -> Utf8String`.
    StrNfkc,
    /// Unicode UAX #15 NFKD normalization `s::nfkd -> Utf8String`.
    StrNfkd,
    /// Apply a signed codec layer instruction to a configured operand.
    CodecApply,
    /// Bit-identical parallel canonical-tree / compensated / exact reduction
    /// `(coll, flags_const) -> scalar_or_atom` (`R3-04/par-fold`).
    ParFold,
    /// Apply a DBSP Z-set/stream/window/delay/wave/nested-fix operator `(op, a, b, c)`.
    DbspApply,
    /// Persistent `O(|Delta| log n)` batch `patch` or positional `splice` wave
    /// `(coll, delta, flags_const, set_a, insert_a, delete_a, update_a, exists_a, missing_a, oob_a)`.
    CollPatch,
    /// Runtime keypath diagnostic formatting `(target_val, step_kind, step_val, ...) -> Utf8String` (`R3-02a`).
    KeypathShow,
    /// Runtime opaque origin construction `(target_val, anchor, kind, step_kind, step_val, ...) -> Origin` (`R3-02a`).
    KeypathOrigin,
    /// Runtime opaque origin diagnostic string projection `(origin) -> Utf8String` (`R3-02a`).
    KeypathOriginShow,
    /// Deterministic BLAKE3 keypath prefix sharding `(kp, prefix_len, shard_count) -> int` (`R3-02a`).
    KeypathShard,
    /// Canonical sorted collection keypath enumeration `(coll) -> [Utf8String]` (`R3-02a`).
    KeypathEntries,
    /// In-language runtime specialization `compile(target, static_args...)` (`R7-01/rt-compile`).
    RtCompile,
    /// Parse text/bytes with compiled `ZUG1` user grammar (`R7-03b/user-grammar`).
    GrammarParse,
    /// Serialize value with compiled `ZUG1` user grammar (`R7-03b/user-grammar`).
    GrammarSerialize,
    /// Parse delimited text records with linear error recovery (`R7-03b/user-grammar`).
    GrammarParseRecover,
    /// Dispatch a persistent WAL/snapshot store operation (`R7-03b/persist-store`).
    StoreOp,
}

impl PrimOp {
    const fn is_unary_arity(self) -> bool {
        matches!(
            self,
            Self::Neg
                | Self::Abs
                | Self::Not
                | Self::BitNot
                | Self::TupleGet(_)
                | Self::ArrayLen
                | Self::ArrayPop
                | Self::MapLen
                | Self::MapKeys
                | Self::MapValues
                | Self::MapInverse
                | Self::MapImage
                | Self::Classes
                | Self::SeqOrderedValues
                | Self::SetLen
                | Self::BytesLen
                | Self::StrFromCodepoint
                | Self::StrLen
                | Self::StrByteLen
                | Self::StrBytes
                | Self::StrFromBytes
                | Self::CastToInt
                | Self::CastToF64
                | Self::CastToF32
                | Self::CastToStr
                | Self::CastF32ToStr
                | Self::StrCodepoints
                | Self::StrLower
                | Self::StrUpper
                | Self::StrTrim
                | Self::StrNfc
                | Self::StrNfd
                | Self::StrNfkc
                | Self::StrNfkd
                | Self::RangeMakeOpen
                | Self::RangeLen
                | Self::AtomTag
                | Self::AtomPayload
                | Self::AtomIs(_)
                | Self::IsAnyAtom
                | Self::RecordGet(_)
                | Self::KeypathOriginShow
                | Self::KeypathEntries
        )
    }

    /// Returns the input arity rule for this primitive operation.
    #[must_use]
    pub const fn arity(self) -> PrimArity {
        if self.is_unary_arity() {
            return PrimArity::Exact(1);
        }
        match self {
            Self::TargetHasIntrinsic(_) => PrimArity::Exact(0),
            Self::ArraySlice
            | Self::ArraySet
            | Self::MapSet
            | Self::BytesSlice
            | Self::StrSlice
            | Self::RangeSlice
            | Self::SeqSlice
            | Self::SeqRangeSummary
            | Self::JoinDiff
            | Self::CodecApply
            | Self::KeypathShard
            | Self::GrammarParse
            | Self::GrammarSerialize
            | Self::WriteHoleSlot => PrimArity::Exact(3),
            Self::DbspApply | Self::GrammarParseRecover => PrimArity::Exact(4),
            Self::TupleMake
            | Self::ArrayMake
            | Self::RecordMake
            | Self::MapMake
            | Self::SetMake
            | Self::BytesMake
            | Self::SeqMake => PrimArity::AtLeast(0),
            Self::AtomWrap(_) | Self::KeypathShow => PrimArity::AtLeast(1),
            Self::Reindex
            | Self::SeqSort
            | Self::CollPartWin
            | Self::BoxAllocZeroed
            | Self::StoreOp => PrimArity::AtLeast(2),
            Self::SeqSliceByKey
            | Self::PrefixScan
            | Self::Join3
            | Self::JoinNWay
            | Self::CollPatch
            | Self::KeypathOrigin => PrimArity::AtLeast(3),
            Self::RtCompile => PrimArity::AtLeast(4),
            _ => PrimArity::Exact(2),
        }
    }
}

/// Port interaction kind on [`NodeKind::PortCall`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortOp {
    /// Read one value from a port: `(state_in) -> (value, state_out)`.
    Read,
    /// Push one value to a port: `(state_in, value) -> (state_out)`.
    Push,
    /// Synchronize/exchange on a port: `(state_in, args...) -> (state_out, results...)`.
    Sync,
}

/// Call target for [`NodeKind::Apply`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ApplyTarget {
    /// Direct call to a statically known top-level [`FuncId`].
    Direct(FuncId),
    /// Indirect call through a closure value supplied as `inputs[0]`.
    Indirect,
}

/// Single failure-atom handler arm in an [`NodeKind::ElseHandle`] node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ElseArm {
    /// Failure atom matched by this arm (`#atom`).
    pub atom: SymId,
    /// Handler region executed when `atom` is raised.
    pub handler: RegionId,
}

/// RVSDG node opcode and compact `Copy` structural metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NodeKind {
    /// Constant literal reference into [`crate::ZirModule::consts`].
    Const(ConstId),
    /// Primitive operation.
    Prim(PrimOp),
    /// Closure / nested function value owning `body`.
    Lambda {
        /// Body region (`RegionKind::Lambda`).
        body: RegionId,
        /// Number of call parameters (excluding captured environment inputs).
        param_count: u32,
        /// Number of return results produced by `body`.
        result_count: u32,
    },
    /// Function or closure application.
    Apply {
        /// Direct function handle or indirect closure dispatch.
        target: ApplyTarget,
    },
    /// Structured multi-way conditional/match branch owning regions in `region_pool[branches]`.
    Gamma {
        /// Slice of branch [`RegionId`]s in [`crate::ZirModule::region_pool`].
        branches: IdSpan,
    },
    /// Flat N-ary parallel temporal short-circuit boolean (`&&&` / `|||`) owning
    /// operand branch regions in `region_pool[branches]`.
    ParBool {
        /// Conjunction (`&&&`) or disjunction (`|||`).
        op: ParBoolOp,
        /// `true` under `@cryptosafe` full-scan (branch-free eager evaluation).
        full_scan: bool,
        /// Slice of operand [`RegionId`]s (`len >= 2`) in [`crate::ZirModule::region_pool`].
        branches: IdSpan,
    },
    /// Structured dynamic parallel fork-join or idle-core speculative branch select
    /// (`R7-02b/par-fork-plan`, `design/05-05 §3.5(2)`).
    ParFork {
        /// Join semantics (`All`, `CancelOnFalse`, `CancelOnTrue`, `SpeculativeSelect`).
        join_mode: JoinMode,
        /// Static work-quantum admission mode (`Always`, `Guarded`, `Inline`).
        fork_mode: ForkMode,
        /// Speculative arm eligibility bitmask (non-zero only for `SpeculativeSelect`).
        spec_arm_mask: u32,
        /// Slice of branch [`RegionId`]s (`len >= 2`, `>= 3` for `SpeculativeSelect`) in `region_pool`.
        branches: IdSpan,
    },
    /// Statically carved, transitive-reduced partial-order chunk schedule
    /// (`R7-02b/par-fork-plan`, `design/05-05 §3.5(2)`).
    DagSchedule {
        /// Static work-quantum admission mode (`Always`, `Guarded`, `Inline`).
        fork_mode: ForkMode,
        /// Slice of coarsened chunk [`RegionId`]s (`len >= 2`) in `region_pool`.
        chunks: IdSpan,
        /// Index into [`crate::ZirModule::dag_schedules`].
        schedule_idx: u32,
    },
    /// Structured tail-controlled loop owning `body` (`RegionKind::ThetaBody`).
    Theta {
        /// Loop body region whose results are `(continue_pred, next_carried...)`.
        body: RegionId,
    },
    /// Failure-atom handler (`body else #atom -> handler | _ -> default`).
    ElseHandle {
        /// Guarded body region (`RegionKind::ElseBody`).
        body: RegionId,
        /// Slice of [`ElseArm`]s in [`crate::ZirModule::else_arm_pool`].
        arms: IdSpan,
        /// Optional fallback handler region (`RegionKind::ElseHandler`).
        default_arm: Option<RegionId>,
    },
    /// Ordered effectful call on a named port.
    PortCall {
        /// Interned port name.
        port: SymId,
        /// Port operation kind (`Read`, `Push`, `Sync`).
        op: PortOp,
    },
    /// Explicit parameter load referencing `enclosing_region.params[index]`.
    LoadParam {
        /// Zero-based parameter slot in the enclosing region.
        index: u32,
    },
    /// Explicit region return node forwarding region results.
    Return,
}
