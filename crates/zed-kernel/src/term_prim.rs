//! Core primitive operator enum ([`Prim`]) and host evaluator hooks for the reference kernel.

use std::any::Any;

use crate::error::BuiltinAtoms;
use crate::value::Value;

/// Function signature for a host-supplied compiled `ZUG1` user-grammar evaluator.
pub type GrammarEvalFn = fn(u8, &[u8], u32, Vec<Value>, BuiltinAtoms) -> Value;

/// Host-supplied pure implementation of a compiled `ZUG1` user-grammar operation
/// (`op`: `0` = parse, `1` = serialize, `2` = parse_recover).
#[derive(Clone, Copy)]
pub struct GrammarEvaluator(pub GrammarEvalFn);

impl std::fmt::Debug for GrammarEvaluator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("GrammarEvaluator(..)")
    }
}

/// Opaque per-session host state slot used by [`StoreEvaluator`].
pub type StoreStateSlot = Option<Box<dyn Any>>;

/// Function signature for a host-supplied persistent store evaluator.
pub type StoreEvalFn = fn(
    &mut StoreStateSlot,
    u8,
    &[u8],
    Vec<Value>,
    BuiltinAtoms,
    Option<&zed_intern::Interner>,
) -> Value;

/// Host-supplied per-session implementation of persistent WAL/snapshot store
/// operations (`R7-03b/persist-store`), storing session-scoped state in `state`.
#[derive(Clone, Copy)]
pub struct StoreEvaluator(pub StoreEvalFn);

impl std::fmt::Debug for StoreEvaluator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("StoreEvaluator(..)")
    }
}

/// Core primitive operations in the kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Prim {
    /// Exact integer, rational, or IEEE `f64` addition.
    Add,
    /// Exact integer, rational, or IEEE `f64` subtraction.
    Sub,
    /// Exact integer, rational, or IEEE `f64` multiplication.
    Mul,
    /// Floor integer division (returns `#divByZero` atom on 0).
    Div,
    /// Positive-modulus Euclidean remainder (returns `#divByZero` on <= 0).
    Mod,
    /// Exact rational or IEEE `f64` division.
    FDiv,
    /// Numeric negation `-a`.
    Neg,
    /// Absolute value `abs(a)`.
    Abs,
    /// Exponentiation `a ^ b` (exact for `Int`, accurate for `F64 ^ Int`).
    Pow,
    /// Surface equality `==` (IEEE float equality; compares atoms as data).
    Eq,
    /// Surface inequality `!=`.
    Ne,
    /// Surface less-than `<`.
    Lt,
    /// Surface less-than-or-equal `<=`.
    Le,
    /// Surface greater-than `>`.
    Gt,
    /// Surface greater-than-or-equal `>=`.
    Ge,
    /// IEEE 754-2019 `minimum` on numbers and numeric tuples.
    Min,
    /// IEEE 754-2019 `maximum` on numbers and numeric tuples.
    Max,
    /// Boolean negation `!a`.
    Not,
    /// Strict kernel boolean conjunction (evaluates both operands).
    And,
    /// Strict kernel boolean disjunction (evaluates both operands).
    Or,
    /// Bitwise AND on unbounded integers (two's complement).
    BitAnd,
    /// Bitwise OR on unbounded integers.
    BitOr,
    /// Bitwise XOR on unbounded integers.
    BitXor,
    /// Bitwise NOT on unbounded integers (`-x - 1`).
    BitNot,
    /// String concatenation `a ++ b`.
    Concat,
    /// String code-point length.
    StrLen,
    /// Single-codepoint UTF-8 string construction `from_codepoint(cp)`.
    StrFromCodepoint,
    /// Codepoint indexing `s.char_at(i) -> Utf8String | #outOfBounds`.
    StrCharAt,
    /// Codepoint-indexed clamped string slice `s.slice(start, end) -> Utf8String`.
    StrSlice,
    /// Raw UTF-8 byte indexing `s.byte_at(i) -> int[0..=255] | #outOfBounds`.
    StrByteAt,
    /// UTF-8 byte count `s.byte_len -> int[0..]`.
    StrByteLen,
    /// UTF-8 byte extraction `s.bytes() -> Bytes`.
    StrBytes,
    /// Strict UTF-8 validation `str_from_bytes(bs) -> Utf8String | #badEncoding`.
    StrFromBytes,
    /// Apply a signed codec layer instruction to a configured operand.
    CodecApply,
    /// Apply a DBSP Z-set/stream/window/delay/wave/nested-fix operator `(op, a, b, c)`.
    DbspApply,
    /// In-language runtime specialization `compile(target, static_args...)`.
    RtCompile,
    /// Parse text/bytes with compiled `ZUG1` user grammar.
    GrammarParse,
    /// Serialize value with compiled `ZUG1` user grammar.
    GrammarSerialize,
    /// Parse delimited text records with linear error recovery.
    GrammarParseRecover,
    /// Dispatch a persistent WAL/snapshot store operation.
    StoreOp,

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
    /// Single-pass string join `(arr: [Utf8String], sep: Utf8String) -> Utf8String`.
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
    /// Family lookup `f[k]` (`#outOfBounds` on interval domains, `#notFound` otherwise).
    At,
    /// Family membership test `k in f`.
    ContainsKey,
    /// Family cardinality `f.count`.
    Count,
    /// Disjoint keypath union `a ⊎ b`.
    Union,
    /// First value of a family in key order, or `#none`.
    First,
    /// Last value of a family in key order, or `#none`.
    Last,
    /// Lazy prefix `f.take(n)` of the first `n` entries in key order.
    Take,
    /// Lazy suffix `f.drop(n)` skipping the first `n` entries in key order.
    Drop,
    /// Lazy rank slice `f.slice(lo, hi)` keeping ranks in `lo ..< hi`.
    Slice,
    /// Short-circuiting search `f.find(pred)` in key order, or `#none`.
    Find,
    /// Short-circuiting existential `f.any(pred)` in key order.
    Any,
    /// Short-circuiting universal `f.all(pred)` in key order.
    All,
    /// Bijective rank pass `f.orderedValues` onto `0 ..< n`.
    OrderedValues,
    /// Widen grouping `f.group(key_fn)` returning nested `K2 -> (K1 -> V)`.
    Group,
    /// Sum reduction over a family (uses canonical balanced tree for `f64`).
    Sum,
    /// Tuple component projection `t[i]`.
    TupleGet,
    /// Keypath component projection `p[i]` (returns `UnboundKey` if past end).
    PathGet,
    /// Keypath component count.
    PathLen,
    /// Atom tag test `x is #atom`.
    IsAtom,
    /// Refinement check `x.refine(pred)` (returns `x` if true, `#invalid` if false).
    Refine,
    /// Array element count `arr.len`.
    ArrayLen,
    /// Persistent array append `arr.push(elem)`.
    ArrayPush,
    /// Persistent array pop `arr.pop()` -> `(rest, elem) | #empty`.
    ArrayPop,
    /// Persistent array element update `arr.set(idx, val)` -> `arr | #outOfBounds`.
    ArraySet,
    /// Persistent array slice `arr.slice(start, end)`.
    ArraySlice,
    /// Persistent array concatenation `a ++ b`.
    ArrayConcat,
    /// Map literal construction `Map(k0, v0, ...)` from alternating key/value args.
    MapMake,
    /// Canonical keyed map/set lookup `m[k]` -> `val | #notFound`.
    MapGet,
    /// Persistent map insertion/update `m.set(key, val)`.
    MapSet,
    /// Persistent map deletion `m.remove(key)`.
    MapRemove,
    /// Persistent map key array extraction `m.keys` in canonical key order.
    MapKeys,
    /// Persistent map value array extraction `m.values` in canonical key order.
    MapValues,
    /// Set literal construction `Set(e0, e1, ...)` represented as self-map `e -> e`.
    SetMake,
    /// Persistent set insertion `s.insert(elem)`.
    SetInsert,
    /// Persistent set removal `s.remove(elem)`.
    SetRemove,
    /// Persistent set union `a.union(b)`.
    SetUnion,
    /// Persistent set intersection `a.inter(b)`.
    SetInter,
    /// Persistent set difference `a.diff(b)`.
    SetDiff,
    /// Byte-sequence construction `Bytes(b0, b1, ...)`.
    BytesMake,
    /// Byte-sequence length `bs.len`.
    BytesLen,
    /// Byte-sequence indexing `bs[idx]` -> `int[0..=255] | #outOfBounds`.
    BytesGet,
    /// Byte-sequence slice `bs.slice(start, end)`.
    BytesSlice,
    /// Byte-sequence concatenation `a ++ b`.
    BytesConcat,
    /// Range 0-based ordinal indexing `r[idx]` -> `elem | #outOfBounds`.
    RangeGet,
    /// Range integer membership test `k in r` / `r.contains(k)`.
    RangeContains,
    /// Range rank sub-slice `r.slice(start, end)`.
    RangeSlice,
    /// Map inversion `m.inverse` (`V ->? K | #collision`).
    MapInverse,
    /// Distinct value set extraction `m.image` (`Set(V)`).
    MapImage,
    /// Connected-component partitioning `classes(links)` (`ClassId ->? (NodeId ->? ())`).
    Classes(ClassesMode),
    /// Converts a positional array tuple `[e0, e1, ...]` into a `0..<n` family map.
    ArrayToFamily,
    /// Ordered persistent sequence construction `Seq(e0, e1, ...)`.
    SeqMake,
    /// Ordered sequence concatenation `a.concat(b)`.
    SeqConcat,
    /// Positional ordered sequence slice `(seq, lo, hi)` or `(seq, range, ())`.
    SeqSlice,
    /// Key-ordered range slice `(coll, flags, lo_or_range [, hi] [, key_fn])`.
    SeqSliceByKey,
    /// Order-aware stable sort / reverse `(coll, flags [, key_fn])`.
    SeqSort,
    /// Contiguous key-run grouping `seq.chunkBy(key_fn)` returning `[[T]]`.
    SeqChunkBy,
    /// Pattern collection, partitioning, prefix/suffix, windows & dedup (`§3.4.1`, Wave Q3).
    CollPartWin,
    /// Monoid range summary `seq.rangeSummary(lo, hi)`.
    SeqRangeSummary,
    /// Ordered value extraction `coll.orderedValues`.
    SeqOrderedValues,
    /// Prefix scan `(coll, flags, step_fn [, init])`.
    PrefixScan,
    /// Three-region binary relational join `(a, b, flags [, onL, onB, onR])`.
    Join3,
    /// Persistent structural diff `(old, new, mode)`.
    JoinDiff,
    /// N-way relational, interval overlap, or range-algebra join `(mode, a, b, ...)`.
    JoinNWay,
    /// Canonical `IntervalSet` construction (`empty`, `fromRange`, `[items]`).
    IntervalSetMake,
    /// Canonical `IntervalSet` disjoint interval count `K` (`O(1)`).
    IntervalSetCount,
    /// Static canonical interval-set membership test `(ZEDIS_bytes, scrutinee)`.
    TestIntervalSet,
    /// Runtime keypath diagnostic formatting `(target_val, step_kind, step_val, ...) -> Utf8String`.
    KeypathShow,
    /// Runtime opaque origin handle construction
    /// `(target_val, anchor, kind, step_kind, step_val, ...) -> Origin`.
    KeypathOrigin,
    /// Runtime opaque origin diagnostic string projection `(origin) -> Utf8String`.
    KeypathOriginShow,
    /// Deterministic BLAKE3 keypath prefix sharding `(kp, prefix_len, shard_count) -> int`.
    KeypathShard,
    /// Canonical sorted collection keypath enumeration `(coll) -> [Utf8String]`.
    KeypathEntries,
}

/// Static graph input encoding mode for [`Prim::Classes`].
///
/// Determined statically by `zed-check` so tuple-keyed link maps (e.g.
/// `Map(((1, 2), (3, 4)))`) are never ambiguously misclassified at runtime.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ClassesMode {
    /// Positional array of `(a, b)` node pairs (`[(T, T)]`).
    PairSeq,
    /// Self-map set of `(a, b)` node pairs (`Set((T, T))`).
    PairSet,
    /// Direct key-to-target link map (`Map(T, T)`).
    LinkMap,
    /// Adjacency map from node to set or array of neighbor nodes (`Map(T, Set(T) | [T])`).
    AdjMap,
}

/// Witness attached to a [`crate::Term::Reindex`] node.
///
/// The reference evaluator records the witness for inspection and law checks
/// but always verifies keypath injectivity dynamically on collision.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReindexWitness {
    /// Key map is the identity `(k, v) -> k` (pure value `map`).
    Identity,
    /// Injectivity is established by a written residue key.
    Residue,
    /// Injectivity is established by a named catalog witness.
    Catalog(zed_intern::SymId),
}

/// Selection mode for [`crate::Term::Discard`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DiscardMode {
    /// Single-level lazy filter (`where(p)`).
    Shallow,
    /// Multi-level top-down prefix-closed selector preserving emptied inner levels.
    TopDown,
}

/// Host-supplied pure implementation of a configured codec instruction.
pub type CodecEvaluator = fn(i64, i64, crate::Value, crate::BuiltinAtoms) -> crate::Value;
/// Host-supplied pure implementation of a DBSP stream/Z-set operation.
pub type DbspEvaluator =
    fn(i64, crate::Value, crate::Value, crate::Value, crate::BuiltinAtoms) -> crate::Value;

impl Prim {
    /// Returns `true` when this primitive is handled by `EvalSession::eval_coll_prim`.
    #[inline]
    #[must_use]
    pub(crate) const fn is_coll_prim(self) -> bool {
        matches!(
            self,
            Self::ArrayLen
                | Self::ArrayPush
                | Self::ArrayPop
                | Self::ArraySet
                | Self::ArraySlice
                | Self::ArrayConcat
                | Self::MapMake
                | Self::MapGet
                | Self::MapSet
                | Self::MapRemove
                | Self::MapKeys
                | Self::MapValues
                | Self::MapInverse
                | Self::MapImage
                | Self::Classes(_)
                | Self::ArrayToFamily
                | Self::SetMake
                | Self::SetInsert
                | Self::SetRemove
                | Self::SetUnion
                | Self::SetInter
                | Self::SetDiff
                | Self::BytesMake
                | Self::BytesLen
                | Self::BytesGet
                | Self::BytesSlice
                | Self::BytesConcat
                | Self::RangeGet
                | Self::RangeContains
                | Self::RangeSlice
                | Self::IntervalSetMake
                | Self::IntervalSetCount
                | Self::TestIntervalSet
                | Self::StrFromCodepoint
                | Self::StrCharAt
                | Self::StrSlice
                | Self::StrByteAt
                | Self::StrByteLen
                | Self::StrBytes
                | Self::CodecApply
                | Self::DbspApply
                | Self::RtCompile
                | Self::GrammarParse
                | Self::GrammarSerialize
                | Self::GrammarParseRecover
                | Self::StoreOp
                | Self::StrFromBytes
                | Self::CastToInt
                | Self::CastToF64
                | Self::CastToF32
                | Self::CastFloatFormat
                | Self::CastToStr
                | Self::CastF32ToStr
                | Self::StrCodepoints
                | Self::StrSplit
                | Self::StrJoin
                | Self::StrLower
                | Self::StrUpper
                | Self::StrTrim
                | Self::StrNfc
                | Self::StrNfd
                | Self::StrNfkc
                | Self::StrNfkd
                | Self::KeypathShow
                | Self::KeypathOrigin
                | Self::KeypathOriginShow
                | Self::KeypathShard
                | Self::KeypathEntries
        )
    }

    /// Returns `true` when this primitive is handled by `EvalSession::eval_r3_prim`.
    #[inline]
    #[must_use]
    pub(crate) const fn is_r3_prim(self) -> bool {
        matches!(
            self,
            Self::SeqMake
                | Self::SeqConcat
                | Self::SeqSlice
                | Self::SeqSliceByKey
                | Self::SeqSort
                | Self::SeqChunkBy
                | Self::CollPartWin
                | Self::SeqRangeSummary
                | Self::SeqOrderedValues
                | Self::PrefixScan
                | Self::Join3
                | Self::JoinDiff
                | Self::JoinNWay
        )
    }
}
