//! Named mode tags for [`crate::PrimOp::CollPartWin`] (`design/03-03 §3.4.1`, Wave Q3).
//!
//! Shared across `zed-check`, `zed-kernel`, and `zed-codegen` so all four
//! execution tiers dispatch identical operation codes without magic numbers.

#![forbid(unsafe_code)]

/// `m.collect { Pat -> expr }` / `m.whereMap(f)` (1-arg): `[mode, recv, f, skip_atom]`.
pub const WHERE_MAP_1: i64 = 1;
/// `m.whereMap((k, v) -> ...)` (2-arg): `[mode, recv, f, skip_atom]`.
pub const WHERE_MAP_2: i64 = 2;
/// `m.partition(p)` (1-arg): `[mode, recv, p] -> (Coll, Coll)`.
pub const PARTITION_1: i64 = 3;
/// `m.partition((k, v) -> ...)` (2-arg): `[mode, recv, p] -> (Coll, Coll)`.
pub const PARTITION_2: i64 = 4;
/// `m.partitionMap(f)` (1-arg): `[mode, recv, f, tag0, field0, ...] -> Record`.
pub const PARTITION_MAP_1: i64 = 5;
/// `m.partitionMap((k, v) -> ...)` (2-arg): `[mode, recv, f, tag0, field0, ...] -> Record`.
pub const PARTITION_MAP_2: i64 = 6;
/// `xs.takeWhile(p)` (1-arg): `[mode, recv, p]`.
pub const TAKE_WHILE_1: i64 = 7;
/// `xs.takeWhile((i, v) -> ...)` (2-arg): `[mode, recv, p]`.
pub const TAKE_WHILE_2: i64 = 8;
/// `xs.dropWhile(p)` (1-arg): `[mode, recv, p]`.
pub const DROP_WHILE_1: i64 = 9;
/// `xs.dropWhile((i, v) -> ...)` (2-arg): `[mode, recv, p]`.
pub const DROP_WHILE_2: i64 = 10;
/// `xs.span(p)` (1-arg): `[mode, recv, p] -> (prefix, rest)`.
pub const SPAN_1: i64 = 11;
/// `xs.span((i, v) -> ...)` (2-arg): `[mode, recv, p] -> (prefix, rest)`.
pub const SPAN_2: i64 = 12;
/// `xs.splitWhen(p)` (1-arg): `[mode, recv, p] -> [[T]] | [Bytes]`.
pub const SPLIT_WHEN_1: i64 = 13;
/// `xs.splitWhen((i, v) -> ...)` (2-arg): `[mode, recv, p] -> [[T]] | [Bytes]`.
pub const SPLIT_WHEN_2: i64 = 14;
/// `xs.splitBy(sep)` (element separator): `[mode, recv, sep] -> [[T]] | [Bytes]`.
pub const SPLIT_BY_ELEM: i64 = 15;
/// `xs.splitBy(sep_seq)` (subsequence separator, `O(n + m)` KMP): `[mode, recv, sep]`.
pub const SPLIT_BY_SUBSEQ: i64 = 16;
/// `xs.startsWith(pre)` (`[T]`, `Bytes`, `Utf8String`): `[mode, recv, pre] -> bool`.
pub const STARTS_WITH: i64 = 17;
/// `xs.endsWith(suf)` (`[T]`, `Bytes`, `Utf8String`): `[mode, recv, suf] -> bool`.
pub const ENDS_WITH: i64 = 18;
/// `xs.containsSubseq(sub)` (`[T]`, `Bytes`, `Utf8String`, `O(n + m)` KMP): `[mode, recv, sub] -> bool`.
pub const CONTAINS_SUBSEQ: i64 = 19;
/// `xs.indexOfSubseq(sub)` (`[T]`, `Bytes`, `Utf8String`, `O(n + m)` KMP): `[mode, recv, sub] -> int | #none`.
pub const INDEX_OF_SUBSEQ: i64 = 20;
/// `xs.isSorted` (`[T]`, `Bytes`, `Range`): `[mode, recv] -> bool`.
pub const IS_SORTED: i64 = 21;
/// `xs.isSortedBy(f)` (1-arg): `[mode, recv, f] -> bool`.
pub const IS_SORTED_BY_1: i64 = 22;
/// `xs.isSortedBy((i, v) -> ...)` (2-arg): `[mode, recv, f] -> bool`.
pub const IS_SORTED_BY_2: i64 = 23;
/// `xs.windows(w)`: `[mode, recv, w] -> [[T]] | [Bytes]`.
pub const WINDOWS: i64 = 24;
/// `xs.chunks(k)`: `[mode, recv, k] -> [[T]] | [Bytes]`.
pub const CHUNKS: i64 = 25;
/// `xs.chunksExact(k)`: `[mode, recv, k] -> ([[T]], [T]) | ([Bytes], Bytes)`.
pub const CHUNKS_EXACT: i64 = 26;
/// `xs.pairs`: `[mode, recv] -> [(T, T)]`.
pub const PAIRS: i64 = 27;
/// `xs.distinct`: `[mode, recv] -> [T] | Bytes`.
pub const DISTINCT: i64 = 28;
/// `xs.distinctBy(f)` (1-arg): `[mode, recv, f] -> [T]`.
pub const DISTINCT_BY_1: i64 = 29;
/// `xs.distinctBy((i, v) -> ...)` (2-arg): `[mode, recv, f] -> [T]`.
pub const DISTINCT_BY_2: i64 = 30;
/// `xs.dedup`: `[mode, recv] -> [T] | Bytes` (`O(n)` time, `O(1)` aux space).
pub const DEDUP: i64 = 31;
/// `xs.dedupBy(eq)`: `[mode, recv, eq] -> [T]` (`O(n)` time, `O(1)` aux space).
pub const DEDUP_BY: i64 = 32;
/// `m.frequencies`: `[mode, recv] -> V ->? int[1..]`.
pub const FREQUENCIES: i64 = 33;
/// `m.countsBy(f)` (1-arg): `[mode, recv, f] -> K' ->? int[1..]`.
pub const COUNTS_BY_1: i64 = 34;
/// `m.countsBy((k, v) -> ...)` (2-arg): `[mode, recv, f] -> K' ->? int[1..]`.
pub const COUNTS_BY_2: i64 = 35;
