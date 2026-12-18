# §9.2 Core `PrimOp` Minimization Audit & Phase-1 `S0` Desugaring Plan

> **Scope:** Exhaustive audit of all **129 `PrimOp` variants** in `crates/zed-zir/src/ir_ops.rs` (`ZedPL/zedc` `origin/main` `7d782618b`), classifying every variant into **Irreducible Core `S0` (`56` ops)** vs **Derived / Pushdown-Eligible (`73` ops)**, and defining the phased desugaring & zero-overhead specialization roadmap powered by `S0` PE (`mix`) + `UMP-1..UMP-8`.

## 1. Executive Summary

| Classification | Count | Share | Architectural Role |
| --- | ---: | ---: | --- |
| **Irreducible Core `S0`** | **56** | **43.4%** | Axiomatic scalar, bitwise, conversion, aggregate/atom, raw linear array/byte slab, raw UTF-8 storage, TRMC hole, and target-intrinsic hooks retained in `zedc`. |
| **Derived / Pushdown-Eligible** | **73** | **56.6%** | High-level collections, strings, ranges, sequences, joins, codecs, DBSP, keypaths, grammars, and store ops expressible in pure Zed (`zed/prelude/` + `ZedPL/libzed`) and specialized to zero overhead by `S0` PE + UMP. |
| **Total Audited (`ir_ops.rs`)** | **129** | **100.0%** | Complete 1-to-1 coverage of `enum PrimOp` in `crates/zed-zir/src/ir_ops.rs`. |

**Phase-1 Deliverable (`crates/zed-opt/src/primop_canon.rs`):** A strictly `O(|V| + |E|)`, `#![forbid(unsafe_code)]` canonical algebraic `PrimOp` simplification pass wired into the `Release` middle-end pipeline, normalizing algebraic identities (`x + 0`, `x * 1`, `x * 0`, `x - x`, `x & 0`, `x | 0`, `!!b`, `neg(neg(x))`, reflexive comparisons, idempotent `Gamma` `min(x, x)`/`max(x, x)`, `str ++ ""`, `arr ++ []`, `bytes ++ b""`, UAX #15 idempotence, identity casts) while strictly respecting `@cryptosafe`, IEEE 754 `f64`/`f32` `-0.0`/NaN rules, and Perceus RC balance.

## 2. Exhaustive 129-Variant `PrimOp` Classification (`crates/zed-zir/src/ir_ops.rs`)

### 2.1 Irreducible Core `S0` (`56` Variants)

| # | Category | `PrimOp` Variants | Count | Irreducibility Justification |
| ---: | --- | --- | ---: | --- |
| 1 | **Scalar Arithmetic** | `Add`, `Sub`, `Mul`, `Div`, `Mod`, `Neg`, `Abs`, `Pow` | 8 | Hardware ALU / arbitrary-precision exact `int`/`rat`/IEEE 754 primitives (`Add` on `Str` desugars to byte-slab concat in Phase 3). |
| 2 | **Comparisons & Logic** | `Eq`, `Ne`, `Lt`, `Le`, `Gt`, `Ge`, `And`, `Or`, `Not`, `Xor` | 10 | Core total/IEEE order predicates and branch-free boolean primitives (`@cryptosafe` masking). |
| 3 | **Bitwise & Shifts** | `BitAnd`, `BitOr`, `BitXor`, `BitNot`, `Shl`, `Shr` | 6 | Machine-word bitwise ops directly lowered to native ISA & `bv_peephole` Lean-verified rewrites. |
| 4 | **Scalar & Float Casts** | `CastToInt`, `CastToF64`, `CastToF32`, `CastFloatFormat`, `CastToStr`, `CastF32ToStr` | 6 | Single-rounded IEEE 754 + 15-format GPU/CPU float conversions and canonical decimal formatting. |
| 5 | **Aggregates & Atoms** | `TupleMake`, `TupleGet`, `RecordMake`, `RecordGet`, `RecordWith`, `AtomWrap`, `AtomTag`, `AtomPayload`, `AtomIs`, `IsAnyAtom` | 10 | Structural product/sum value constructors, projections, and failure-as-data tag inspection. |
| 6 | **Raw Flat Array & Byte Slabs** | `ArrayMake`, `ArrayGet`, `ArrayLen`, `ArrayPush`, `ArrayPop`, `ArraySet`, `BytesMake`, `BytesLen`, `BytesGet` | 9 | Minimal unboxed flat-slab / `SmallBytes` storage substrate beneath all Tier-2 stdlib containers. |
| 7 | **Raw UTF-8 & Low-Level Hooks** | `StrByteLen`, `StrByteAt`, `StrBytes`, `StrFromBytes`, `BoxAllocZeroed`, `WriteHoleSlot`, `TargetHasIntrinsic` | 7 | Raw UTF-8 byte boundary, Value-Hole TRMC allocation/fill (`RC=1` linear loops), and CPU/GPU ISA feature query. |

*(Post-pushdown Wave M6 may optionally fold `ArrayPop` and `StrBytes`/`StrFromBytes` into pure-Zed flat-slab views, converging toward `~52–53` ops.)*

### 2.2 Derived / Pushdown-Eligible (`73` Variants)

| # | Subsystem | `PrimOp` Variants | Count | Target Pure-Zed Module | Zero-Overhead `S0` + UMP Specialization Path |
| ---: | --- | --- | ---: | --- | --- |
| 1 | **Array & Bytes Slicing/Concat** | `ArraySlice`, `ArrayConcat`, `BytesSlice`, `BytesConcat` | 4 | `zed/prelude/collections.zed`, `zed/prelude/bytes.zed` | `UMP-1B` `rc == 1` in-place append + `cross_fn_fuse` deforestation (`0 B` intermediate heap). |
| 2 | **Maps & BiMaps** | `MapMake`, `MapGet`, `MapSet`, `MapRemove`, `MapLen`, `MapContains`, `MapKeys`, `MapValues`, `MapInverse`, `MapImage` | 10 | `zed/prelude/map.zed`, `zed/prelude/bimap.zed` | `S0` `.rodata` constant-map folding + UMP Laws M1–M3 (`sm_fuse`) + `UMP-1B` unique-RC mutation. |
| 3 | **Sets** | `SetMake`, `SetInsert`, `SetRemove`, `SetContains`, `SetLen`, `SetUnion`, `SetInter`, `SetDiff` | 8 | `zed/prelude/set.zed` | `S0` constant-set bitmask/LUT folding + UMP Laws M1–M3 set-algebra fusion. |
| 4 | **Ranges** | `RangeMake`, `RangeMakeOpen`, `RangeLen`, `RangeGet`, `RangeContains`, `RangeSlice` | 6 | `zed/prelude/range.zed` | `UMP-3A` record SROA scalarizes `{ lo, hi, inclusive }` into registers; `0 B` heap. |
| 5 | **Relational & Combinators** | `Reindex`, `Group`, `Discard`, `Classes`, `CollPartWin`, `CollPatch` | 6 | `zed/prelude/coll_search.zed`, `zed/prelude/collections.zed` | `cross_fn_fuse` + UMP Laws M4–M5 fuse filter/map/partition/window into single `Theta` loops. |
| 6 | **Ordered Sequences & Scans** | `SeqMake`, `SeqConcat`, `SeqSlice`, `SeqSliceByKey`, `SeqSort`, `SeqChunkBy`, `SeqRangeSummary`, `SeqOrderedValues`, `PrefixScan` | 9 | `zed/prelude/seq.zed`, `libzed/src/collections/` | `S0` monoid specialization + `UMP-1B` tree reuse + cost-gated `ParFork`. |
| 7 | **Joins & Parallel Fold** | `Join3`, `JoinDiff`, `JoinNWay`, `ParFold` | 4 | `zed/prelude/join.zed`, `zed/prelude/fold.zed` | `S0` join-mode specialization + `fold_plan_lower` canonical-tree `ParFork`. |
| 8 | **High-Level UTF-8 & UAX #15** | `StrFromCodepoint`, `StrCharAt`, `StrSlice`, `StrLen`, `StrCodepoints`, `StrSplit`, `StrJoin`, `StrLower`, `StrUpper`, `StrTrim`, `StrNfc`, `StrNfd`, `StrNfkc`, `StrNfkd` | 14 | `zed/prelude/text.zed`, `libzed/src/text/` | `SmallBytes` inline packing + `S0` `.rodata` Unicode tables + ASCII fast-path `byte_len == len` elision. |
| 9 | **Codecs, DBSP, Keypaths, Grammars, Staging & Store** | `CodecApply`, `DbspApply`, `KeypathShow`, `KeypathOrigin`, `KeypathOriginShow`, `KeypathShard`, `KeypathEntries`, `RtCompile`, `GrammarParse`, `GrammarSerialize`, `GrammarParseRecover`, `StoreOp` | 12 | `zed/prelude/{codec,dbsp}.zed`, `libzed/src/{codec,dataframe,store}/` | Futamura 1st-projection `mix(parse, SCHEMA)` + UMP Law M6 (`codec_fuse`) + `stream_fuse`. |

## 3. Phased `S0` Desugaring & Minimization Roadmap

### Phase 1 (Landed Now): Canonical `PrimOp` Simplification (`crates/zed-opt/src/primop_canon.rs`)
- Strictly `O(|V| + |E|)` single-pass forward algebraic canonicalization wired into `Release` (`crates/zed-driver/src/middle_end/guard.rs`).
- Eliminates redundant derived & scalar operations before downstream fusion/SROA/codegen:
  - **Exact `int` arithmetic:** `x + 0 -> x`, `0 + x -> x`, `x - 0 -> x`, `x - x -> 0`, `x * 1 -> x`, `1 * x -> x`, `x * 0 -> 0`, `0 * x -> 0`, `x / 1 -> x`.
  - **Float-safe unary involutions/idempotence:** `neg(neg(x)) -> x` (`Int`, `F64`, `F32`), `abs(abs(x)) -> abs(x)`.
  - **Bitwise (`int`):** `x & 0 -> 0`, `x & x -> x`, `x | 0 -> x`, `x | x -> x`, `x ^ 0 -> x`, `x ^ x -> 0`, `~(~x) -> x`, `x << 0 -> x`, `x >> 0 -> x`.
  - **Boolean (`bool`):** `!!b -> b`, `b && true -> b`, `b && false -> false`, `b && b -> b`, `b || false -> b`, `b || true -> true`, `b || b -> b`, `b xor false -> b`, `b xor b -> false`.
  - **Non-float reflexive comparisons:** `x == x`, `x <= x`, `x >= x -> true`; `x != x`, `x < x`, `x > x -> false` (guarded against `F64`/`F32` to preserve IEEE 754 `NaN != NaN`).
  - **Self-idempotent `Gamma` (`min(x, x)` / `max(x, x)`):** pure 2-branch `Gamma` returning the same captured parameter slot in both arms simplifies directly to the outer argument.
  - **Collection / String / Normalization / Cast identities:** `str + "" -> str`, `"" + str -> str`, `arr ++ [] -> arr`, `[] ++ arr -> arr`, `bs ++ b"" -> bs`, `b"" ++ bs -> bs`, `StrNfc(StrNfc(s)) -> StrNfc(s)` (and `Nfd`/`Nfkc`/`Nfkd`), identity `CastToInt`/`CastToF64`/`CastToF32`/`CastToStr`.
- **Soundness invariants:**
  1. **Zero `@cryptosafe` mutation:** Regions inside `@cryptosafe` functions or `ParBool { full_scan: true }` are skipped unconditionally (`cryptosafe_skipped` counter).
  2. **Strict IEEE 754 compliance:** Never folds `f64`/`f32` `x + 0.0`, `x * 0.0`, `x - x`, or `x == x` (`-0.0`, `NaN`, `±inf` preserved bit-identically).
  3. **Perceus RC balance:** Only pure nodes are eliminated; `Release` triggers `reemit_ddg_and_replan_rc` whenever `changed() == true`.

### Phase 2: Prelude Pushdown of Stateless Derived Ops (`18` Ops)
- Desugar `Range*` (`6`), `ArraySlice`/`ArrayConcat`/`BytesSlice`/`BytesConcat` (`4`), `CollPartWin`/`Discard`/`Reindex`/`Group` (`4`), and `StrFromCodepoint`/`StrCharAt`/`StrSlice`/`StrLen` (`4`) into precompiled `.zedi`-cached `zed/prelude/` modules.
- Gate: 4-way parity (`kernel == pre-PE JIT == post-PE JIT == stripped AOT ELF < 1 MB`), `0 B` heap regression via `UMP-3A` + `cross_fn_fuse`, and `SpecFanoutGate` clone budget (`MAX_LOW_YIELD_CLONES = 2`).

### Phase 3: Persistent Containers & High-Level Unicode (`38` Ops)
- Push `Map*`/`Set*`/`BiMap` (`18`), `Seq*`/`PrefixScan` (`9`), `Join*`/`ParFold` (`4`), and remaining `Str*` (`10` incl. UAX #15 + `StrSplit`/`StrJoin`/`StrLower`/`StrUpper`/`StrTrim`) into `zed/prelude/` + `libzed/src/`.
- Gate: UMP Laws M1–M5 active on pure-Zed bodies, `ZED_RT_ASSERT_UNIQUE=1` zero leaks, Core-0 PMU `<= 9.0x` `1x -> 8x` scaling.

### Phase 4: Codecs, Grammars, DBSP, Keypaths & Store (`17` Ops)
- Replace `CodecApply`, `Grammar*`, `DbspApply`, `Keypath*`, `StoreOp`, `Classes`, `CollPatch`, and `RtCompile` C-ABI shims with pure-Zed `S0` Futamura-projected stdlib modules (`zed/prelude/{codec,dbsp}.zed`, `libzed/src/`).
- Gate: `< 1 MB` stripped ELF across all 7 targets, `<= 1.05x` compile-time latency via `.zedi` interface cutoff, and full Lean 4 theorem preservation.
