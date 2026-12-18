# §9.2 Core Minimization Phase 2 — Derived Collection, Numeric, and String `PrimOp` Desugaring

## 1. Purpose & Architectural Position

Phase 2 of **§9.2 Core Minimization** (`docs/CORE_MINIMIZATION_STDLIB_PUSHDOWN.md`) reduces the active ZIR `PrimOp` surface seen by downstream optimization, RC planning, and Cranelift/native codegen without breaking binary compatibility or altering `@cryptosafe` constant-time guarantees.

The new pass `zed_opt::primop_desugar_p2` (`crates/zed-opt/src/primop_desugar_p2.rs` and `crates/zed-opt/src/primop_desugar_p2/rules.rs`) runs in `O(|V| + |E|)` time directly inside `crates/zed-driver/src/middle_end/guard.rs` (`run_wave_o8_and_loop_nest_passes`), immediately after `zed_opt::run_wave_o8_passes` (which refines `EdgeFact` integer intervals in `Gamma` branches and hoists loop-invariant expressions) and immediately before `zed_opt::cse_record_len_validated` (which eliminates redundant `ArrayLen`/`StrLen`/`BytesLen` projections and hoists invariant loads out of `Theta` loops).

## 2. Survey of `PrimOp` Variants (`crates/zed-zir/src/ir_ops.rs`)

An exhaustive survey of `crates/zed-zir/src/ir_ops.rs` shows:

- **`Min`, `Max`, `Clamp`**: Already absent from `PrimOp`; they live in the Zed prelude/stdlib and lower to comparisons and `Gamma` branches before ZIR.
- **Irreducible Core Primitives**: Arithmetic (`Add`, `Sub`, `Mul`, `Div`, `Mod`, `Neg`), canonical comparisons (`Lt`, `Le`, `Eq`, `Ne`), boolean/bitwise core (`Not`, `And`, `Or`, `BitAnd`, `BitOr`, `BitXor`, `BitNot`, `Shl`, `Shr`), aggregate constructors/projections (`TupleMake/Get`, `RecordMake/Get/With`, `ArrayMake/Get/Set/Len/Push/Pop/Slice`, `BytesMake/Get/Len/Slice`, `StrByteLen/StrLen/StrCharAt/StrByteAt/StrSlice`, `Map*`, `Set*`, `Range*`), and domain-specialized kernels (`ParFold`, `SeqRangeSummary`, tensor/linalg/quant/AD ops).
- **Redundant Derived / Convenience `PrimOp` Patterns Targeted in Phase 2**:
  1. **Scalar / Numeric**: `Abs` on proven non-negative or non-positive `IntDomain` intervals, nested `Abs(Abs(x))` / `Abs(Neg(x))`, `Neg(Neg(x))`, small integer powers `Pow(x, 1)` and `Pow(x, 2)`, and identity casts `CastToInt(Int)`, `CastToF64(F64)`, `CastToStr(Str)`.
  2. **Comparisons**: Derived orderings `Gt(a, b) -> Lt(b, a)` and `Ge(a, b) -> Le(b, a)`, commutative normalization of `Eq`/`Ne` by `ValueId`, negated comparisons `Not(Eq) -> Ne`, `Not(Ne) -> Eq`, and total-order `Not(Lt) -> Le(b, a)` / `Not(Le) -> Lt(b, a)` (strictly guarded away from IEEE-754 floats), followed by single-pass intra-region canonical comparison CSE.
  3. **Boolean / Bitwise**: `Xor(Bool, Bool)` desugaring to `Ne` (and identity/complement folding against `true`/`false`), involutions `Not(Not(x))` and `BitNot(BitNot(x))`, boolean identities `And(x, true)` / `Or(x, false)`, and bitwise self-identities `BitAnd(x, x) -> x`, `BitOr(x, x) -> x`, `BitXor(x, x) -> 0`.
  4. **Collection / String**: Zero-allocation `BytesLen(StrBytes(s)) -> StrByteLen(s)` (eliminating `Bytes` materialization on hot loops), compile-time literal length folding for `BytesLen(BytesMake)`, `ArrayLen(ArrayMake)`, `StrByteLen(Const(Str))`, `StrLen(Const(Str))`, 0- and 1-element `StrJoin(ArrayMake, sep)`, empty-operand `ArrayConcat`/`BytesConcat` identities, and constant `RangeLen(RangeMake { inclusive })`.

## 3. Rewrite Catalog & Soundness Preconditions

| Category | Pattern | Rewritten Form | Mandatory Soundness Guard |
| :--- | :--- | :--- | :--- |
| Scalar | `Abs(x)` where `x.lo >= 0` | `x` | `ZirType::Int`, `EdgeFact.domain.interval.lo >= 0` |
| Scalar | `Abs(x)` where `x.hi <= 0` | `Neg(x)` | `ZirType::Int`, `EdgeFact.domain.interval.hi <= 0` |
| Scalar | `Abs(Abs(x))` / `Abs(Neg(x))` | `Abs(x)` | Same region, `Int \| F64 \| F32`, pure |
| Scalar | `Neg(Neg(x))` | `x` | Same region, `Int \| F64 \| F32`, pure |
| Scalar | `Pow(x, 1)` / `Pow(x, 2)` | `x` / `Mul(x, x)` | `ZirType::Int`, same-region constant exponent |
| Scalar | `CastTo{Int,F64,Str}(x)` | `x` | Input already has exact target `ZirType` |
| Comparison | `Gt(a, b)` / `Ge(a, b)` | `Lt(b, a)` / `Le(b, a)` | Pure non-state output |
| Comparison | `Eq(a, b)` / `Ne(a, b)` (`a > b`) | `Eq(b, a)` / `Ne(b, a)` | Pure non-state operands & output |
| Comparison | `Not(Eq(a, b))` / `Not(Ne(a, b))` | `Ne(a, b)` / `Eq(a, b)` | Same region, pure |
| Comparison | `Not(Lt(a, b))` / `Not(Le(a, b))` | `Le(b, a)` / `Lt(b, a)` | `Int \| Bool \| Str` ONLY (never `F32`/`F64` due to `NaN`) |
| Comparison CSE | Duplicate `(op, lhs, rhs)` in region | Earlier `ValueId` | Pure `Bool`, `op in {Lt, Le, Eq, Ne}` |
| Bool / Bitwise | `Not(Not(x))` / `BitNot(BitNot(x))` | `x` | Same region, `Bool` / `Int` |
| Bool / Bitwise | `And(x, true)` / `Or(x, false)` | `x` | Same-region `ConstVal::Bool` |
| Bool / Bitwise | `Xor(a, false\|true\|b)` | `a` / `Not(a)` / `Ne(a, b)` | `ZirType::Bool` |
| Bool / Bitwise | `BitAnd/BitOr/BitXor(x, x)` | `x` / `x` / `0` | `ZirType::Int`, identical `ValueId` |
| Coll / String | `BytesLen(StrBytes(s))` | `StrByteLen(s)` | Same region, `s: Str` |
| Coll / String | `BytesLen(BytesMake)` / `ArrayLen(ArrayMake)` | `Const(Int(len))` | All element inputs pure non-state |
| Coll / String | `StrByteLen(Const)` / `StrLen(Const)` | `Const(Int(len))` | Exact UTF-8 byte vs Unicode scalar count |
| Coll / String | `StrJoin(ArrayMake([] \| [s]), _)` | `""` / `s` | Same region, `Str` element |
| Coll / String | `ArrayConcat` / `BytesConcat` with empty | Other operand | Same-region empty `ArrayMake`/`BytesMake` |
| Coll / String | `RangeLen(RangeMake(lo, hi))` | `Const(Int(max(0, span)))` | Same-region `ConstVal::Int` bounds |

### Non-Negotiable Safety Invariants

1. **`@cryptosafe` & `full_scan` Isolation**: Regions inside `@cryptosafe` functions or `ParBool { full_scan: true }` are skipped untouched (`cryptosafe_skipped` incremented) to preserve constant-time instruction schedules.
2. **RVSDG Lexical Scope**: Producer lookups (`def_prim`, `def_const`) require `vdef.region == rid` so values are never forwarded across region boundaries.
3. **IEEE-754 `NaN` Preservation**: `Not(Lt(f64, f64))` and `Not(Le(f64, f64))` are explicitly excluded because `!(NaN < 1.0)` is `true` while `1.0 <= NaN` is `false`.
4. **Effect Preservation**: Nodes with non-`Purity::Pure` or `ZirType::State(_)` facts are never rewritten.

## 4. Pipeline Interaction & Complexity

- **Algorithmic Complexity**: Single iterative region preorder traversal (`compute_region_preorder_and_crypto`), local Kahn topological sort per region (`O(|V_r| + |E_r|)`), `O(1)` per-node classification, and single-pass intra-region `seen_cmp` table. Total complexity is strictly `O(|V| + |E|)` with zero recursion.
- **Downstream Synergy**: Desugaring `BytesLen(StrBytes(s)) -> StrByteLen(s)` directly exposes `StrByteLen` to `cse_record_len` and `theta_licm`, turning an allocating per-iteration `Bytes` conversion into a hoisted `O(1)` length read (`BytesExpectation::ExpectZero`).

## 5. Verification Summary

- **Unit Tests**: `crates/zed-opt/src/primop_desugar_p2/tests.rs` exercises every scalar, comparison, boolean/bitwise, collection/string, CSE, IEEE-754 `NaN`, `@cryptosafe`, and effectful guard.
- **Integration, 4-Way Parity, ELF Audit & Core-0 PMU Suite**: `crates/zed-driver/tests/perf_primop_desugar_p2_pmu.rs` verifies residual ZIR desugaring/CSE, `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF (< 1 MB, 0 compiler symbols, live_objects() == 0)`, Core-0 PMU `1x -> 8x` scaling (`ExpectZero`), Off-vs-Release instruction reduction (`<= 1.02x` cap), and all 3 fail-closed negative controls (`neg_quad`, `neg_alloc`, `neg_sub`).
