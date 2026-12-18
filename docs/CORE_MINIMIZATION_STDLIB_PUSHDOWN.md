# §9.2 Core Minimization & Standard-Library Pushdown via `S0` Partial Evaluation

> **Status:** Authoritative Post-Retirement Execution Blueprint (`docs/TODO.md` §9.2 — **FIRST priority immediately after Rust retirement**, strictly before §9.5 full-swarm speed/benchmark sprint and §§10–14).  
> **Baseline Audited:** `ZedPL/zedc` `origin/main` (`1cdf5bad5`) & `ZedPL/libzed` (`src/` 35 domains) · Lean 4 formal baseline: **`1,327` zero-trust theorems**, **`1,327` `#guard_msgs in #print axioms` guards**, **`1,358` definitions** (`lean --trust=0 -DwarningAsError=true`, `v4.36.0`).

---

## Executive Summary

During the pre-`v0.0.1` bring-up phase, `zedc` accumulated **129 `PrimOp` variants** (`crates/zed-zir/src/ir_ops.rs`) and **477 runtime files (`164,500` LOC)** in `crates/zed-rt/src/` (mirrored across `zed/selfhost/{rt,check,codegen}/`), including hardcoded implementations of persistent trees (`PAM`/`PMap`/`PVec`), `Rope`, `IntervalSet`, `BiMap`, collection combinators, `struct ... grammar` interpreters, JSON/CSV/TSV/archive codecs, DBSP/`ZSet` engines, and TLS/network wrappers.

Now that Zed's **Universal Partial Evaluator (`S0` PE / `mix`)**, **Unified Memory Plan (`UMP-1..UMP-8`)**, **Generalized Outcome-Disjoint Restitution (`OutcomeDisjointRestitution`)**, **Inter-Procedural & Loop-Carried SROA (`UMP-3A`)**, and **Cross-Function Multi-Carrier / Codec Deforestation (`cross_fn_fuse`, `carrier_fuse`, `codec_fuse`)** are formally verified and live, keeping high-level data structures and codecs hardcoded inside the compiler and C-ABI runtime violates Zed's core architectural thesis:

- **Target Reduction:** Shrink ZIR `PrimOp` from **`129` variants to `~52` irreducible axiomatic ops** (`-59.7%`) and push **`~46,500+` LOC** of non-axiomatic runtime, checker, and codegen logic out of the compiler core into pure-Zed `zed/prelude/` and `ZedPL/libzed` modules.
- **Zero Performance Penalty:** Pure-Zed library implementations specialize directly into call sites via `S0` PE (`mix` + `CanonicalSpecHash`), deforest intermediate containers via UMP Laws M1–M6 (`0 B` heap), and mutate unique buffers in place via `UMP-1B` (`rc == 1` elision) and `OutcomeDisjointRestitution` (`rc == 2 -> rc == 1`).
- **Zero Compile-Time or Binary-Size Regression:** Embedded prelude and `libzed` units sit behind precompiled α-content-addressed `.zedi` interface caches (`ZediDiskCache` / `$ZED_CACHE_DIR`) and `SpecFanoutGate` clone-profitability caps, preserving `< 1 MB` stripped standalone ELFs (`536 B` Tier-0 static-syscall fast path) and $`O(\text{edited\_units})`$ warm rebuilds.

---

## 1. Tier 1 — The Irreducible Axiomatic Core (`zedc` + Minimal Runtime)

Everything in Tier 1 is **mathematically or physically irreducible**: it defines Zed's acyclic value-dependency DAG, static verification soundness, Perceus ownership invariants, or direct hardware/OS execution boundaries. Tier 1 stays permanently inside pure-Zed `zedc` (`zed/selfhost/`, `zed/backend/`, `zed/rt/`).

### 1.1 Minimal Surface Syntax & Elaboration Core

- **Bindings & Blocks:** Default-local `DotAssign` blocks (Forms 1–4), immutable value bindings, structural record/tuple construction & projection, `local` unit-private declarations.
- **Control & Recursion:** `if`/`then`/`else`, exhaustive `match` with pattern guards, single-origin `loop`/`initial`/`while`/`until` (`acc` vs. `acc'`), monotone `fix`, and single-`else` multi-arm failure recovery (`expr else #a -> x, _ -> y`).
- **Types, Facets & Theories:** Set-theoretic semantic subtyping (`|`, `&`, `!`, `\`), bracket/predicate refinements (`int[0..<n]`, `where`), nominal `struct`, structural `interface` with `law`, unified `Facet(E, V)` (`@name` / `with` / `without`), metadata fact queries (`::`), and `K <-> V` surface syntax (elaborating to Tier 2 `prelude/bimap.zed` once pushed down).
- **Staging & Calculus:** Universal partial evaluation (`mix`, `S0` constant folding) and first-class automatic differentiation / symbolic calculus (`grad`, `jvp`, `vjp`, `hvp`, `derivative`, `::zir`).

### 1.2 Core RVSDG Node & Region Calculus (`crates/zed-zir/src/ir_ops.rs`, `ir.rs`)

ZIR's structured RVSDG graph retains all **13 `NodeKind` variants** (`crates/zed-zir/src/ir_ops.rs`, `497` LOC) and **9 `RegionKind` variants** (`crates/zed-zir/src/ir.rs`, `496` LOC):

| `NodeKind` (13) | `RegionKind` (9) | Why Irreducible |
| --- | --- | --- |
| `Const`, `LoadParam`, `Return` | `Function` | Value-graph boundary constants, formal parameters, and structured region exits. |
| `Prim` | — | Leaf application of the irreducible `~52` axiomatic `PrimOp` subset (Section 1.3). |
| `Lambda`, `Apply` (`Direct` / `Indirect`) | `Lambda` | Lexical closures, direct/indirect call edges, and `S0` specialization targets. |
| `Gamma` | `GammaBranch` | Structured acyclic branching enabling branch-local Perceus rollback & `GammaTupleSplitTree` SROA. |
| `Theta` | `ThetaBody` | Structured tail-controlled loop carrier enabling `UMP-3A` loop SROA, LICM, and Laws M1–M6 fusion. |
| `ElseHandle` | `ElseBody`, `ElseHandler` | Structured failure-as-data routing for `OutcomeDisjointRestitution` and exact error-order preservation. |
| `ParBool`, `ParFork`, `DagSchedule` | `ParBoolBranch`, `ParForkBranch`, `DagChunk` | Deterministic speculative short-circuiting (`&&&`/`\|\|\|`), work-stealing fork-join, and DAG chunking. |
| `PortCall` (`PortOp::{Read, Push, Sync}`) | — | Sole capability-gated boundary to external OS/I/O effects (`MainArgs`, `Files`, `Net`, `Clock`, `Process`). |

### 1.3 Irreducible Primitive Scalars & Axiomatic `PrimOp` Subset (`~52` of `129` Retained)

| Category | Retained `PrimOp` Variants (`crates/zed-zir/src/ir_ops.rs`) | Count |
| --- | --- | ---: |
| **Integer & Float Arithmetic** | `Add`, `Sub`, `Mul`, `Div`, `Mod`, `Neg`, `Abs`, `Pow` | 8 |
| **Comparisons & Logic** | `Eq`, `Ne`, `Lt`, `Le`, `Gt`, `Ge`, `And`, `Or`, `Not`, `Xor` | 10 |
| **Bitwise & Shifts** | `BitAnd`, `BitOr`, `BitXor`, `BitNot`, `Shl`, `Shr` | 6 |
| **Scalar & 15-Float Conversions** | `CastToInt`, `CastToF64`, `CastToF32`, `CastFloatFormat`, `CastToStr`, `CastF32ToStr` | 6 |
| **Aggregates & Atoms** | `TupleMake`, `TupleGet`, `RecordMake`, `RecordGet`, `RecordWith`, `AtomWrap`, `AtomTag`, `AtomPayload`, `AtomIs`, `IsAnyAtom` | 10 |
| **Raw Linear Array & Byte Slabs** | `ArrayMake`, `ArrayGet`, `ArrayLen`, `ArrayPush`, `ArrayPop`, `ArraySet`, `BytesMake`, `BytesLen`, `BytesGet` | 9 |
| **Raw UTF-8 Storage & Low-Level Hooks** | `StrByteLen`, `StrByteAt`, `StrBytes`, `StrFromBytes`, `BoxAllocZeroed`, `WriteHoleSlot`, `TargetHasIntrinsic`, `Discard` | 8 |
| **Total Retained Axiomatic `PrimOp`s** | *(down from `129`; `72` high-level ops pushed to Tier 2)* | **57** |

*(Note: `ArrayMake`/`ArrayPush`/`ArraySet` and `BytesMake`/`BytesGet` remain axiomatic specifically as the minimal unboxed flat-slab / `SmallBytes` storage substrate beneath Tier 2 collections, maps, ropes, and codecs. Post-pushdown, `StrFromBytes` / `StrBytes` and `ArrayPop` can be further audited in Wave M6 if pure-Zed byte-slice views subsume them, converging toward `~52` core ops.)*

### 1.4 Perceus UMP Ownership, Raw Memory, FFI, Ports, Concurrency & Verification Core

- **Perceus & UMP Ownership Calculus:** `RcOp` (`6` variants in `crates/zed-zir/src/rc_model.rs`: `Dup`, `Drop`, `TryReuse`, `Restitute`, `DismantleTake`, `DropResidual`), `StaticCard` (`Scalar`, `Borrowed`, `Unique`, `KnownShared`, `Dynamic`) & `StaticPlacement` (`Register`, `StackLocal`, `RegionArena`, `Heap`) in `crates/zed-zir/src/memory_plan.rs`, `OutcomeDisjointRestitution`, and the poisoned-heap runtime oracle (`ZED_RT_ASSERT_UNIQUE=1` in `crates/zed-rt/src/heap_unique_drop.rs`).
- **Minimal Raw Runtime Substrate:** Heap/slab allocator (`heap.rs`, `heap_api.rs`, `heap_raw.rs`, `heap_atomic.rs`), stack-safe iterative destructor (`iter_drop.rs`, `iter_drop_raw.rs`), flat unboxed numeric/inline storage (`flat_vec_ops.rs`, `word_small.rs`), work-stealing `HeartbeatScheduler` & `CancelGroup` (`heartbeat_{ctx,clock,deque}.rs`, `cancel_group.rs`), FFI process isolation (`ffi_isolate/`, `ffi_runtime_dl.rs`), and OS capability adapters (`zed/lib/arch/{linux,macos,windows,wasi,ffi_bridge}.zed`).
- **Security, Verification & Backends:** Total RVSDG taint noninterference, `@cryptosafe` constant-time lowering (`PSTATE.DIT` / Intel `DOIT` + return wiping), tiny-TCB `zed-verify` + Lean 4 (`verify/lean/ZedVerify.lean`, `1,327` theorems / `1,327` guards / `1,358` defs), and the 7-target pure-Zed backend + built-in linkers (`zed/backend/`).

---

## 2. Tier 2 — High-Value `S0` Partial-Evaluation Stdlib Pushdown Candidates

Every subsystem below currently lives as hardcoded Rust/selfhost runtime or checker machinery despite having **pure, algebraic, value-level semantics**. Pushing them into `zed/prelude/` and `ZedPL/libzed` lets `S0` PE, `UMP-1..UMP-8`, and `cross_fn_fuse` specialize and deforest them **more aggressively** than opaque C-ABI runtime calls ever could.

### 2.1 Master Inventory & Compiler-Core Deletion Map

| # | Subsystem | Current Rust Core (`crates/`) | Current Selfhost Mirror (`zed/selfhost/`) | `PrimOp`s Deleted (`ir_ops.rs`) | Target Pure-Zed Location | Primary `S0` / UMP Mechanism |
| ---: | --- | --- | --- | --- | --- | --- |
| 1 | **`BiMap` (`K <-> V`, `.inv`)** | `zed-check/src/bimap.rs` (`194` LOC) | `{check,syntax,types}/bimap.zed` (`719` LOC) | `MapInverse` | `zed/prelude/bimap.zed` | `S0` static bijectivity check (`CheckedExhaustive`) + `BiMapInvolutionSubtype` |
| 2 | **`Map`, `Set`, `PMap`, `PVec`, `PAM`** | `zed-rt/src/{abi_maps,pmap*,pvec,pam*,map_fast*,heap_pam_*}.rs` (`37` files, `14,617` LOC) | `{rt,kernel,codegen}/*{pmap,pvec,pam,map_fast}*.zed` (`50` files, `12,896` LOC) | `MapMake..MapValues`, `SetMake..SetDiff`, `MapImage`, `Classes`, `Reindex`, `Group` (`18` ops) | `zed/prelude/{map,set,pam}.zed` | UMP Laws M1–M3 (`0 B` heap elision), `UMP-1B` `rc == 1` in-place update, `S0` constant-map folding |
| 3 | **`IntervalSet` & Sweep Joins** | `zed-rt/src/{interval_set,join/interval*}.rs` (`3` files, `1,088` LOC); `zed-check/src/interval_set*.rs` (`3` files, `886` LOC) | `rt/interval_set_ops.zed`, `check/interval_set*.zed` | *(none; method/join lowering)* | `zed/prelude/interval_set.zed` | `S0` constant `IntervalSet` coalescing to 5-tier branchless bitmasks |
| 4 | **`Rope` & High-Level `Utf8String`** | `zed-rt/src/rope.rs` (`497` LOC) + text helpers | `rt/rope*.zed`, `codegen/str_ops.zed` (`~3,400` LOC) | `StrFromCodepoint`, `StrCharAt`, `StrSlice`, `StrLen`, `StrCodepoints`, `StrSplit`, `StrJoin`, `StrLower`, `StrUpper`, `StrTrim`, `StrNfc..StrNfkd` (`14` ops) | `zed/prelude/text.zed` (`90` LOC) + `libzed/src/text/` (`8` files, `1,943` LOC) | UMP Law M5 (`carrier_fuse`), `SmallBytesRegPack` (`0..=14 B` inline), `S0` `.rodata` Unicode tables |
| 5 | **Collection Combinators & `Range`/`Seq`** | `zed-check/src/coll_search*.rs` (`2` files, `879` LOC); `zed-rt/src/{abi_collections,par_fold_rt*}.rs` (`3` files, `1,390` LOC) | `check/coll_search*.zed` (`2` files, `738` LOC) | `ArraySlice`, `ArrayConcat`, `RangeMake..RangeSlice`, `SeqMake..SeqOrderedValues`, `CollPartWin`, `PrefixScan`, `CollPatch`, `ParFold` (`18` ops) | `zed/prelude/coll_search.zed` (`38` LOC) + `zed/prelude/collections.zed` + `libzed/src/collections/` (`761` LOC) | `cross_fn_fuse` + UMP Laws M4–M5 (`0 B` intermediate heap), cost-gated `ParFork` |
| 6 | **`struct ... grammar` Codecs** | `zed-rt/src/{abi_user_grammar,user_grammar_rt/**}.rs` (`9` files, `3,618` LOC); `zed-check/src/user_grammar_*.rs` (`3` files, `1,269` LOC) | `check/user_grammar_*.zed`, `codegen/ssa_user_grammar/**` | `GrammarParse`, `GrammarSerialize`, `GrammarParseRecover` (`3` ops) | `zed/prelude/codec*.zed` (`641` LOC) + `libzed/src/codec/` (`43` files, `8,822` LOC) | Futamura 1st-projection `S0` specialization + UMP Law M6 (`codec_fuse`) + `UMP-3A` SROA |
| 7 | **JSON/CSV/TSV/HTTP/Protobuf/Archive Codecs** | `zed-rt/src/codec_{text,bin,archive}/**` (`36` files, `11,462` LOC: text `3,104`, bin `2,041`, archive `5,624`) | `codegen/rt_archive*.zed`, `driver/{codec_eval,value_codec_*}.zed` | `CodecApply` (`1` op) | `zed/lib/{codec_wire,formats/,net/}` + `libzed/src/{codec,proto,http_arena_server}/` (`56` files, `11,956` LOC) | UMP Law M6 (`codec_fuse`, `BuffaCodecLaws`), reverse-buffer encoding, `0 B` heap streaming |
| 8 | **DBSP / `ZSet` Operators & Joins** | `zed-rt/src/{abi_dbsp*,dbsp*,zset*}.rs` (`30` files, `9,584` LOC) | `{rt,codegen,driver}/*dbsp*.zed` (`23` files, `5,005` LOC) | `DbspApply`, `Join3`, `JoinDiff`, `JoinNWay`, `Keypath*`, `StoreOp`, `RtCompile` (`10` ops) | `zed/prelude/dbsp.zed` + `libzed/src/dataframe/` (`13` files, `4,535` LOC) | `FusedPushPull` push-pull stream fusion + arrangement CSE + `UMP-3B` `RegionArena` |
| 9 | **`EventLoop`, Reactors & TLS/HTTP Servers** | `crates/zed-rt/src/{abi_tls,tls_chain,tls_tcp}.rs` (`2,169` LOC) | `rt/tls_{chain,record,tcp}.zed` (`1,234` LOC) | *(port-backed)* | `libzed/src/sys/event_loop/` + `libzed/src/net_server/` + `zed/lib/net/` (`4,312` LOC) | Thin OS `epoll`/`kqueue`/Winsock2 capability ports (`zed/lib/arch/`) + `S0` `TargetSpec` pruning |

**Cumulative Core Reduction:** Removing **`72` high-level `PrimOp`s** (leaving `57` axiomatic ops, converging to `~52`) and eliminating **`~47,000+` LOC** of hardcoded runtime/checker machinery across `crates/zed-rt`, `crates/zed-check`, and `zed/selfhost/{rt,check,codegen}`.

### 2.2 Why Pure-Zed Pushdown Beats Hardcoded C-ABI Primitives

1. **Visibility Across Call Boundaries:** An opaque C-ABI call like `zed_rt_map_set` or `zed_rt_codec_apply` is a black box to `UMP-3A` SROA, `UMP-4/5` algebraic map/set fusion, and `UMP-8` multi-stage codec fusion unless the compiler maintains duplicate ad-hoc pattern recognizers for every runtime symbol. When `Map`, `BiMap`, `.where`, `.whereMap`, and codecs are ordinary pure-Zed functions in `zed/prelude/` or `libzed`, the **same** general-purpose `S0` PE + UMP pipeline sees straight through them automatically.
2. **Co-Indexed `BiMap` Specialization:** In `zed/prelude/bimap.zed`, a `BiMap(K, V)` is a pure-Zed record holding synchronized forward and inverse flat/hash tables. When a `BiMap` is constant, `S0` evaluates bijectivity at compile time (`CheckedExhaustive`) and collapses both `m[k]` and `m.inv[v]` into zero-alloc `.rodata` LUTs; when dynamic, `UMP-1B` elides `rc == 1` checks on unique mutations and dead-field SROA warns (`W_BIMAP_INV_UNUSED`) or prunes unused inverse tables.
3. **Collection Combinators (`.where`, `.whereMap`, `.any`, `.all`, `.none`, `.find`, `.partition`, `.window`):** Moving all combinator desugarings out of `crates/zed-check/src/coll_search{,/methods}.rs` into `zed/prelude/coll_search.zed` & `zed/prelude/collections.zed` eliminates duplicate checker lowering code. Downstream, `cross_fn_fuse` + UMP Law M4/M5 fuse chains like `xs.where(p).whereMap(f).find(q)` into a single allocation-less register `Theta` loop with early exit (`0 B` heap) — and cost-gated `ParFork` triggers automatically when the loop body exceeds the parallelism threshold.
4. **Futamura 1st-Projection `struct ... grammar` & Wire Codecs:** Replacing the 3,618-LOC runtime grammar interpreter (`crates/zed-rt/src/user_grammar_rt/`) with pure-Zed parser/serializer combinators specialized via `mix(parse_grammar, SCHEMA)` turns every grammar definition into a custom, zero-allocation, branch-specialized native decoder matching hand-written C (as already demonstrated by `protobuf_3way` beating Wolaz and Google Heap/Arena at `0.00 B/op` heap).

---

## 3. Compile-Time Latency & Binary Code-Size Guardrails

Pushing 47,000+ LOC of data structures and codecs into pure-Zed stdlib creates two classic compiler hazards: **re-parsing/re-checking prelude source on every build** and **monomorphization/specialization code bloat** threatening the `< 1 MB` stripped ELF ceiling. `zedc` prevents both mechanically via four hard gates:

### 3.1 `SpecFanoutGate` & Profitability Cap (`crates/zed-stage/src/mix/spec_call/fanout_gate.rs`)

Every `S0` specialization request during `mix` passes through `SpecFanoutGate` before emitting a new clone:

- **Large-Callee Threshold (`LARGE_CALLEE_MIN_NODES = 12`):** Small prelude helpers (`< 12` IR nodes and `0` `Theta` loops — e.g., `.where`, `.whereMap`, `BiMap.inv`, `Option`/`Result` combinators) specialize unconditionally for maximum fusion.
- **Low-Yield Clone Cap (`MAX_LOW_YIELD_CLONES = 2`):** Any large callee (`BodyMetrics::is_large_callee`: `nodes >= 12 || thetas > 0`, e.g., `Map.set`, `Rope.concat`, `Deflate.decode`) is capped at **at most `2` low-yield specialized clones** before falling back to the shared polymorphic base function.
- **High-Yield Exemption:** Clones are exempt from the low-yield cap only when post-fold `BodyMetrics` proves concrete simplification: explicit `S0` static seed, closure/refined/const-map argument, constant-folded body, **`>= 25%` IR node shrinkage**, or elimination of at least one `Gamma`, `Theta`, `ElseHandle`, `Apply`, or heap allocation (`is_alloc_prim`).

### 3.2 `CanonicalSpecHash`, `SpecBudget` & `tree_shake` (`crates/zed-stage/src/`)

- **α-Invariant Deduplication (`spec_dedup/hash.rs`, `memo.rs`):** Identical specializations across different user modules share a single `CanonicalSpecHash` entry so stdlib instantiations (`Map(int, int)`, `where(xs, pred)`) are lowered at most once per binary.
- **Bounded Partial Evaluation (`spec/engine.rs` `SpecBudget`):** Deterministic step and node budgets prevent compile-time divergence when specializing recursive pure-Zed stdlib routines (`PAM` rebalancing, `Rope` splits).
- **Interprocedural Tree-Shaking (`tree_shake.rs`):** After `S0` PE resolves `TargetSpec` and constant tables, unreachable stdlib functions and unused codec branches are stripped to `0` emitted bytes before native/Wasm codegen.

### 3.3 Precompiled `.zedi` Interface-Hash Cutoff & `$ZED_CACHE_DIR` (`crates/zed-driver/src/zedi_cache.rs`, `zedi_codec.rs`)

- **Embedded Precompiled Prelude & `libzed` Summaries:** Prelude (`zed/prelude/*.zed`) and standard-library (`zed/lib/**`, `ZedPL/libzed/src/**`) modules ship with precompiled `.zedi` (`ZEDI_EXT = ".zedi"`) α-content-addressed ZIR + type/fact/cost summaries stored under `$ZED_CACHE_DIR/zedi_v1/` (`ENV_ZED_CACHE_DIR`, `ZEDI_SUBDIR = "zedi_v1"`).
- **Bounded Disk LRU (`ZediDiskCache` / `ZediLruIndex`):** Capped by default at `DEFAULT_ZEDI_MAX_BYTES = 256 MiB` and `DEFAULT_ZEDI_MAX_ENTRIES = 4096` with BLAKE3 `compute_zedi_cache_key` lookup. Compiling a user program never re-parses or re-typechecks `zed/prelude/` from source.
- **Incremental Cutoff (`ZediWorkspaceCutoff`):** When a user edits a file, `apply_edits` computes a `ZediRebuildPlan` bounded strictly by $`O(\text{edited\_units})`$ — unchanged stdlib `.zedi` summaries are reused verbatim.

### 3.4 Hard Quantitative Gate Thresholds (Enforced Per Migration Wave)

| Gate Dimension | Mandatory Pass Threshold | Failure Action |
| --- | --- | --- |
| **Warm Compile Latency** | $`\le 1.05\times`$ pre-wave Core-0 PMU retired instructions (`ZediDiskCache` prelude hit rate $`\ge 99\%`$) | Block merge; tune `.zedi` summary or `SpecFanoutGate` |
| **Compile-Time Scaling** | `1x -> 8x` input scaling $`\le O(n \log n)`$ (`<= 9.0x` preferred / `< 10.5x` hard cap) | Block merge; fix quadratic specialization or lookup |
| **Stripped ELF Binary Size** | Strictly `< 1,000,000 B` (`< 1 MB`) for all user binaries; `536 B` preserved for Tier-0 static-syscall fast path | Block merge; tighten `tree_shake` or `MAX_LOW_YIELD_CLONES` |
| **Runtime Performance & Heap** | $`\le 1.00\times`$ Core-0 PMU cycles/instructions vs. prior hardcoded primitive; `0 B` intermediate heap on fused pipelines | Block merge; inspect UMP / `cross_fn_fuse` witness |
| **4-Way Differential & Memory Safety** | `--interp == --opt off == --opt release == stripped AOT ELF`, `stage2 == stage3`, `live_objects() == 0`, `ZED_RT_ASSERT_UNIQUE=1` (`unique_poison_trips() == 0`) | Fail closed immediately |

---

## 4. Wave-by-Wave Post-Retirement Execution Plan (`M1..M6`)

Each wave decomposes into **strictly pairwise-disjoint worker scopes** so multiple engineers or autonomous workers can execute in parallel with zero merge conflicts. Wave $`M_{k+1}`$ begins only after Wave $`M_k`$ passes all verification gates and lands on `main`.

### Wave M1 — Precompiled `.zedi` Prelude Pipeline & `SpecFanoutGate` Hardening *(Foundation)*

- **Worker A (`.zedi` Embedded Prelude Loader):** Wire pure-Zed selfhost `zed/selfhost/driver/zedi_cache.zed` to load precompiled `.zedi` ZIR summaries for `zed/prelude/*.zed` at startup (`$ZED_CACHE_DIR/zedi_v1/`) with `ZediWorkspaceCutoff`.
- **Worker B (`SpecFanoutGate` Pure-Zed Parity):** Mirror `crates/zed-stage/src/mix/spec_call/fanout_gate.rs` (`LARGE_CALLEE_MIN_NODES = 12`, `MAX_LOW_YIELD_CLONES = 2`, `BodyMetrics`) into `zed/selfhost/stage/mix/fanout_gate.zed` with Core-0 PMU compile-time regression tests.
- **Exit Gate:** `stage2 == stage3` bit-identical; warm compile time on 146-module selfhost suite improves or stays $`\le 1.00\times`$; `xtask check-lean-gate` (`1,327` theorems/guards, `1,358` defs).

### Wave M2 — Collection Combinators, `Range`/`Seq`, `BiMap` & `IntervalSet`

- **Worker A (Collection Combinators & `Range`/`Seq`):** Expand `zed/prelude/coll_search.zed` & add `zed/prelude/collections.zed` (`.where`, `.whereMap`, `.any`, `.all`, `.none`, `.find`, `.partition`, `.window`, `.dedup`, `.topK`, `Range`, `Seq`). Delete `zed/selfhost/check/coll_search*.zed` hardcoded desugaring and `18` `PrimOp` variants (`ArraySlice`, `ArrayConcat`, `Range*`, `Seq*`, `CollPartWin`, `PrefixScan`, `CollPatch`, `ParFold`).
- **Worker B (`BiMap`):** Move co-indexed `BiMap(K, V)` into `zed/prelude/bimap.zed` (backed by `ZedVerify.BiMapInvolutionSubtype`). Delete `PrimOp::MapInverse` and `zed/selfhost/check/bimap.zed` runtime table-codegen hooks.
- **Worker C (`IntervalSet`):** Move `IntervalSet` and interval sweep joins into `zed/prelude/interval_set.zed`. Delete `zed/selfhost/rt/interval_set_ops.zed` and hardcoded runtime interval helpers.
- **Exit Gate:** 4-way differential parity + `0 B` heap on `.where`/`.whereMap`/`.find` chains (`BytesExpectation::ExpectZero`) + `1x -> 8x` PMU scaling with fail-closed negative controls + `ZED_RT_ASSERT_UNIQUE=1` `0` trips.

### Wave M3 — `Rope` & High-Level `Utf8String` Pushdown

- **Worker A (`Rope` Finger-Tree & Slicing):** Move balanced finger-tree `Rope` into `zed/prelude/rope.zed` over axiomatic `Bytes` / `SmallBytes` (`0..=14 B` inline). Delete `zed/selfhost/rt/rope*.zed`.
- **Worker B (`Utf8String` Case, Normalization & Splitting):** Move `StrSplit`, `StrJoin`, `StrLower`, `StrUpper`, `StrTrim`, `StrNfc..StrNfkd`, `StrCodepoints`, `StrCharAt`, `StrSlice`, `StrLen` (`14` `PrimOp`s) into `zed/prelude/text.zed` + `libzed/src/text/` with `S0`-folded `.rodata` Unicode case/normalization tables.
- **Exit Gate:** Full UTF-8 & multi-byte LSP/Unicode conformance suite passes 4-way parity; UMP Law M5 (`carrier_fuse`) verified `0 B` intermediate heap on string pipelines; `< 1 MB` stripped ELF check passes.

### Wave M4 — `Map`, `Set`, `PMap`, `PVec` & `PAM` Persistent/Fast Collections

- **Worker A (`FlatMap` & Hash-Table `Map`/`Set`):** Implement pure-Zed `zed/prelude/map.zed` & `zed/prelude/set.zed` over axiomatic flat slabs with `UMP-1B` `rc == 1` in-place update and `OutcomeDisjointRestitution`.
- **Worker B (`PAM` / `PMap` / `PVec` Persistent Trees):** Move persistent weight-balanced trees (`pam`, `pmap`, `pvec`) into `zed/prelude/pam.zed` with recursive Perceus tree reuse (`TryReuse` / `DropResidual`).
- **Worker C (`PrimOp` & Runtime Pruning):** Delete `18` `PrimOp`s (`MapMake..MapValues`, `SetMake..SetDiff`, `MapImage`, `Classes`, `Reindex`, `Group`) and `~12,896` LOC from `zed/selfhost/{rt,kernel,codegen}/*{pmap,pvec,pam,map_fast}*.zed`.
- **Exit Gate:** UMP Laws M1–M3 (`0 B` heap elision) verified via 6-pass 4-way SMT differential fuzzer + `512`-module diff + `ZED_RT_ASSERT_UNIQUE=1` (`0` poison trips) + `1x -> 8x` Core-0 PMU parity against prior hardcoded `map_fast`.

### Wave M5 — `struct ... grammar`, Text/Binary/Archive & Wire Codecs

- **Worker A (`struct ... grammar` Futamura Pushdown):** Replace `GrammarParse`/`GrammarSerialize`/`GrammarParseRecover` (`3` `PrimOp`s) and `zed/selfhost/{check,codegen}/*user_grammar*` with pure-Zed `S0` combinators in `zed/prelude/codec*.zed` + `libzed/src/codec/`.
- **Worker B (JSON/CSV/TSV/Binary/Archive Codecs):** Delete `PrimOp::CodecApply` and `zed/selfhost/codegen/rt_archive*.zed` + `zed/selfhost/driver/codec_eval.zed`, routing all text/binary/archive codecs to pure-Zed `zed/lib/` and `ZedPL/libzed/src/{codec,proto}/`.
- **Exit Gate:** `protobuf_3way` maintains `0.00 B/op` heap and beats Wolaz & Google Heap/Arena; all `ump_codecs` and `ump_codecs_ext` 3-stage pipelines pass UMP Law M6 (`codec_fuse`) at `0 B` intermediate heap and `< 1 MB` stripped ELF.

### Wave M6 — DBSP/`ZSet`, `EventLoop`/TLS & Final Core `PrimOp` Audit

- **Worker A (DBSP & `ZSet`):** Delete `DbspApply`, `Join3`, `JoinDiff`, `JoinNWay`, `Keypath*`, `StoreOp`, `RtCompile` (`10` `PrimOp`s) and `zed/selfhost/{rt,codegen,driver}/*dbsp*.zed` (`5,005` LOC), consolidating into pure-Zed `zed/prelude/dbsp.zed` + `libzed/src/dataframe/`.
- **Worker B (`EventLoop` & TLS/Net Consolidation):** Delete `zed/selfhost/rt/tls_{chain,record,tcp}.zed` (`1,234` LOC), routing all TLS 1.3, HTTP/1–3, WebSocket, and `EventLoop` reactors through `zed/lib/net/` & `libzed/src/sys/event_loop/` over minimal OS capability ports (`zed/lib/arch/`).
- **Worker C (Final Axiomatic Audit & Lockstep Sign-Off):** Verify total ZIR `PrimOp` count is `<= 57` (target `~52`), run the full 146-module pure-Zed verification/benchmark/parity suite, confirm hermetic `stage1 -> stage2 == stage3` + Wheeler DDC bit-identity, confirm `xtask check-lean-gate` (`1,327` theorems/guards, `1,358` defs), and hand off cleanly to **§9.5 Full-Swarm Speed, Benchmark & Tiny-Binary Sprint**.
