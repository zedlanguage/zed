# 5.1 ZIR Intermediate Representation and Memory Architecture

This chapter specifies **ZIR** (the Zed Intermediate Representation, implemented in `zed-zir`) and the **Zed Memory Architecture** (static ownership planning, exact reference counting, Perceus reuse, region/slab allocation, stack bounds, and cryptographic secret wiping).

---

## 1. ZIR: Regionalized Value-State Dependence Graph (RVSDG)

### 1.1 Structural Model

**Normative:** ZIR is a hierarchical, strictly acyclic **Regionalized Value-State Dependence Graph (RVSDG)**.

1. **No unstructured control flow:** ZIR contains no basic-block CFG, no arbitrary `goto`, and no SSA `phi` nodes. Control flow is represented exclusively by structured nested regions (`Lambda`, `Gamma`, `Theta`, `Fam`, `Fix`).
2. **Nodes and edges:**
   - Every node lives in exactly one owning region and has an ordered list of input `ValueId`s and output `ValueId`s.
   - Data edges represent immutable values; linear **state edges** (`ZirType::State(port)`) explicitly serialize port operations, memory-region effects, and foreign calls without introducing hidden global mutation.
   - Within every region, the intra-region node graph must be a strict DAG (topologically ordered from region arguments to region results).
3. **Kernel correspondence:** Every term in Zed's 7-generator core calculus (`fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, `port`; see [01-kernel-calculus.md](../03-core-calculus-and-semantics/01-kernel-calculus.md)) elaborates directly into ZIR nodes and regions without losing algebraic structure, provenance, or parallelism.

### 1.2 Flat-Arena Data Layout (`zed-zir::ZirModule`)

**Normative:** A canonical `ZirModule` stores all graph entities in dense, cache-friendly flat arenas indexed by 4-byte `Copy` handles (`zed_ds::Id`):

| Handle | Display Prefix | Backing Pool in `ZirModule` | Semantics |
|---|---|---|---|
| `RegionId(u32)` | `r0`, `r1`, … | `regions: Arena<RegionId, Region>` | Lexical/structured region with argument `ValueId`s, owned `NodeId`s, and result `ValueId`s. |
| `NodeId(u32)` | `n0`, `n1`, … | `nodes: Arena<NodeId, Node>` | Compact `Copy` operation node (`<= 48` bytes) referencing flat pools via `IdSpan`. |
| `ValueId(u32)` | `v0`, `v1`, … | `values: Arena<ValueId, ValueDef>` | SSA value definition paired 1-to-1 with parallel `facts: Vec<EdgeFact>`. |
| `FuncId(u32)` | `f0`, `f1`, … | `funcs: Arena<FuncId, FuncDef>` | Top-level function definition owning a body `RegionId` and signature metadata. |
| `ConstId(u32)` | `c0`, `c1`, … | `consts: Arena<ConstId, ConstVal>` | Deduplicated constant pool entry (scalars, exact `Int`/`Rat`, strings, atoms, byte blobs). |

Variable-length operand lists, result lists, branch regions, and `ElseArm` dispatch tables reside in flat module pools addressed by half-open `IdSpan { start: u32, len: u32 }`. Source spans reside in a parallel `Vec<Span>` so optimization and hashing never touch diagnostic metadata.

### 1.3 Core `NodeKind` Operations and Derived Constructs

| Category | ZIR Node Kinds | Role |
|---|---|---|
| **Constants & Scalars** | `Const(ConstId)`, `Prim(PrimOp)` | Immediate literals and pure primitive arithmetic, comparison, bitwise, conversion, and container primitives. |
| **Structured Control** | `Gamma { branches }`, `Theta { body }`, `ElseHandle { arms }` | Multi-way conditional/pattern dispatch, tail-controlled structured loops, and typed failure-atom interception (`else #atom -> fallback`). |
| **Abstraction & Calls** | `Lambda { body, captures }`, `Apply { target }`, `LoadParam`, `Return` | First-class closures, direct/indirect/tail calls, region parameter projection, and region termination. |
| **Collections & Parallelism** | `Fam`, `Reindex`, `Group`, `Discard`, `Fold`, `Fix`, `Gen`, `ParBool`, `ParFork`, `DagSchedule` | Direct RVSDG encodings of the pure data-parallel kernel generators (lowered during Mid-ZIR/Low-ZIR descent), flat N-ary temporal short-circuit `ParBool` (`&&&`/`\|\|\|`), cost-gated operand/call/speculative-branch fork-join points (`ParFork` with `JoinMode::{All, CancelOnFalse, CancelOnTrue, SpeculativeSelect}`), and statically carved partial-order sub-DAG chunk schedules (`DagSchedule`). |
| **Ports & State** | `PortCall { op }` | Linear-state-threaded capability operations (`stdio`, `fs`, `clock`, `net`, `process`, `@foreign` calls). |

**Normative (Layout Abstraction of Logical Morphism Nodes):** High-ZIR `Fam`, `Reindex`, `Group`, `Discard`, and `Fold` nodes represent **layout-abstract, fusible logical morphism operations** carrying their `InjectivityCertificate` / `EdgeInvertibility` (`Bijective`, `Injective`, `Backlinked`) and logical `KeyPath` provenance. High ZIR **MUST NOT** mandate intermediate memory materialization or hard-code a fixed physical storage order (such as row-major layout). Producer-consumer deforestation and compiler-chosen bijective dimension remapping (e.g., logical row-major `(r, c)` backed by column-major `(c, r)`, tiled, or SoA storage) occur strictly during Mid-ZIR/Low-ZIR optimization and lowering without altering logical keypaths or collapsing keys (see [03-collections-and-remapping.md](../03-core-calculus-and-semantics/03-collections-and-remapping.md#logical-keypaths-vs-physical-memory-layout) and [03-optimization-and-certs.md](./03-optimization-and-certs.md#43-layout-abstract-deforestation-and-bijective-dimension-remapping)).

### 1.4 Explicit `EdgeFact` Annotations

**Normative:** Every `ValueId` carries an explicit `EdgeFact` record so downstream passes (optimizer, RC planner, verifier, codegen) never re-derive type or domain information from scratch:

| Field | Type | Normative Content |
|---|---|---|
| `ty` | `ZirType` | Concrete or polymorphic structural type (`Unit`, `Bool`, `Int`, `Rat`, `F64`, `F32`, `Str`, `Bytes`, `Atom`, `State`, `Tuple`, `Record`, `Array`, `Function`, `Union`). |
| `repr` | `ValueRepr` | Memory representation class: `UnboxedScalar` (zero RC traffic), `HeapRc` (always heap-allocated RC object), or `Mixed` (tagged union that may hold either). |
| `domain` | `DomainSummary` | Tractable `zed-domains` facts: exact `IntInterval` (`[lo..=hi]`), `Congruence` (`a mod m`), finite-set membership, non-zero / non-NaN flags, and container length bounds. |
| `alias` | `AliasClass` | Disjointness and uniqueness class (`Unique`, `Borrowed`, `Shared`, `StaticReadOnly`) refined by Perceus analysis. |
| `purity` | `Purity` | `Pure`, `ReadOnly`, `PortEffect(mask)`, or `Secret` (`@cryptosafe`). |
| `cost` | `CostHint` | Symbolic work/depth metadata used by cost-model placement and specialization (never alters observable program semantics). |
| `fact_addr` | `Option<FactAddress>` | Content-addressed memoization identity linking value definitions to incremental/memoized runtime caches. |

### 1.5 Carried Facts vs. `stripped` Form (`zedc check-exe`)

**Normative:** ZIR exists in two lossless verification states:

1. **Full (carried-facts) ZIR:** Retains all `EdgeFact` domain summaries, proof obligations, facet metadata, and source-span maps. Used for separate compilation, cross-package checking, `::zir` compile-time inspection, optimization, and certificate checking.
2. **Stripped ZIR:** Drops non-operational proof witnesses, source spans, and compile-time-only hint metadata while preserving exact operational semantics, types, layouts, and content addresses.
3. **`zedc check-exe` (live CLI auditor):** `zedc check-exe <binary> <source-or-zir> [--max-bytes <N>] [--dot-assign] [--json]` (`crates/zedc/src/agent_review_cmd.rs`, schema `zedc.check_exe.v1`) validates the accompanying `.zed` source or `.zir` artifact and independently audits the standalone ELF64 executable via `inspect_elf64`, `check_standalone_elf`, and `extract_elf_rpaths` (`< 1 MB` default size ceiling, `0` leaked compiler symbols across defined and undefined tables, and `0` host `DT_RPATH`/`DT_RUNPATH` entries).

### 1.6 Dialect Descent

ZIR progressively lowers across three well-defined internal dialects while keeping the same flat-arena RVSDG container:

| Dialect | Allowed Constructs | Primary Producers / Consumers |
|---|---|---|
| **High ZIR** | All 7 kernel generators (`Fam`, `Reindex`, `Discard`, `Fold`, `Fix`, `Gen`, `Port`), high-level algebraic unions, units/facets, proof assertions. | Produced by `zed-check` (`PreSpecZir`) and `zed-stage` (`ResidualZir`); consumed by `zed-opt` algebraic/fusion passes. |
| **Mid ZIR** | Contified `Theta` loops, fused builders, segmented/vectorized loops, explicit Perceus `Dup`/`Drop`/`TryReuse` plan, lowered union tags. | Produced by `zed-zir::contify`, `zed-opt`, and `zed-zir::rc_insert`; checked by `zed-verify` and `rc_verify`. |
| **Low ZIR** | Target-legal scalar/SIMD ops, explicit struct/word layouts, runtime ABI calls (`zed_rt_*`), explicit constant-time `ctselect` ops. | Produced by single-pass Legalization; consumed directly by `zed-codegen` (Cranelift, MLIR/LLVM, Wasm, or pure-Zed backend). |

### 1.7 Complete ZIR Interfaces, Codecs, and Introspection

**Normative:**

1. **Lossless Text and Binary Codecs (`codec_text`, `codec_bin`):**
   - `codec_text` serializes any valid `ZirModule` to a deterministic, human-readable versioned S-expression format (`TEXT_FORMAT_VERSION`) and parses it back identically (`decode(encode(m)) == m`).
   - `codec_bin` serializes `ZirModule` with explicit magic (`BINARY_MAGIC`), version (`BINARY_VERSION`), flags (`BINARY_FLAGS_FULL` or stripped), and bounds-checked iterative decoding (zero recursion on untrusted input, preventing decoder stack overflow).
2. **Complete ZIR Library Interfaces:** Every compiled Zed package publishes its complete checked ZIR interface for exported definitions (types, contracts, laws, pure bodies eligible for cross-unit specialization/inlining). Separate compilation checks callers directly against this ZIR interface.
3. **Compile-Time `::zir` Introspection Only:** Programs may inspect a definition's pre-specialization ZIR via `f::zir` (and post-specialization ZIR via `f::residual`) strictly at compile time (see [02-interleaved-check-pe-dag.md](./02-interleaved-check-pe-dag.md)). Zed intentionally provides **no source-AST reflection** and **no runtime reflection**; compiled binaries carry no AST or source strings unless explicitly included as ordinary data.

### 1.8 α-Invariant BLAKE3 Content Addressing

**Normative:** `zed-zir::hash` computes a 32-byte domain-separated, length-framed BLAKE3 `ContentAddress` (`alpha_hash_region`, `alpha_hash_func`, `alpha_hash_module`) in `O(V + E)` iterative time:

1. **α-invariance:** Local `ValueId`, `NodeId`, and `RegionId` numbering is canonicalized via deterministic structural de Bruijn / DFS-order indexing. Renaming local variables or reordering independent arena allocations produces the **exact same digest**.
2. **Semantic sensitivity:** Every operator tag, constant payload, edge type/representation, region structure, and operand position is length-framed into the hash. Source spans and non-semantic comments are excluded from operational digests.
3. **Uses:** Content addressing drives `CompileDag` incremental caching, ZIR-level ThinLTO/WHOPR deduplication, `@hash` dependency pinning, and `zed-verify` rewrite certificate chains.

### 1.9 Single-Pass Structural Validation and Legalization

1. **Structural Validator (`zed-zir::validate_module`):** Runs iteratively in `O((V + E) log V)` time, verifying region ownership, intra-region acyclicity, lexical dominance of every value use, exact operand/result arity, valid `IdSpan` bounds, and well-formed state-token linearity.
2. **Single-Pass Legalization:** Before target codegen, a single linear pass lowers any remaining dialect-specific or unsupported operations (e.g., wide integers, exact `Rat` calls, the 15-format `FloatFormat` spectrum (`f128`..`f4e2m1`, `e8m0`) and sub-byte/ternary `IntWidth` family (`i1..i7`, `u1..u7`, `t1_58`) via native ops or deterministic software emulation, target calling conventions, and constant-time masking) into target-legal Low ZIR. No multi-pass fixpoint lowering is required.

### 1.10 Dominator-Based Tail-Lambda Contification (`zed-zir::contify`)

**Normative:** Following Fluet & Weeks (ICFP 2001) and Kennedy (ICFP 2007), `zed-zir::contify` transforms eligible local/helper functions into direct-style structured continuations (`Theta` loops or direct region jumps) prior to codegen:

1. **Eligibility analysis (`analyze_contification`):** Builds the direct-call graph and computes immediate dominators (`zed_ds::dominators`) in `O((V + E) log V)` time. A function `g` is contifiable into a unique target `k` (either an enclosing `FuncId` or a shared return continuation) iff every use of `g` is a direct tail call (`ApplyTarget::Direct(g)`) dominated by `k` with no escaping closure value.
2. **Mutual tail recursion:** Mutually tail-recursive SCCs whose callers all share a single dominating return target are lowered into a single tagged state-machine `Theta` loop inside the dominating region, eliminating inter-function frames and closure allocations.
3. **Observability and safety:** Contification preserves exact `EdgeFact` invariants, α-invariant semantics, and Perceus RC balance. Non-eligible functions (escaping closures, non-tail recursive calls, unknown indirect targets) are recorded with explicit `ContifySkipReason` diagnostics and left intact.

### 1.11 Post-Specialization IR Tree-Shaking (`zed-zir::tree_shake`)

**Normative:** After compile-time dead-branch pruning (`GuardSelect` / `Gamma` folding) and specialization (`mix` / `spec_dedup`), `zed-zir::tree_shake` enforces a strict **reachability-only `ResidualZir` invariant**: no unreachable function, superseded unspecialized original, dead-branch-only callee, or dead-function constant/atom may remain in `ResidualZir` or reach native code generation.

1. **Explicit root-set modes (`TreeShakeRoots`):**
   - **`EntryAndExported`:** Retains `module.entry` (when present) together with every `FuncDef` marked `exported == true`. This handles standalone executables (`entry` plus optional exports), library units (`entry == None`, exported API functions only), and mixed units uniformly.
   - **`Explicit(Vec<FuncId>)`:** Retains strictly the caller-specified root `FuncId`s (for targeted JIT evaluation, compile-time staging queries, or single-entrypoint lowering), failing closed with `ZirError::FuncOutOfBounds` if any requested root handle is out of bounds.
2. **Strictly iterative `O(V + E)` interprocedural reachability (`compute_reachable_funcs`):** Starting from the validated root set, an iterative worklist (zero native recursion) traverses every reachable function body and every nested structured region (`Lambda`, `Gamma`, `Theta`, `ElseHandle` body/arms/default arm, `ParBool`, `ParFork`, `DagSchedule`), collecting all interprocedural function edges (`ApplyTarget::Direct(FuncId)` and reachable `DynamicPatchSpec::update_lambda` handles).
3. **Dense compaction, identity fast path, and metadata/RC consistency (`tree_shake_module`, `tree_shake_with_rc`):**
   - **Identity fast path:** When every function, region, and node is reachable (`funcs_removed == 0`), `tree_shake_module` returns the module unchanged with an identity `func_remap` table (`TreeShakeStats`) without rebuilding arenas.
   - **Dense compaction:** Otherwise, all reachable `FuncId` (`0..funcs_after`), `RegionId`, `NodeId`, `ValueId`, and `ConstId` handles, flat pools (`value_pool`, `region_pool`, `else_arm_pool`), parallel tables (`node_spans`, `edge_facts` including `AliasClass::Region`), and attached metadata/plan tables (`keypaths` including `KeyStep::DynamicKey`, `remaps`, `ddg_ranks`, `patch_plans`/`splice_plans` `DynamicPatchSpec`, `par_fork_plans`, `dag_schedules` with remapped `DagSchedule.schedule_idx`, `intrinsics`, `cryptosafe_funcs`, `memoized_funcs`, `cpu_tiers`, and `tier_variants`) are densely compacted and remapped in `O(V + E)` time, while dead functions and their regions, nodes, values, constants, and metadata entries are discarded.
   - **Invariants preserved:** Every shaken module satisfies `validate_module(&shaken) == Ok(())`, preserves α-invariant BLAKE3 content addressing (`alpha_hash_module` matches an equivalently constructed minimal module and tree-shaking is idempotent: `tree_shake(tree_shake(m)) == tree_shake(m)`), and supports verified Perceus RC re-planning via `tree_shake_with_rc` (`plan_module_rc` followed by independent `verify_rc_balance`).

---

## 2. Memory Architecture and Exact Reference Counting

### 2.1 Core Theorem: Construction-Rank Acyclicity

**Theorem (Acyclicity of the Zed Value Heap):** Every Zed value is immutable once constructed, and constructing a composite value `v` references only previously constructed values `u_1, …, u_k`. Defining `rank(v) = 1 + max_i rank(u_i)` (with `rank = 0` for scalars and constants), every pointer edge `v -> u` on the Zed heap satisfies `rank(u) < rank(v)`.

**Normative Consequence:**
1. The Zed heap is **mathematically guaranteed to be a DAG**. Reference cycles between heap-allocated Zed values are unconstructible.
2. Therefore, **exact reference counting is sound and complete**: every unreachable object reaches `rc == 0` deterministically at its exact last use.
3. The Zed runtime has **no tracing garbage collector**, **no cycle collector**, and **no stop-the-world GC pauses**.

> **Note (Rationale):** Cyclic graphs (such as compiler CFGs, social graphs, or doubly linked meshes) are represented explicitly in Zed using dense **arenas and ID-tables** (Section 2.6). Because edges inside an arena are integer indices (`u32`) rather than heap pointers, the arena itself is a single acyclic value reclaimed in `O(1)` when its reference count hits zero. Post-`v0.0.1` **Option A** (pure collection/graph-scoped backlinks with Perceus reader tracking and wave-scoped QSBR reclamation, [`docs/TODO.md` §13](../../docs/TODO.md)) extends this value-typed arena model with ergonomic cursor traversal while preserving strict heap-pointer acyclicity and zero GC.

### 2.2 Static Lifetime Plan and Uncounted Read-Only Data

1. **Static read-only data (`RO-data`):** Compile-time constant heap structures (string literals, constant arrays, constant tables, immutable closure code descriptors) are placed in read-only static memory with an **immortal sentinel reference count** (`RC_FRAME_IMMORTAL = u64::MAX`, signed `-1`). `Dup` and `Drop` treat sentinel headers as no-ops—never writing to read-only pages and avoiding cache-line bouncing across threads.
2. **Unified readiness and release count:** In dataflow execution, a node's output edge count simultaneously governs scheduler readiness and memory lifetime: each consumer decrements the producer's remaining-consumer count as it finishes reading, unifying synchronization and deallocation.

### 2.3 DAG-Postorder Release Semantics

**Normative:** Deallocation and resource release strictly follow **DAG consumer postorder**, never arbitrary call-stack LIFO order:

1. A value `x` is released **immediately after its last operational use**, even if the lexical block or function frame has not returned.
2. If value `a` holds or depends on value `b` (e.g., a database statement `stmt` referencing a connection `db`), `a` is **guaranteed** to be released before `b`, because `a` holds a live reference count on `b` until `a`'s own release completes.
3. **Port and resource teardown:** Any value whose type carries a release function (files, sockets, handles, tokens, child processes; see [06-ffi-and-interoperability.md](./06-ffi-and-interoperability.md)) executes its release deterministically at last use in this exact DAG order.

### 2.4 Perceus Exact RC, Borrow Inference, and In-Place Reuse

**Normative:** `zed-zir` computes and verifies a complete static Perceus memory plan (`ModuleRcPlan`) before codegen:

| Pass | Module | Complexity | Function |
|---|---|---|---|
| **Backward Liveness** | `zed-zir::rc_liveness` | `O(V + E)` | Iterative backward demand analysis locating exact `LastUseSite` for every `ValueId` in every region and branch arm. |
| **Borrow Inference** | `zed-zir::rc_borrow` | `O(V + E)` | Interprocedural and intra-region inference determining which parameters are read-only (`OwnershipMode::Borrowed`) vs. consumed (`OwnershipMode::Owned`), eliminating caller `Dup` + callee `Drop` pairs. |
| **Exact RC & Reuse Planning** | `zed-zir::rc_insert`, `zed-zir::rc_reuse` | `O(V + E)` | Inserts minimal `RcOp::{Dup, Drop, TryReuse}` on `HeapRc` and `Mixed` values (zero ops on `UnboxedScalar`). Pairs last-use `Drop`s with subsequent allocations of matching `ReuseLayout` / `ReuseSizeClass` to emit in-place `TryReuse`. |
| **Balance Verifier** | `zed-zir::rc_verify` | `O(V + E)` | Independently checks ownership conservation across every branch arm, `Theta` loop back-edge, `ElseHandle` path, and function return; rejects any unbalanced plan before codegen. |

**In-place reuse semantics (`TryReuse`):** At runtime, if a dropped heap object has `rc == 1` (unique owner), `TryReuse` retains the backing allocation, drops its overwritten child fields, and initializes the new object directly in that slot—turning purely functional updates (such as list/tree/record updates and functional map pipelines) into **zero-allocation in-place mutation** without exposing mutability in the language. Where `rc > 1`, `TryReuse` decrements `rc` and allocates a fresh slot normally.

**Static reuse specialization:** When `AliasClass::Unique` is statically proved across all callers (via borrow/uniqueness analysis), the runtime `rc == 1` branch is elided completely into unconditional in-place overwrite.

#### 2.4.1 Outcome-Conditioned Argument Restitution

**Normative:** Standard Perceus borrow/consume summaries force a conservative caller `Dup` whenever a fallible callee consumes a value on its success arm (`TryReuse` in place) while returning a failure atom on its error arm (`xs.patch(d) else #missing -> xs`, `xs.splice(e) else #outOfBounds -> xs`, `m[k] <- v else #notFound -> m`). To preserve `rc == 1` in-place reuse across fallible operations without paying a speculative `Dup`:

1. **Polynomial per-outcome tracking (`O(P · (V + E))`):** `zed-zir::rc_borrow` and `zed-zir::rc_insert` solve independent two-point per-parameter rows (`present_p < spent_p`) over `(stmt, return_discriminant)` — explicitly forbidding `2^P` subset enumeration — to compute per-return-discriminant **untouched-parameter masks** across `ElseHandle` and `Gamma` regions.
2. **Ownership restitution on failure:** When a callee's signature publishes an `rc_outcomes` summary proving parameter `p` is untouched along failure discriminant `#err`, the caller moves `p` into the callee at `rc == 1` with **zero `Dup`**. On the success path, the callee consumes `p` (unlocking in-place `TryReuse`); on the `#err` path, ownership of `p` is **restituted** unchanged to the caller's `else #err -> ...` arm.
3. **Interface publication & verification:** Complete ZIR unit interfaces publish `rc_outcomes` alongside `OwnershipMode`, and `zed-zir::rc_verify` / `zed-verify` independently check exact per-discriminant ownership conservation before codegen.

#### 2.4.2 Field Takes From Dying Aggregates (Residual Shells)

**Normative:** Updating one refcounted field inside a uniquely owned struct (`state' = state with { map = state.map.patch(delta) }`) must not retain an extra reference count on `state.map` while constructing `state'`:

1. **Flattened ownership-slot masks:** Every `ZirType::Record` / struct descriptor flattens nested refcounted fields into contiguous `ownership_slots: u32` bitmasks (scalar fields and union discriminants carry zero ownership bits).
2. **`DismantleTake` and `DropResidual`:** On a dying owned aggregate, `DismantleTake(agg, slot_range)` moves the projected refcounted field out at `rc == 1` into the update pipeline, leaving a **residual shell** whose bitmask records only the remaining sibling slots (inline scalar fields and discriminants remain readable without copying). On scope exit or error unwinding, `DropResidual(agg, remaining_mask)` drops strictly the un-taken slots.
3. **Composition with restitution:** Combining `DismantleTake` with outcome-conditioned argument restitution (§2.4.1) refills the taken slot in the residual shell on a fallible operation's error path with **zero `Dup`**. `zed-zir::rc_verify` checks exact per-slot ownership conservation across every branch and `ElseHandle` arm.

#### 2.4.3 Value-Hole TRMC and Frame Callables (`REFCOUNT_FRAME`)

**Normative:**

1. **Value-Hole Tail Recursion Modulo Constructor (`zed-zir::trmc`):** Running prior to RC insertion alongside dominator contification (`zed-zir::contify`), `zed-zir::trmc` lowers self-recursive constructor-tail functions over `mu`-types (such as recursive list/tree `map`, `filter`, and AST rewriters) into `Theta` loops threading an output-slot address (`hole: ptr(Ret)`) into freshly allocated zero-filled cells (`box_alloc_zeroed`). Because null child pointers are defined as RC drop no-ops, partially populated constructor trees remain unconditionally drop-safe on early failure or abort while executing in `O(1)` call-stack space.
2. **Frame Callables (`REFCOUNT_FRAME`):** A post-RC greatest-fixpoint escape pass publishes a 64-bit `nonescaping_fn_params` bitmask in every complete ZIR interface. Closures flowing exclusively into non-escaping callee parameter positions allocate directly in the caller's stack frame with the sentinel refcount header `REFCOUNT_FRAME = -1` (`u64::MAX`, matching `RC_FRAME_IMMORTAL` and excluded from the `RC_ATOMIC_BIT` check). `Dup` and `Drop` treat `REFCOUNT_FRAME` as no-ops and `TryReuse` evaluates `rc == 1` as false, preserving an identical closure ABI for both heap and stack closures without polymorphic closure wrappers (independently verified by `zed-zir::rc_verify`).

### 2.5 Parallel Reference Counts

**Normative:** Objects that never cross a parallel fork or inter-thread share point use **non-atomic** reference count increments/decrements (zero `lock xadd` / `ldxr` overhead).

1. **Share-point escape analysis:** The compiler marks every allocation that may cross an admitted parallel fork (`ParFork`, `ParBool`, speculative `SpeculativeSelect` arms), coarsened static chunk boundary (`DagSchedule`), work-stealing steal point, or actor/stream channel boundary as `Shareable`. Operands, `&&&`/`|||` terms, and `if`/`match` arms whose static work falls below the fork quantum (`ForkMode::Inline`, see [05-runtime-and-parallelism.md §3.5](./05-runtime-and-parallelism.md#35-static-operand-level-fork-point-planning-speculative-branching-and-coarsened-sub-dag-chunk-scheduling)) never emit a fork boundary and keep zero-overhead non-atomic RC.
2. **Thread-local vs. shared fast path:**
   - Unshared objects update `rc` with ordinary non-atomic integer instructions.
   - When an object first crosses a share point (or is statically marked `Shareable`), its header transitions to atomic mode (biased/atomic bit in `RcHeader`), using relaxed increments and release-acquire decrements (`Acquire` fence on `rc == 0` before deallocation).
   - High-fanout read-only shared objects (e.g., broadcast lookup tables across a parallel `fam`) use deferred/batched count transfers at fork/join boundaries rather than per-element atomic traffic.

### 2.6 Cyclic Data via Arenas and ID-Tables

Graphs, ASTs, parent-pointer trees, and cyclic state machines are represented as immutable or uniquely-updated arenas (`[Node]` or `Map(Id, Node)`) addressed by compact integer handles. Because handles are `UnboxedScalar` values:
- Creating cycles of handles introduces zero heap reference cycles.
- Dropping the arena drops all nodes together in linear time.
- Updating a unique arena mutates its dense backing slab in place via Perceus uniqueness.

### 2.7 Pebble-Game Graph Separators and Retention Windows

1. **Pebble-game scheduling:** For pure DAG regions with multiple independent sub-computations, the compiler orders evaluations using pebble-game separator heuristics (preferring subtrees with smaller live-cut memory footprints first) so intermediate buffers are reclaimed before sibling allocations begin.
2. **Generation retention windows:** For generational computations (see [04-generations-and-recursion.md](../03-core-calculus-and-semantics/04-generations-and-recursion.md)), the compiler statically determines the maximum lookback `k` referenced via `w::frames[-j]` (`1 <= j <= k`) and allocates a bounded ring buffer of exactly `k + 1` frame slots. Older frames are dropped immediately upon advancing the generation counter.
3. **Stored-collection opt-out:** A collection explicitly stored into a persistent history or output does not pin unrelated fields of its originating frame; the compiler projects and retains only the escaped sub-values.

### 2.8 Zero-Copy Updates and Persistent Augmented Join-Trees (`splice` Waves)

**Normative:** Sequence and map updates follow a two-regime cost guarantee:

| Regime | Backing Representation | Work | Parallel Span | When Chosen |
|---|---|---|---|---|
| **Unique Single-Pass / Flat Rebuild** | Contiguous flat array / dense slab | `O(1)` in-place point write or `O(n + k)` flat bulk pass | `O(1)` or `O(log n)` | Value is uniquely owned (`rc == 1`) or update density `q / n` exceeds the rebuild crossover. |
| **Persistent Count-Annotated Join-Tree (PAM / FingerTree)** | Weight-balanced / AVL join-tree augmented with subtree counts and monoidal summaries | `O(k + q log(n / q + 1))` for a batch of `q` edits totaling `k` inserted elements | `O(log n · log q + r)` (where `r` is max single-splice span) | Shared value (`rc > 1`) with sparse/batched `splice` waves (`q << n`), or incremental stream deltas requiring structural sharing. |

Unchanged subtrees are shared at zero copy cost, and the compiler chooses between flat and tree representations automatically using the cost model in [05-runtime-and-parallelism.md](./05-runtime-and-parallelism.md). Across `FlatMap`, `PMap`, `PVec`, and `PAM`, `zed-rt` dispatches unique-owner (`RC == 1`) in-place mutation fast paths (`#142`), while `zed-check` lowers direct-array `.first`/`.last` (`O(1)`, `0 B`), `.fold` (`0 B`), `StrJoin`, and pure `.flatMap` (`O(N)` `ArrayPush`, `#138`/`#144`) without intermediate sequence materialization.

### 2.9 Iterative Deallocation, Heartbeat Retire Queue, and `EXIT-nofree`

**Normative:**

1. **Zero stack overflow on deep drop (Zero-Allocation Intrusive `DropQueue`):** Dropping a deeply nested structure (e.g., a 10-million-element linked structure or deep rope) **must** execute in `O(1)` call-stack space without heap allocation (`zed-rt::heap`). Recursive destructors on the native call stack are forbidden:
   - Layout descriptors mark whether a type lies on a recursive cycle (`layoutOnCycle`); acyclic layouts bypass the queue completely with zero overhead.
   - For recursive layouts, once an object's `rc` reaches `0` (exclusively owned), teardown repurposes the dead `rc` header word directly as an intrusive singly-linked next pointer — **strictly zero heap allocation**, guaranteeing 100% OOM safety including Step 2 stop-release walks.
   - Heterogeneous mutual recursion nests a stack-allocated `DropQueue.outer` pointer bounded strictly by the number of distinct teardown kinds (never value depth).
2. **Amortized heartbeat retire queue:** When dropping a large root whose transitive deallocation exceeds one scheduling quantum, the runtime places the root's children onto a per-worker retire queue drained incrementally at scheduler heartbeat intervals (~100 µs) or under memory-budget backpressure (`LimitTracker`), preventing latency spikes in interactive and streaming programs.
3. **`EXIT-nofree`:** At normal exit of an optimized standalone executable, after all values whose types carry explicit release functions (ports, FFI resources, tokens) have completed their DAG-postorder releases, pure heap memory with no release functions is **not walked or freed**; the operating system reclaims the process address space in `O(1)`.
4. **Leak-counting test builds:** Under `zedc test` and differential verification harnesses, `EXIT-nofree` is disabled; `RtHeap` runs full teardown and asserts `live_objects == 0 && live_bytes == 0` via `RtStats`, failing the test immediately on any reference-count leak.

### 2.10 Bump Regions and Sparse-Set Packed Slabs

For allocator-heavy inner phases and runtime object storage, `zed-rt` uses two specialized backing strategies beneath `RtHeap`:

1. **Bump regions:** Ephemeral phase-local allocations whose escape analysis proves none survive the enclosing region are allocated sequentially from a contiguous bump slab and freed in `O(1)` by resetting the bump pointer at region exit.
2. **Sparse-set packed slabs:** Long-lived homogeneous fixed-size objects use power-of-two aligned slab chunks with:
   - **Lazy high-water mark:** New pages are initialized on demand up to peak occupancy.
   - **Generational stale-ID protection:** Arena/slab handles in debug and checked modes embed a generation tag to catch stale references immediately.
   - **Power-of-two chunk chaining:** Slabs grow via doubling chunks without moving existing live objects (preserving pointer stability).
   - **Remote free lists:** Cross-thread frees push onto a lock-free per-slab remote free list drained locally by the owning thread on refill, avoiding global allocator contention.

### 2.11 `@preallocated`, `preallocated` Mode, and Bounded Parallel Stacks

**Normative:** For hard real-time, embedded, and safety-critical scopes:

1. **`@preallocated` / `preallocated` mode:** Every allocation inside a `@preallocated` definition or module built in `preallocated` mode must have a statically provable upper bound computed by the compiler from `@total` bounds and `zed-domains` size intervals. The runtime reserves the exact worst-case slab/arena memory before entry; dynamic OS allocation (`malloc`/`mmap`) is forbidden inside the region.
2. **Blumofe-Leiserson parallel stack bound:** Under work-stealing execution on `p` workers, total active stack space is strictly bounded by `p · S_1`, where `S_1` is the maximum sequential call-stack depth of the computation. Combined with static per-frame sizes, `@preallocated` proves an exact upper bound on combined heap + stack bytes.

### 2.12 `@stack(#explicit)` / `@stack(bytes: b)` and Overflow Diagnosis

**Normative:**

1. **Explicit stack budgets:** Functions or entry points may declare `@stack(bytes: b)` (enforcing a static/runtime byte cap `b`) or `@stack(#explicit)` (requiring all recursion exceeding constant frame depth to either contify to a `Theta` loop or run on an explicit heap-backed work stack checked against the memory limit).
2. **Deterministic overflow diagnosis:** Every runtime thread is given a guarded stack (`DEFAULT_STACK_LIMIT` or `main` stack budget) plus an OS alternate signal stack (`sigaltstack` with `SA_ONSTACK`). On native stack overflow (`SIGSEGV` hitting the guard page), the signal handler runs safely on the alternate stack, identifies the offending frame/recursion cycle, hands off to the stop-release protocol (see [06-ffi-and-interoperability.md](./06-ffi-and-interoperability.md)), emits a crisp stack-overflow diagnostic with source lines, and exits with status 3.

### 2.13 `@cryptosafe` Secret Wiping and Memory Hardening

**Normative:** Values marked `@cryptosafe` (or carrying the `#secret` security facet; see [04-facets-units-and-security.md](../04-type-system-and-verification/04-facets-units-and-security.md)) obey strict memory-lifetime hardening in addition to constant-time execution ([04-codegen-and-targets.md](./04-codegen-and-targets.md)):

1. **Guaranteed zeroization (`zed_wipe`):** Every drop, reuse, or region exit of a `@cryptosafe` buffer overwrites its entire allocated extent (including alignment padding) via a volatile memory write followed by a full compiler/hardware memory barrier (`zed_wipe`), which the optimizer is forbidden to dead-store-eliminate.
2. **Page locking and dump exclusion:** Heap slabs backing `@cryptosafe` values are allocated on dedicated locked pages configured with:
   - `mlock` (prevents paging secrets to swap),
   - `MADV_DONTDUMP` (excludes pages from core dumps),
   - `MADV_WIPEONFORK` (zeroes pages automatically in any forked child process).
3. **Locked trampoline stack and register scrub:** Entering a `@cryptosafe` boundary switches onto a dedicated locked trampoline stack (verified resident via `mincore` at setup). Before returning to ordinary code, the trampoline epilogue:
   - wipes the entire used portion of the trampoline stack with `zed_wipe`,
   - zeroes all caller-saved and callee-saved scratch GPRs, vector/SIMD registers (`xmm`/`ymm`/`zmm` on x86-64; `v0`–`v31` on AArch64), and arithmetic condition flags (`RFLAGS` / `NZCV`), leaving only the declared non-secret return value (if any) intact.

---

## 3. Compiler-Derived Safe Domain & Pointer Niche Unboxing and Memory Guarantees

### 3.1 Compiler-Derived Safe Domain and Pointer Niches

**Normative:** Because failure-as-data unions (`T | #atom_1 | ... | #atom_k`) are ubiquitous across Zed collections, parsers, and ports, the compiler derives single-register **niche-unboxed representations** strictly from verified `EdgeFact.domain` summaries and `CarrierMask` — achieving zero-tag overhead with **100% soundness and zero `unsafe` user niche traits**:

| Union Pattern | Internal Low-ZIR / Register Representation | Niche Bit Encoding |
|---|---|---|
| `int[0..=i64::MAX] \| #a_1 \| ... \| #a_k` | Single `I64` register (`NichedI64`) | Non-negative `0..=i64::MAX` encodes the integer payload; negative sentinels `-1, -2, ..., -k` encode the `k` bare atoms. |
| `HeapRc \| #a_1 \| ... \| #a_k` (`k <= 7`) | Single `I64` pointer register (`NichedPtr`) | Valid 8-byte-aligned non-null `RtHeap` pointer encodes the heap payload; `0` and low-tag patterns `0b001..0b111` encode up to 7 bare atoms (zero heap allocation, `rc` ops skipped on sentinel tags). |
| `f64[nonNaN] \| #atom` | Single `F64` register (`NichedF64`) | Canonical quiet NaN bit pattern (`CANON_F64_NAN_BITS`) encodes `#atom`; all non-NaN IEEE bit patterns encode the float payload. |
| `#tag(T)` (sole-constructor singleton-payload atom wrapper) | Bare `T` representation (`UnboxedSingleton`) | Tag is statically unique and erased completely (`0` tag bits, `0` heap wrapper bytes), giving zero-cost nominal distinctness (`type UserId = #userId(int);`). |

1. **Zero user `unsafe` involvement:** Niche availability is proved exclusively by `zed-domains` and `zed-types` (never trusted from user-written bit-pattern traits).
2. **ABI boundary preservation:** Niche unboxing is strictly an internal SSA / calling-convention optimization; external `@export("c")` / `@foreign` FFI boundaries and generic 16-byte `Word` runtime ABI entrypoints continue to materialize standard 16-byte `(tag, payload)` `Word` or C11 union layouts deterministically.
3. **Inline `SmallString` / `SmallBytes` (`0..=20` bytes) and flat unboxed collections (`FlatI64`, `FlatF64`, `FlatMap`):** Short UTF-8 strings and byte slices of length `0..=20` bytes store inline without heap allocation or Perceus RC traffic, while homogeneous numeric arrays and maps lower to contiguous unboxed `FlatI64`, `FlatF64`, and `FlatMap` carriers with inline element fast paths and identical value semantics.

### 3.2 Summary of Memory Guarantees

| Property | Mechanism | Overhead / Complexity |
|---|---|---|
| Memory safety without GC pauses | Construction-rank acyclicity + exact RC | Zero tracing, zero cycle collector |
| Zero RC on scalars & literals | `ValueRepr::UnboxedScalar` + immortal `RO-data` sentinel | `0` instructions |
| Functional updates in place | Perceus `Dup`/`Drop`/`TryReuse`, outcome-conditioned restitution, residual-shell field takes, Value-Hole TRMC, and `REFCOUNT_FRAME` stack closures | `O(1)` in-place mutation when `rc == 1`; zero speculative `Dup` on fallible updates |
| Deep drop stack safety | Zero-allocation intrusive `DropQueue` (cyclic layouts only) + amortized heartbeat retire queue | `O(1)` call stack, zero heap allocation (OOM-safe) |
| Parallel RC scalability | Share-point escape analysis (non-atomic local, atomic/deferred shared) | Zero atomics on thread-local data |
| Cryptographic secret hygiene | `zed_wipe` + `mlock`/`MADV_DONTDUMP`/`MADV_WIPEONFORK` + locked trampoline | Bounded to `@cryptosafe` regions only |
| Leak verification | `RtStats` zero-balance assertion in `zedc test` | Zero overhead in release (`EXIT-nofree`) |
