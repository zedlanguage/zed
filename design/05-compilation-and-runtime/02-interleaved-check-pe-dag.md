# 5.2 Interleaved Check–PE Compilation DAG, Staging, and Totality

This chapter specifies Zed's **fact-level interleaved checking and partial-evaluation compilation DAG** (`zed-stage`), the **zero-duplication PE-blocker barrier**, the **unified `mix` partial evaluator and staging system**, and the **`@total` (plus planned post-`v0.0.1` `--total` CLI flag) termination and resource-bound framework**.

---

## 1. Why Linear Compilation Pipelines Fail

In Zed, static types, array dimensions, physical-unit exponents, record layouts, computed type aliases (`type Name = q.T`), and compile-time guard arms (`match target.os { #linux -> ..., _ -> ... }`) can depend on values produced by ordinary pure Zed expressions evaluated at compile time.

1. **Why pure `Check -> PE` fails:** Type checking a definition `D` that references `type Schema = parseSchema(pinnedFile)` or `[f64] with length(N)` cannot complete until `parseSchema(pinnedFile)` or `N` has been partially evaluated.
2. **Why pure `PE -> Check` fails:** Partially evaluating an expression `E` cannot safely begin until `E`'s names are resolved, its callee overloads are dispatched, its purity and totality are verified, and its types/domains are checked.

**Normative:** Zed resolves this mutual dependency not by speculative multi-pass re-checking, nor by ad-hoc macro expansion, but by scheduling **fine-grained fact nodes** in a single **interleaved `CompileDag`** (`zed-stage::dag`) governed by a **zero-duplication PE-blocker barrier** (`zed-stage::pe_barrier`).

---

## 2. Fact-Level Interleaved `CompileDag`

### 2.1 Fact Nodes and Node Classes

Instead of treating an entire module or compilation unit as one monolithic pass, the compiler decomposes every unit into individual `CompileNode` facts (`CompileNodeId(u32)`):

| `CompileNodeKind` | `NodeClass` | Purpose |
|---|---|---|
| `ResolveDef`, `ElabSig`, `ElabBody` | `Once` | Name resolution, signature elaboration, and AST-to-`PreSpecZir` lowering for a single definition. |
| `CheckType`, `InferDomain`, `NarrowBranch` | `Iterable` | Monotone set-theoretic type checking, `zed-domains` abstract interpretation, and branch occurrence narrowing. |
| `Effects`, `TaintSummary`, `CapabilitySummary`, `FacetSummary` | `Iterable` | Per-specialization (`CanonicalSpecId`) monotone external-effect (`readsExternal`/`writesExternal`), taint, capability-grant, and facet summary fixpoints over **live (non-pruned) edges only**, blocked behind upstream `PeOutcome` specialization/pruning quiescence. |
| `PeEval`, `PeSpecialize`, `EvalTypeExpr` | `Once` | Metered partial evaluation (`mix`) of a pure expression, call-site polyvariant callee specialization (with post-fold canonical deduplication), or computed type `type Name = q.T`. |
| `GuardSelect` | `Once` | Evaluates a compile-time branch condition and prunes unreachable dead arms from the DAG. |
| `Residualize`, `RcPlan`, `VerifyUnit` | `Once` | Emits `ResidualZir`, runs Perceus RC planning/verification, and seals the unit for optimization/codegen. |

**Normative Distinction (`NodeClass`):**
- **`Once` nodes** execute at most once when all their upstream inputs are final.
- **`Iterable` nodes** belong to monotone lattice fixpoint computations (e.g., mutually recursive types or domain summaries) and may iterate within a Bourdoncle Weak Topological Ordering (WTO) SCC until convergence.

### 2.2 Edge Taxonomy

Every directed edge `(u -> v, kind)` in `CompileDag` carries one of four normative `EdgeKind` labels:

| `EdgeKind` | Direction | Semantics |
|---|---|---|
| `HardDep` | Producer `u` -> Consumer `v` | Structural dependency: `v` cannot begin until `u` reaches `NodeStatus::Done`. |
| `PePrecondition` | Check fact `u` -> PE node `v` | `v` may not evaluate until `u` proves `v`'s types, overloads, and purity are valid. |
| `PeOutcome` | PE node `u` -> Check/Type/Guard node `v` | Concrete compile-time value or computed type produced by `u` feeds directly into checking `v`. |
| `DynamicDemand` | Discovered at check/PE time | Added monotonically during execution when checking a node discovers a previously unscheduled dependency (e.g., resolving a UFCS method, computed type, or callee body needed for specialization). |

### 2.3 Zero-Duplication PE-Blocker Barrier

**Normative:** The scheduler (`PeBarrierScheduler`) guarantees that **no Check node ever executes speculatively before its upstream PE facts are resolved**, eliminating wasted duplicate type checking:

1. **Per-node state:** Every node `v` tracks three integer/boolean counters maintained incrementally in `O(deg(v))`:
   - `unresolved_deps`: count of unfinished incoming edges,
   - `is_pe_node`: `true` iff `v` is a `PeEval`, `PeSpecialize`, `EvalTypeExpr`, or `GuardSelect` node,
   - `pe_dirty_preds`: count of unfinished upstream PE nodes reachable along incoming paths to `v`.
2. **Strict dual-queue priority:** Ready nodes (`unresolved_deps == 0`) enter two priority queues:
   - `ready_pe_q` (all ready nodes with `is_pe_node == true`),
   - `ready_check_q` (all ready non-PE nodes with `pe_dirty_preds == 0`).
   The scheduler **always drains `ready_pe_q` before popping from `ready_check_q`**.
3. **Barrier invariant:** Any non-PE node `v` with `pe_dirty_preds > 0` is blocked at the PE barrier until every upstream PE dependency completes and publishes its exact value/type. Consequently, `v` runs **once** on final post-PE facts (or iterates strictly inside its pure `Iterable` WTO SCC).

### 2.4 `O(V + E)` Dynamic `Check -> PE` Promotion

When a `Check` node discovers mid-analysis that a subexpression `e` must be known concretely at compile time (for example, `e` appears as an array length facet, a unit exponent, a `GuardSelect` predicate, or a `@const` argument):

1. The checker emits a `DynamicDemand` request to `PeBarrierScheduler`.
2. The scheduler walks the reverse dependency cone of `e` in `O(V_cone + E_cone)` time, marks unvisited pure producer nodes with `is_pe_node = true`, increments `pe_dirty_preds` on downstream waiting Check nodes, and enqueues newly ready PE roots onto `ready_pe_q`.
3. Already-completed `Once` nodes outside the promoted cone are **never re-executed**.

### 2.5 `GuardSelect` Dead-Arm Pruning and Reachability-Gated Fact Exclusion

When a compile-time conditional, `match`, `else #atom -> d` handler, short-circuit Boolean operator (`&&`, `||`, `implies`), or guarded loop condition evaluates via `PeEval` or static domain/occurrence narrowing to a known branch decision (proving branch $`B_i`$ unreachable, $`\Gamma \vdash g_i \equiv \bot`$, i.e., `NodeStatus::Pruned` or `Bottom`-narrowed entry):

1. The `GuardSelect` node selects the live arm(s) and marks all statically unreachable arms `NodeStatus::Pruned`.
2. **All edges originating strictly inside pruned arms are severed immediately** — including control/value dependencies **and** every outgoing external-effect (`readsExternal`, `writesExternal`), `taint`, `inexact`/`precision`, capability `grants` (`port(...)`, `store(...)`, `foreign(...)`), `mustConsume`, failure-atom bubbling, and user facet edge — decrementing `unresolved_deps` and `pe_dirty_preds` on the join node immediately.
3. **Universal Dead-Branch Fact Exclusion (Normative):** For every monotone fact, effect, taint, capability, or facet summary lattice $\mathcal{L}$, a control-flow split $S$ with live condition/scrutinee $c$ and arms $`B_1, \dots, B_k`$ propagates **exclusively** from the condition and statically reachable arms:
   ```math
   \text{Fact}(S) = \text{Fact}(c) \;\sqcup\; \bigsqcup_{\substack{i \in \lbrace 1..k \rbrace \\ B_i \text{ not pruned}}} \text{Fact}(B_i)
   ```
   A function, block, or expression that conditionally performs an external read/write, produces a taint, or requires a capability grant inside a statically excluded branch **does not** inherit that effect, taint, capability, or facet into the surrounding context.
4. **Normative exceptions and boundary rules:**
   - **Condition evaluation preserved (and parallel `&&&`/`|||` symmetry):** Facts and effects inside the guard expression $c$ itself always propagate whenever $c$ executes (e.g., `if (readFlag() && false)` still inherits `readsExternal` from `readFlag()`, whereas `if (false && readFlag())` statically excludes `readFlag()` per the sequential short-circuit truth table). For parallel temporal short-circuit operators `&&&` and `|||` ([Values and Equality §2.6](../03-core-calculus-and-semantics/02-values-and-equality-part2.md#parallel-temporal-short-circuit-operators--and-)), absorbing constants act **symmetrically** across all positions: if **any** operand in `e_1 &&& ... &&& e_k` is statically proved `false` (or `true` in `|||`), **every** sibling operand (left or right) is pruned by `GuardSelect`, excluding its facts, taints, and order-independent reads completely.
   - **`@cryptosafe` secret-condition rule:** Inside a `@cryptosafe` function, a branch whose condition carries secret taint is lowered to branch-free `ctselect` evaluating **all** arms and is therefore **never** treated as statically excluded unless the condition itself is a non-secret compile-time constant (`BindingTime::Static`).
   - **Form 0 dead-block interaction (`E_DEAD_EFFECTLESS_BLOCK`):** Unconditionally effectless Form 0 blocks (containing no external write or loop/stream effect on any syntactic branch) remain statically rejected (`E_DEAD_EFFECTLESS_BLOCK`). In contrast, when `GuardSelect` or call-site specialization prunes the effectful branch of a well-formed conditional (`if (DEBUG) { m.stdout <- msg; };` or `maybeLog(false)`), the specialized site elides cleanly to a pure no-op (`writesExternal = false`) without retroactively triggering `E_DEAD_EFFECTLESS_BLOCK` on the callee or guard.
5. **Typed conditional compilation & dead-runtime pruning:** Code inside `NodeStatus::Pruned` arms is **not** type-checked for target-unavailable ports, foreign structs, capability grants, or incompatible branch types — giving Zed clean, typed conditional compilation without a text preprocessor. Passing `--single-core`, `--no-threads`, or `--freestanding` folds the corresponding `S0` `TargetSpec` fields and prunes unreachable thread-pool, scheduler, and OS-adapter branches to `0` bytes.

### 2.6 WTO Iterable SCCs vs. Wait-SCC Cycle Refusal

**Normative:** Cycles in `CompileDag` are partitioned strictly into two classes:

1. **Purely `Iterable` SCCs:** Strongly connected components containing **only** `Iterable` nodes and `HardDep` edges (e.g., mutually recursive type checking or recursive `zed-domains` interval inference) are valid. The scheduler decomposes them via **Bourdoncle Weak Topological Ordering (WTO)** (`zed_ds::wto`) and iterates with widening until a sound post-fixpoint is reached.
2. **Wait-SCC Cycle Refusal:** Any cycle containing at least one `Once` node, `PePrecondition` edge, or `PeOutcome` edge (for instance, a type whose size depends on partially evaluating a function whose signature depends on that same type) is illegal. Tarjan's `O(V + E)` SCC algorithm (`zed_ds::tarjan_scc`) detects the exact minimal cycle and refuses compilation deterministically with a structured `CycleWitness` listing every participating definition and edge kind.

### 2.7 `PreSpecZir` (`::zir`) vs. `ResidualZir` (`::residual`)

| Artifact | Crate Type | Inspection Surface | Contents |
|---|---|---|---|
| **`PreSpecZir`** | `zed_zir::ZirModule` (pre-PE) | `f::zir` (compile-time only) | Fully type-checked, α-invariant RVSDG before partial evaluation and dead-arm specialization. Preserves generic/polymorphic structure and explicit `EdgeFact`s. |
| **`ResidualZir`** | `zed_stage::ResidualZir` + `StageSideTable` | `f::residual` (compile-time only) | Specialized RVSDG after `mix` constant folding, `GuardSelect` pruning, finite-domain specialization, and constant `EdgeFact` tightening (`const_to_edge_fact`). Handed to `zed-opt`, `zed-zir::rc_insert`, and `zed-codegen`. |

### 2.8 Six-Layer Workspace Placement

The interleaved pipeline obeys Zed's strict acyclic 6-layer crate DAG ([RUST_STANDARDS.md](../../RUST_STANDARDS.md)):

- **Layer 2 (`zed-check`):** Exposes barrier-aware per-node check entry points (`CheckOutcome`) and elaborates checked expressions into `PreSpecZir`. Does **not** depend on `zed-stage`.
- **Layer 3 (`zed-stage`):** Owns `CompileDag`, `PeBarrierScheduler`, metered compile-time evaluation (`mix`), `StageLimits`, and `ResidualZir` builder. Calls into `zed-check` through the `DagExecutor` trait.
- **Layer 4 (`zed-driver`):** Wires multi-unit source loading, `@hash` dependency resolution, `CompileDag` orchestration, incremental artifact caching, and downstream `zed-opt` / `zed-verify` / `zed-codegen` dispatch.

### 2.9 Deterministic Parallel Scheduling of Disjoint Ready `Once` Cones

**Normative:** Because `CompileDag` fact nodes are pure and content-addressed, disjoint ready `Once` cones (independent `CheckType`, `PeEval`, `PeSpecialize`, `ElabBody`, and `Residualize` nodes whose upstream dependencies are finalized and `pe_dirty_preds == 0` where applicable) MAY execute concurrently across Zed's heartbeat work-stealing workers:

1. **Deterministic waiter lists and cycle-waiter deadlock freedom:** Whenever a worker discovers a `DynamicDemand` edge to an in-flight `Once` node, it registers on that node's deterministic waiter list and yields back to the scheduler rather than blocking an OS thread. Any cycle across `Once` / `PePrecondition` / `PeOutcome` edges is detected cleanly without thread deadlock and reported via the exact Tarjan `CycleWitness` of §2.6.
2. **Strict `1`-thread == `N`-thread bit-identity:** Worker results merge back into `CompileDag` in canonical topological `(unit_id, def_id, node_id)` order rather than worker completion order. Compiling with `1` worker thread and with `N` worker threads MUST yield **bit-for-bit identical** `PreSpecZir`, `ResidualZir`, BLAKE3 digests, and sorted `DiagBag` output.

### 2.10 Call-Site Polyvariant Specialization, Canonical Post-Fold Deduplication, and Quiescent Fact-Wave Propagation

**Normative.** Because whether a branch is statically unreachable (and thus whether `readsExternal`, `writesExternal`, `taint`, capability grants, or other facts/facets propagate out of a callee) frequently depends on arguments supplied at a **specific call site** — some of which only become statically known after upstream partial evaluation steps — Zed performs **call-site polyvariant specialization** directly inside the interleaved Check–PE `CompileDag` refinement loop, paired with **two-level canonical deduplication** and **quiescent dirty-node fact waves**:

#### 1. Static Call-Site Argument Summary and Relevance Projection (`SpecMask`)

At every resolved call site `f(a_1, ..., a_k)` (direct call, UFCS method call, resolved overload arrow, or statically known closure/callback invocation), each argument position $i \in \lbrace 1..k \rbrace$ carries its post-PE / post-narrowing static summary:

```text
SpecArg ::= Const(v)                -- exact compile-time constant (literal or settled PeEval outcome)
          | Refined(T, D, Phi)      -- narrowed set-theoretic type T, domain D, or facet/taint/effect Phi
                                    -- strictly sharper than f's declared parameter signature
          | Closure(g, cap_args)    -- statically known function/closure value (for higher-order effects/taints)
          | Dynamic                 -- no specialization information beyond f's declared signature
```

To prevent gratuitous cloning on irrelevant static arguments (such as `add(1, 2)` vs. `add(3, 4)`), the compiler computes an $O(V + E)$ backward **specialization relevance mask** $\text{SpecMask}(f) \subseteq \lbrace 1..k \rbrace$ as a monotone reachability fixpoint over the call graph. Parameter $`p_i \in \text{SpecMask}(f)`$ iff $`p_i`$ flows into at least one of:
- a branch condition, `match` scrutinee, `else` guard, short-circuit predicate, or loop guard;
- a compile-time `PeEval`, `EvalTypeExpr`, `GuardSelect`, `::` introspection, shape, or unit-exponent demand;
- a facet/taint/effect/capability/refinement-sensitive operation or indirect call target $`p_i(\dots)`$; or
- parameter position $`q_j \in \text{SpecMask}(h)`$ of a transitive callee $h$.

The call site projects its argument summary onto $\text{SpecMask}(f)$:

```math
\pi_f(\vec{\alpha})_i = \begin{cases} \alpha_i & \text{if } i \in \text{SpecMask}(f) \\ \text{Dynamic} & \text{if } i \notin \text{SpecMask}(f) \end{cases}
```

If $`\pi_f(\vec{\alpha}) = (\text{Dynamic}, \dots, \text{Dynamic})`$, no specialization is spawned: the call site targets `f`'s canonical unspecialized version directly (`CanonicalSpecId::Base(f)`), stopping specialization cleanly at the dynamic frontier.

#### 2. Transitive Downward Propagation Along the Live Reachability Graph

Whenever $`\pi_f(\vec{\alpha})`$ has at least one non-`Dynamic` component:
1. Form the pre-specialization key $`\text{SpecKey} = (\text{DefId}(f), \text{BLAKE3}(\text{DOM\_SPEC\_KEY} \parallel \pi_f(\vec{\alpha})))`$.
2. Look up $\text{SpecKey}$ in the Level-1 memo table `spec_key_map`:
   - On a **hit**, reuse the existing `PeSpecialize(f, SpecKey)` node (`CompileNodeId`) immediately with zero duplicate evaluation.
   - On a **miss**, spawn a single `PeSpecialize(f, SpecKey)` (`NodeClass::Once`, `is_pe_node = true`) node and its specialized body subgraph seeded with $`\pi_f(\vec{\alpha})`$.
3. Inside the specialized body of `f`, `PeEval`, `InferDomain`, `NarrowBranch`, and `GuardSelect` fold constants, narrow domains, and prune every statically unreachable branch (`NodeStatus::Pruned`).
4. For every **live** (non-pruned) call site `g(b_1, ..., b_m)` inside the specialized body, the newly folded/narrowed argument summary $\vec{\beta}$ is projected onto $\text{SpecMask}(g)$ and emits a `DynamicDemand` edge to `PeSpecialize(g, \pi_g(\vec{\beta}))`. Specialization therefore propagates **transitively down the call reachability graph** until reaching the dynamic frontier or an already-memoized specialization.
5. **Pruned call sites never specialize:** Calls inside `NodeStatus::Pruned` arms emit zero `DynamicDemand` edges and contribute zero callees, effects, taints, or capability grants.

#### 3. Bounded Polyvariance and Recursive Termination

To guarantee finite specialization on recursive and mutually recursive call graphs without ad-hoc heuristics:
1. **Active-stack knot-tying:** If a recursive call requests a `SpecKey` already active on its ancestor specialization chain (e.g., `countdown(n - 1, debug: false)` where `n` is `Dynamic` and `debug = false` is invariant), it ties directly to that active specialization node, forming one recursive specialized clone.
2. **Loop-invariant-preserving recursive parameter widening:** If a recursive call targets an already-active `DefId(f)` with a *varying* `Const` value in parameter $`p_i`$ (e.g., `countdown(1000, false) -> countdown(999, false)`), once recursive specialization depth exceeds the explicit deterministic bound `D_spec` (or immediately on non-finite/unproved-descent parameters unless covered by explicit bounded unfolding under `StageLimits(W, M)`), the varying parameter(s) widen to `Refined`/`Dynamic` while **invariant static parameters remain specialized** (producing one recursive `countdown[debug=false](n)` with all dead `debug` I/O pruned).
3. **Deterministic resource and clone caps:** All specialization steps and residual nodes charge against `StageLimits(W, M)` (§3.2), and a deterministic per-function specialization cap `K_spec` (default `16`, configurable in manifest) falls back cleanly to widening (`CanonicalSpecId::Base(f)`), which is always a sound over-approximation of every specialized fact/effect/taint summary.

#### 4. Two-Level Canonical Post-Fold Deduplication (`CanonicalSpecHash`)

Distinct call-site inputs frequently produce the **exact same control flow and folded code** (for example, `f(mode: 1, x)` and `f(mode: 2, x)` when `f` only tests `if (mode > 0)` and prunes the `else` arm, discarding `mode`). Zed eliminates duplicate specialized logic via two-level content addressing:

1. **Level 1 (Pre-Specialization Input Memoization):** Identical `(DefId(f), H(\pi_f(\vec{\alpha})))` keys share one `PeSpecialize` node before evaluating `f`'s body.
2. **Level 2 (Post-Fold Canonical Residual Deduplication):** Once a `PeSpecialize` node (or specialized recursive SCC $`\lbrace S_1, \dots, S_m \rbrace`$) finishes constant folding, `GuardSelect` pruning, and dead-parameter elimination into residual RVSDG ZIR $R$ with canonicalized callee references and settled summary facts $\Phi(R)$, compute its α-invariant canonical digest:
   ```math
   \text{CanonicalSpecHash}(R) = \text{BLAKE3}\big(\text{DOM\_SPEC\_RESIDUAL} \;\Vert\; \text{AlphaInvZir}(R) \;\Vert\; \text{CanonicalFacts}(R)\big)
   ```
   (using relative intra-SCC indices `SccMember(0..m)` for recursive SCCs).
   - If `SpecDedupTable[CanonicalSpecHash(R)]` already contains a `CanonicalSpecId` `C`, the newly folded duplicate body is discarded, `SpecKey` is bound directly to `C`, and every calling site targets the **single shared** `CanonicalSpecId` `C` in `ResidualZir`, `RcPlan`, `VerifyUnit`, and native codegen — guaranteeing zero duplicated specialized functions.
   - Otherwise, a new canonical `CanonicalSpecId` is minted in deterministic topological `(unit_id, def_id, canonical_call_order)` order and registered in `SpecDedupTable`.

#### 5. Quiescent Dirty-Node Fact Waves in `CompileDag`

All inferred facts, implicit external effects (`readsExternal`, `writesExternal`), `taint` summaries, capability `grants`, and user/prelude facets sit as **explicit dependency edges** in `CompileDag` gated on specialization quiescence:

1. **Barrier gating:** Every fact-summary node (`Effects(C)`, `TaintSummary(C)`, `CapabilitySummary(C)`, `FacetSummary(C, F)`) and every downstream check depending on it (`E_DEAD_EFFECTLESS_BLOCK`, taint sink checks, capability grant checks, compile-time purity checks, `::readsExternal`/`::writesExternal`/`::taint` reads) carries `PeOutcome` barrier edges from all upstream `PeSpecialize` and `GuardSelect` nodes in its reachability cone.
2. **Dirty-node wave to quiescence:**
   - `PeBarrierScheduler` drains `ready_pe_q` (`PeEval`, `GuardSelect`, `PeSpecialize`, `EvalTypeExpr`) strictly before popping from `ready_check_q`.
   - Whenever a `PeSpecialize` or `GuardSelect` node discovers new live specialized callees (`DynamicDemand`) or prunes dead arms (`NodeStatus::Pruned`), a **dirty-node wave** propagates forward in $`O(V_{\text{wave}} + E_{\text{wave}})`$: incrementing `pe_dirty_preds` on newly dependent fact/check nodes, severing pruned-arm edges immediately, and releasing `Iterable` fact SCCs only after all upstream specialization/pruning reaches **quiescence** (`pe_dirty_preds == 0` and `ready_pe_q` empty for that cone).
   - Once quiescent, each `Iterable` fact SCC solves its Bourdoncle WTO fixpoint strictly over the **live (non-pruned), post-deduplication specialized call graph**.
   - If a settled fact summary enables a newly constant downstream guard (e.g., `if (f::writesExternal)` at compile time), `Check` promotes that `GuardSelect` via `DynamicDemand`, launching a subsequent monotone wave until global quiescence. Any self-referential paradox (e.g., a function branching on its own `writesExternal` via a `Once` `GuardSelect`) is rejected deterministically by Wait-SCC cycle detection with an exact `CycleWitness` (§2.6).
3. **Incremental edit early cutoff (`DirtyConeEngine`):** Across incremental edits, `PeSpecialize` and `CanonicalSpecHash` nodes participate in `DirtyConeEngine` invalidation with early cutoff: if an edit inside `f` yields the same `CanonicalSpecHash(R)` and fact summary for specialization `C`, the dirty wave cuts off in $O(1)$ without re-checking callers.

#### 6. Formal Guarantees

- **Soundness of dead-branch exclusion:** For every runtime execution whose arguments satisfy $\vec{\alpha}$, no `NodeStatus::Pruned` arm is reachable; excluding pruned-arm effects, taints, grants, and facets is therefore a sound over-approximation of all dynamically reachable behaviors.
- **Soundness of canonical post-fold deduplication:** Unifying call sites whose specializations share an identical `CanonicalSpecHash` (α-equivalent residual ZIR and identical residual facts) preserves observational semantics, 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT`), and all static proof obligations.
- **Deterministic termination and thread-count invariance:** Under finite `StageLimits(W, M)`, clone cap `K_spec`, recursive parameter widening, and Wait-SCC cycle refusal, the interleaved specialization and dirty-node fact wave converges in finitely many steps to a unique quiescent fixpoint that is bit-identical across `1` and `N` worker threads.
- **Zero overhead on dynamic calls:** Functions with empty `SpecMask(f)` or all-`Dynamic` call sites spawn zero `PeSpecialize` nodes, perform zero cloning, and preserve the `check_executions <= 1` zero-duplication invariant.

---

## 3. Staging, Binding-Time Analysis, and Unified `mix`

### 3.1 Binding-Time Graph Reachability

**Normative:** Within every function or region eligible for staging, binding-time analysis classifies every node in a single `O(V + E)` topological sweep as either:

- **`BindingTime::Static`:** Value depends solely on compile-time constants, pinned build-file inputs, type parameters, or already-evaluated `PeOutcome` facts.
- **`BindingTime::Dynamic`:** Value depends directly or transitively on runtime inputs, runtime ports, or unspecialized dynamic parameters.

A pure operation whose operands are all `Static` is classified `Static`; otherwise it is `Dynamic`.

### 3.2 Explicit Resource Limits (`StageLimits`)

**Normative:** All compile-time partial evaluation executes under explicit, deterministic resource limits (`zed_stage::StageLimits`) with **zero hidden heuristics or ad-hoc cutoffs**:

| Parameter | Default | Enforcement |
|---|---|---|
| **Work limit `W`** | `10^8` abstract evaluation steps (`DEFAULT_WORK_LIMIT`) | Every reduction/node step increments a deterministic counter; exceeding `W` aborts specialization cleanly with `StageError::WorkLimitExceeded` (or residualizes where allowed by `@inline(#auto)`). |
| **Memory limit `M`** | `64 MiB` specialized-graph bytes (`DEFAULT_MEM_LIMIT_BYTES`) | Tracked deterministically via `const_val_mem_bytes` and arena byte accounting; exceeding `M` refuses or stops expansion before host memory exhaustion. |

Both `W` and `M` may be configured explicitly via build manifest or CLI flags; identical inputs under identical `(W, M)` always produce bit-identical `ResidualZir`.

### 3.3 Unified `mix` Evaluator

**Normative:** Compile-time evaluation and runtime execution share **one semantic definition**—the core kernel evaluator (`zed-kernel` / `eval_kernel_term_metered`).

1. Every pure Zed function (including user-defined parsers, table builders, matrix generators, and proof checkers) can run at compile time without special macro syntax.
2. **Purity and port admission:** Compile-time evaluation allows pure computations and read-only reads of explicitly **content-pinned build inputs** (`@hash`-verified files declared in the build manifest). Unpinned filesystem reads, clocks, randomness, and network ports are rejected at compile time so builds remain 100% reproducible.
3. **Two-level memoized specialization (`PeCache` + `SpecDedupTable`):** Specialized functions use the two-level content-addressed deduplication of §2.10: Level-1 pre-specialization memoization keyed by `(DefId, canonical hash of SpecMask-projected static arguments)` avoids redundant evaluation, and Level-2 post-fold deduplication keyed by `CanonicalSpecHash` (α-invariant BLAKE3 hash of folded residual ZIR and settled facts) merges distinct static argument tuples that fold to identical control flow and residual code onto a single shared `CanonicalSpecId`.

### 3.4 Staged and Computed Types

Because `EvalTypeExpr` runs inside `CompileDag` before downstream checking:

1. **Computed type aliases:** `type Schema = deriveSchema(pinnedSpec);` evaluates `deriveSchema` at compile time and binds `Schema` to the resulting structural record, union, or refined type.
2. **Derived binary and text codecs:** A compile-time function inspecting a record layout or pinned grammar generates both the exact Zed type and its zero-overhead parser/serializer, verified by the ordinary type checker before codegen.
3. **Parametric dimensions and units:** Matrix shapes, fixed-point scales `Fixed(m, n)`, and physical unit exponents can be computed by arbitrary terminating pure expressions.

### 3.5 Finite-Domain Specialization ("The Trick")

When a value `x` is `Dynamic` at binding-time analysis, but `zed-domains` proves `x` belongs to a small statically known finite set `{v_1, …, v_k}` (e.g., an enum of atom tags, a small integer range `[0..3]`, or a bounded opcode tag):

- `mix` applies **Jones's "The Trick"**: it wraps the consuming static computation `f(x, y)` in a finite dispatch:

<pre><code><b>match</b> x {
  v_1 -&gt; mix(f, v_1, y),
  v_2 -&gt; mix(f, v_2, y),
  <i>// ...</i>
  v_k -&gt; mix(f, v_k, y),
}</code></pre>

- Inside each arm, `x` is promoted to `Static`, unlocking constant folding, branch elimination, and layout specialization across dynamic dispatch boundaries while staying within `StageLimits(W, M)`.

### 3.6 Futamura Projections and Runtime `compile`

Because `mix` is itself an ordinary deterministic pure transformation from `(ZirModule, StaticArgs)` to `ResidualZir`:

1. **First Futamura projection:** Given a pure interpreter `interp(program, input)` written in Zed and a static `program`, `mix(interp, program)` produces a specialized `ResidualZir` equivalent to a compiled target program—with interpreter dispatch overhead eliminated.
2. **Second and third projections:** Specializing `mix` with respect to an interpreter yields a dedicated compiler; specializing `mix` with respect to itself yields a compiler generator.
3. **First-class runtime `compile`:** Programs granted the compiler capability may invoke `compile(zir, target:, limits:)` at runtime (e.g., JIT-compiling a user query or regex grammar into native code) under the exact same `StageLimits(W, M)` and verification checks used at build time.

### 3.7 Compile-Time Hint Ceiling and Proof Erasure

**Normative:**

1. **Hint ceiling:** Hint and evidence facets (`::cost`, `::depth`, `::plan`, `::zir`, `::residual`, and proof witnesses) are readable **only at compile time** (`Static` binding time). A program cannot branch its observable runtime return value on a compiler hint unless that branch is resolved statically during staging—preventing runtime semantics from drifting across optimization levels.
2. **Zero-overhead proof erasure:** Verified `@ensure`, `@invariant`, proof witnesses, and tactic terms are discharged during checking/verification and completely erased when building `ResidualZir`. They occupy zero bytes in the compiled binary and consume zero runtime cycles.

---

## 4. Totality, Termination, and Resource Verdicts (`--total` / `@total`)

### 4.1 The Total Tier

**Normative:** A function annotated `@total` (or an entire package/target built with `--total`, such as hardware synthesis or `@preallocated` real-time cores) must satisfy four static guarantees:

1. **Termination:** Every execution path terminates in finitely many steps.
2. **No unhandled failure atoms:** Every failure atom (`#divByZero`, `#outOfBounds`, `#intOverflow`, etc.) is either statically proved impossible by `zed-domains` or explicitly handled via `else #atom -> fallback`.
3. **Bounded memory:** Every allocation has a statically derivable upper bound as a function of input sizes (or constant bound under `@preallocated`).
4. **No unbounded port blocking:** Port operations inside `@total` scopes are disallowed unless explicitly bounded (e.g., non-blocking hardware FIFO reads).

### 4.2 Closed 6-Entry Termination Catalog

Under `--total` / `@total`, the termination checker (`zed-check` / `zed-verify`) admits recursion and iteration **exclusively** through a closed, decidable 6-entry catalog—never heuristic fuel guessing (in default build mode, unproved recursion/loops are accepted with an explicit termination warning):

| Entry | Admitted Form | Verification Rule |
|---|---|---|
| **1. Acyclic** | Non-recursive functions and straight-line DAGs | Call graph has no cycle through the definition. |
| **2. Structural Descent** | Recursion on finite algebraic / `mu`-types (lists, trees, ASTs) | At least one parameter is passed a strictly proper structural subterm on every recursive call (no negative self-recursion). |
| **3. Well-Founded Numeric Descent** | Recursion over integer measures | `zed-domains` proves a lower bound `m >= c` and strict decrease `m' < m` on every recursive call using the tractable `O(n log n)` relational core (intervals, difference constraints, UTVPI, acyclic linear inequalities). |
| **4. Finite Collection Combinators** | `fam`, `fold`, `scan`, `map`, `filter`, `join` over finite collections | Collections are finite by construction; body must itself be `@total`. |
| **5. Bounded Generations & Loops** | `for`, `while`, `until`, bounded `fix` | Either iterates over a finite index/collection domain or carries an explicit/inferred well-founded variant proved decreasing by Entry 3 or over a finite ascending lattice chain of known height `H`. |
| **6. Lexicographic Size-Change Composition** | Multi-parameter and mutual recursion | A finite tuple of measures from Entries 2 and 3 decreases lexicographically around every call-graph cycle, verified by BKN07 size-change analysis. |

### 4.3 BKN07 Size-Change Table Measure Inference

**Normative:** For multi-parameter and mutually recursive functions (such as Ackermann-like recursions, dual-list merges, or recursive descent over paired ASTs), the compiler automatically infers lexicographic ranking tuples via **Ben-Amram / Lee–Jones–Ben-Amram (BKN07) size-change graphs**:

1. Each call site `f(x_1, …, x_m) -> g(y_1, …, y_n)` records exact parameter size relations (`y_j < x_i` or `y_j <= x_i`) extracted from structural pattern bindings and `zed-domains` relational constraints.
2. The inference engine finds a lexicographic permutation of parameters (bounded to polynomial time via the BKN07 rank-finding algorithm rather than exponential PSPACE closure on arbitrary graphs).
3. If no valid ranking tuple exists within the polynomial catalog, compilation **deterministically refuses** the `@total` claim and prints the exact unranked cycle of call sites and parameter relations so the author can supply an explicit `@decreases(expr)` measure or rewrite the recursion.

### 4.4 Closed-Form Call, Step, and Memory Verdicts

For every definition checked under `@total` (or queried via `::cost` / `::depth`), the compiler records a structured per-definition **ending and memory verdict**:

| Verdict Component | Form | Example |
|---|---|---|
| **Ending Verdict** | `AlwaysEnds(proof_kind)` \| `Conditional(guard)` \| `Unproved(cycle_witness)` | `AlwaysEnds(Lexicographic([n, m]))` |
| **Call / Step Bound** | Closed-form recurrence solution: `O(1)`, `O(log n)` (constant factor reduction `n -> n / c`), `O(n)`, `O(n log n)`, `O(n^k)`, or `LexBound` | `steps(n) <= 4 * n + 7` |
| **Memory Verdict** | `StaticBytes(b)` \| `LinearIn(param)` \| `Bounded(expr)` \| `Unbounded` | `StaticBytes(256)` (satisfies `@preallocated`) |

### 4.5 Incremental Compiler-Stage Derivation

Every `CompileNode` in `CompileDag` is a pure derived artifact keyed by the BLAKE3 `ContentAddress` of its inputs (source AST slice + upstream `EdgeFact`s + `StageLimits`). When a user edits a file:

1. Only definitions whose α-invariant AST or upstream `EdgeFact` hashes actually changed are marked dirty.
2. Unchanged `PeEval`, `CheckType`, `ResidualZir`, and compiled object artifacts are reused directly from the content-addressed cache in `O(dirty_cone)` time, keeping interactive edit-check-run loops sub-second even on large multi-unit workspaces.
