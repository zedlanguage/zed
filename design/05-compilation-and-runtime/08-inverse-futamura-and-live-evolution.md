# Chapter 5.8: Inverse-Futamura Compiler-as-Interpreter, Dynamic Code Splicing, and Reactive Live Runtime Evolution

This chapter specifies how the post-bootstrap Zed compiler doubles as a zero-drift interpreter, how running Zed binaries dynamically compile, interpret, splice, add, and replace functions at runtime, how Zed's reactive staging theory ([07-reactivity-and-staging-theory.md](./07-reactivity-and-staging-theory.md)) governs the live `Source -> ZIR -> Native` pipeline so that editing one function swaps only that function and drops its superseded version, and how the runtime safely pauses, reconciles live values and Perceus reference counts without leaks, and winds stack frames back and forward to resume execution cleanly after a live patch.

---

## 1. Inverse-Futamura Duality: The Compiler as a Specialized Interpreter

Classical partial evaluation derives a compiler from an interpreter via the first Futamura projection:

```math
\text{compile}(p) = \text{mix}(\text{interp}, p), \qquad \text{run}(\text{compile}(p), x) \equiv \text{interp}(p, x).
```

Zed starts from a verified, deterministic, self-hosted compiler whose front-end elaborates surface syntax into canonical, typed, RC-planned RVSDG ZIR (`zed-zir`) and whose back-end lowers ZIR into native machine code. Viewing that compiler through the **inverse-Futamura lens** means recognizing that the compiler's lowering pass is already the specialization of the canonical ZIR/kernel evaluator:

```math
\text{compile\_zir} : \text{Source} \to \text{ZirModule}, \qquad \text{codegen} : \text{ZirModule} \to \text{NativeImage}, \qquad \text{eval\_zir} : \text{ZirModule} \times \text{Input} \to \text{Output}.
```

Because `compile_zir` is the single shared semantic front-end (parsing, unit resolution, set-theoretic type checking, effect/capability inference, Perceus borrow/RC planning, and `TraceOrderCert` verification), **all four runtime execution modes** execute from one canonical semantics with zero duplicate checker or elaborator logic:

| Mode | Runtime Operation | Pipeline | Primary Use Case |
|---|---|---|---|
| **M1 — Interpret Source** | `interpret_source(cap, src, input)` | `src -> compile_zir -> eval_zir(_, input)` | One-shot REPL probes, watch expressions (`//> expr`), interactive playgrounds, IDE quick-evals where codegen latency exceeds interpretation cost. |
| **M2 — Compile Source** | `compile_source_to_zir(cap, src)` / `compile_source_to_native(cap, src)` | `src -> compile_zir` (or `+ codegen -> W^X splice`) | Producing inspectable/hashable/shippable `ZirModule` artifacts, or splicing newly compiled native code directly into executable pages of a running binary. |
| **M3 — Interpret ZIR** | `interpret_zir(cap, zir, input)` | `verify(zir) -> eval_zir(zir, input)` | Directly running runtime-generated, deserialized, or partially-evaluated `ZirModule` graphs below the native-compilation break-even call count $`N_{\text{jit}}^*`$. |
| **M4 — Compile ZIR to Native** | `compile_zir_to_native(cap, zir)` | `verify(zir) -> codegen -> W^X splice -> run` | Lowering runtime ZIR (e.g. from `mix`, `f::residual`, remote ZIR shipping, or hot-promoted interpreted functions) straight into native executable pages and running it. |

### Normative Rule 1 — Four-Mode Exact Semantic Equivalence

For every well-typed source program $S$, canonical $`Z = \text{compile\_zir}(S)`$, and valid input $x$ under identical deterministic port streams:

```math
\text{interpret\_source}(S, x) \equiv \text{interpret\_zir}(Z, x) \equiv \text{run\_native}(\text{compile\_zir\_to\_native}(Z), x) \equiv \text{run\_native}(\text{compile\_source\_to\_native}(S), x)
```

with bit-exact IEEE 754 `totalOrder` floats across all 15 floating-point formats (`f128`..`f4e2m1` + `e8m0`) and fixed-width/sub-byte integer domains (`i1..=i128`, `u1..=u128`, `t1_58`), identical canonical failure atoms under single-`else` multi-arm dispatch, identical trace order under `TraceOrderCert`, and exact Perceus zero-leak balance (`live_objects() == 0` on teardown).

### Normative Rule 2 — Adaptive Tiering & Break-Even Admission

Connecting directly to the multi-axis cost model of [07-reactivity-and-staging-theory.md](./07-reactivity-and-staging-theory.md), a live runtime holding a `ZirModule` function $f$ starts in `InterpretedZir` (`M3`) when its expected invocation count $N(f)$ is below the native break-even threshold:

```math
N_{\text{jit}}^*(f) = \left\lceil \frac{C_{\text{codegen}}(f)}{t_{\text{interp}}(f) - t_{\text{native}}(f)} \right\rceil
```

and promotes $f$ to `NativeCodePage` (`M4`) once observed invocations reach $`N_{\text{jit}}^*(f)`$ (or immediately when requested by `@staged`, `compile_source_to_native`, or `compile_zir_to_native`). Under `#tiny` profiles, $`N_{\text{jit}}^*`$ is weighted upward to avoid code-page growth; under `#throughput` profiles, hot loops promote immediately.

### Normative Rule 3 — Capability Isolation & Pre-Splice Verification

1. **Explicit Capability Authority:** Dynamic source/ZIR evaluation and native code splicing **must** require explicit capability tokens (`EvalCap` for pure source/ZIR evaluation; `LivePatchCap` for splicing/mutating live function tables). Pure functions without those capabilities cannot invoke runtime compilation or patching.
2. **Mandatory Pre-Splice Verification:** Every `ZirModule` accepted by `interpret_zir`, `compile_zir_to_native`, or `live_replace_fn` **must** pass `validate_module`, `rc_verify`, capability-grant containment (`grants(Z) <= grants(cap)`), and `TraceOrderCert` checks **before** execution or `RW -> RX` W^X code-page sealing. Unverified or tampered ZIR fails closed with a structured failure atom (`#invalidZir` / `#capDenied`).
3. **Security & `@cryptosafe` Isolation:** `#untrusted` source or ZIR must not read `#secret` bindings or bypass `@cryptosafe` constant-time lowering. Dynamically compiled functions inherit the strictest security facet of their inputs and capability scope.

---

## 2. Live-Evolving Binaries & Reactive `Source -> ZIR -> Native` Compilation

Running Zed binaries—including the self-hosted compiler, the LSP server, the REPL/debugger, and long-lived services—support **live binary evolution**: dynamically adding new functions, replacing existing functions, or retiring removed functions while the process continues executing.

### 2.1 Indirect Slot Table & W^X Epoch-Reclaimed Code Pages (`LiveCodeTable`)

Every live-evolvable function is addressed through a stable logical identifier `FnSlotId` backed by an atomic versioned slot entry:

```text
FnSlotId(f) ──▶ LiveFnSlot {
    version:      u64,               // strictly monotonic per slot
    sig_hash:     Digest,            // BLAKE3 hash of canonical type + effect + ABI signature
    alpha_hash:   Digest,            // α-invariant BLAKE3 hash of canonical ZIR body
    tier:         InterpretedZir | NativeCodePage,
    zir_handle:   Arc<VerifiedZir>,  // canonical IR for inspection, OSR, and fallback
    code_page:    Option<Arc<WxCodePage>>, // immutable RX page; NEVER mutated in place
    epoch:        u64,               // QSBR reclamation epoch
}
```

- **Strict W^X Discipline:** Code pages are written in private `RW`, sealed to `RX` before publication, and **never** modified in place while executable. Replacing a function always compiles into a fresh `WxCodePage`, atomically swaps `FnSlotId(f)` to point at the new entry, and moves the previous `Arc<WxCodePage>` to the retirement queue.
- **Zero-Leak Code Reclamation (Epoch Drain):** Each active call frame or interpreter activation pins the current code epoch (`epoch_pin`). Once all threads/frames that entered under `epoch <= old_epoch` have exited or migrated, the retired `WxCodePage` and its obsolete `VerifiedZir` are unmapped and dropped (`retired_code_pages == 0`).
- **Dynamic Addition & Removal:** `live_add_fn` allocates a fresh `FnSlotId` and publishes its ZIR/native entry without pausing unrelated threads; `live_remove_fn` marks the slot tombstoned (failing closed with `#fnRemoved` on new dynamic calls) and reclaims its code page once in-flight activations drain.

### 2.2 Applying Reactive Programming Theory to `Source -> ZIR -> Native`

The compilation pipeline itself is an instance of Zed's reactive DAG ([07-reactivity-and-staging-theory.md](./07-reactivity-and-staging-theory.md)):

```math
\text{Source}_f \xrightarrow{\text{parse}} \text{AST}_f \xrightarrow{\text{resolve+check}} \text{Interface}_f \xrightarrow{\text{elab}} \text{ZIR}_f \xrightarrow{\text{opt}} \text{OptZIR}_f \xrightarrow{\text{codegen}} \text{WxCodePage}_f \xrightarrow{\text{splice}} \text{FnSlotId}(f).
```

When a live edit modifies a single function $f$ in a running program of $N$ functions, **only the hot-path transitive dirty cone from $`\text{Source}_f`$ executes**, governed by three early-cutoff checkpoints:

1. **Checkpoint 1 — Alpha-Equivalent Edit Cutoff (`alpha_hash(ZIR_f') == alpha_hash(ZIR_f)`):**
   Whitespace, comments, formatting, or alpha-renaming of local binders produce the identical α-invariant ZIR digest. Propagation stops before optimization and codegen: **0 functions recompiled, 0 slot swaps, 0 pause.**
2. **Checkpoint 2 — Body-Only Edit Cutoff (`sig_hash(f') == sig_hash(f)`, `alpha_hash` changed):**
   Only $f$'s body changed; its parameter types, return type, record layouts, effects (`readsExternal`/`writesExternal`), capabilities, and facets are unchanged. Early cutoff fires at $`\text{Interface}_f`$: **0 callers are re-checked or re-compiled.** Exactly ONE function ($`f`$) runs through `OptZIR -> codegen -> WxCodePage`, atomically replaces `FnSlotId(f)`, and schedules the old code version of $f$ for epoch reclamation. Work is **$`O(\vert f \vert)`$, independent of total program size $N$ ($`O(1)`$ scaling in $`N`$)!**
3. **Checkpoint 3 — Interface / Layout / Effect Edit Propagation (`sig_hash(f') != sig_hash(f)`):**
   Only direct callers in the reverse-dependency graph of $f$ enter the dirty cone, propagating forward along the call/type graph and cutting off at the first caller $g$ whose resulting `alpha_hash(ZIR_g')` is unchanged. Any `PeSpecialize`, `MixResidual`, or `RetainedPort` instance whose provenance cone included `alpha_hash(f)` is invalidated and lazily rebuilt (with its own residual-hash early cutoff).

---

## 3. Consistent, Near-Optimal Live Value Reconciliation & Leak Prevention

When code changes in a running Zed program, mutable imperative runtimes face intractable aliasing and hidden-state corruption. Zed's core invariants—**referential transparency, immutable persistent values, content-addressed digests, exact Perceus reference counting, and explicit capability ports**—enable a consistent, leak-free reconciliation algorithm (`ReconcileState`).

### 3.1 Provenance-Coned Value Partition

Every retained runtime value belongs to one of four explicit roots:
1. **Heap DAG values** (`Word` / `ObjHeader` with exact Perceus RC),
2. **Memo & reactive cache cells** (`(producer_fn_slot, producer_alpha_hash, arg_content_hashes) -> (val_word, val_digest)`),
3. **Closures** (`(FnSlotId, sig_hash, captured_env_words)`), and
4. **Linear capability & retained-port handles** (`mustConsume` / `RetainedHandle`, Chapter 5.7 §8).

Given the set of changed function slots $\Delta F$ (and changed type-layout digests $`\Delta T`$), `ReconcileState` classifies every live cached/root value in $`O(\vert\text{dirty\_cone}\vert)`$ time without scanning the entire heap:

| Partition | Condition | Action | Cost & RC Effect |
|---|---|---|---|
| **Clean (Reuse In Place)** | Transitive producer cone is disjoint from $\Delta F \cup \Delta T$. | Keep exact `Word` / memo entry / `RetainedHandle` untouched. | **$O(1)$** (not visited); **0 RC churn, 0 recomputation**. |
| **Verify (Early-Cutoff Re-Check)** | Producer $f \in \Delta F$ (or downstream of $`\Delta F`$), still live in the new program. | Mark cell `PendingVerify`. On demand (or eagerly for active roots), re-evaluate under $f'$ and compare `content_hash(v') == content_hash(v)`. If equal, **early cutoff** upgrades dependents back to `Clean` and Perceus-drops duplicate $v'$. If different, replace cell with $v'$ and Perceus-drop old $v$. | Optimal minimal recomputation; preserves all downstream values whose inputs stabilized. |
| **Migrate (Schema-Compatible Value)** | Value's structural record/ADT type changed in $\Delta T$, with a deterministic field-name mapping. | Apply `MigratePlan` (Section 3.2): move/retain surviving compatible fields by `(field_name, subtype_ok)`, initialize newly added defaulted/pure fields, and Perceus-drop removed fields immediately. | Linear in migrated shell size; reuses nested persistent sub-DAGs in $O(1)$. |
| **Stale / Orphan (Reclaim)** | Producer function deleted, obsolete `alpha_hash` unreferenced by any active epoch, incompatible type change, or unreferenced reactive cell. | Unlink from memo/root table, invoke `RetainedPort::release` on any owned external handles, and feed unlinked heap roots to Zed's constant-stack iterative Perceus `DropQueue`. | **Zero leaks:** post-reconciliation `live_objects()` equals exact reachable objects of the new version. |

### 3.2 Structural Schema & Closure Reconciliation Rules

1. **Field-Name Record Migration (`MigratePlan`):** Because Zed records are structural, adding a field with an initializer, dropping a field, or reordering fields produces a deterministic bijection on shared field names. Surviving sub-structures transfer ownership directly (no deep copy); dropped fields are decremented immediately via Perceus. If a surviving field's type narrowed incompatibly (not a semantic subtype) or an active union variant was removed, `MigratePlan` **fails closed** (`MigrateResult::Incompatible`) and escalates the owning frame to clean rewind (Section 4.3).
2. **Closure Upgrade:** A live closure `(FnSlotId(f), old_sig_hash, env)` whose `FnSlotId(f)` was body-patched (`new_sig_hash == old_sig_hash`, identical capture layout) automatically dispatches to the new `f'` with zero rewriting. If the closure's capture layout changed or its lambda was deleted, the closure is marked `Stale` (triggering frame rewind if active, or Perceus drop if cached).
3. **External Retained Resources:** Any `RetainedHandle` (DOM node, GPU pipeline, prepared SQL statement) whose static descriptor depended on $\Delta F$ runs its deterministic `RetainedPort::patch` (when diffable) or `RetainedPort::release` + `retain` (when structurally changed), preserving the linear `live_handles == active_handles` invariant.

---

## 4. Pause, Stack Overlap Analysis, Wind-Back / Wind-Forward Heuristics, and Resume

Patching code that is **currently executing on one or more call stacks** requires pausing cleanly, deciding per-frame whether to swap in place, migrate via On-Stack Replacement (OSR), rewind and re-execute, or defer past irreversible external writes, and resuming without ever producing a corrupted hybrid state or leaking references.

### 4.1 Phase 1 — Cooperative Perceus Safepoint Quiescence

A live patch **must never** preempt a thread mid-RC update, mid-heap allocation, or inside an opaque `@foreign` C call. Instead, Zed reuses its existing heartbeat/fuel/wave safepoint machinery:

1. Coordinator sets atomic `patch_requested = true` on the runtime epoch barrier.
2. Every active worker / ZIR interpreter loop checks `patch_requested` at its next **clean Perceus safepoint** (function entry/return, loop back-edge, wave boundary, or cooperative port yield—strictly where all Perceus RCs are balanced and stack roots are exact).
3. Pure speculative `ParFork` lanes (`&&&`/`|||`, `SpeculativeSelect`) are cancelled immediately via `CancelGroup` (zero external effects by construction; Perceus drops partial scratch cleanly).
4. Each parked thread captures a complete, self-describing `LiveStackSnapshot`:
   - Ordered stack of `LiveFrame` records (`0 = outermost root .. top = innermost active frame`),
   - For each frame `k`: `(fn_slot, fn_alpha_hash, zir_node_pc, entry_args_words, live_locals_map, must_consume_handles, has_committed_external_write, port_log_cursor, wave_epoch)`.

### 4.2 Phase 2 — Outermost Overlap Discovery

For each paused stack, scan from outermost frame `0` toward `top` to find the **oldest (lowest-index) overlapping frame** $`k^*`$:

```math
k^* = \min \left\lbrace k \in [0, \text{top}] \;\middle\vert\; \text{frame}[k].\text{fn\_slot} \in \Delta F \;\lor\; \text{frame}[k]\text{ holds a } \Delta T\text{-incompatible value or stale closure} \right\rbrace.
```

- All frames $`0 \ldots k^*-1`$ strictly above $`k^*`$ are **clean**: they never require unwinding or re-execution.
- If no frame overlaps ($`k^*`$ does not exist), **Tier 0** applies immediately.

### 4.3 Phase 3 — The 4-Tier Deterministic Frame-Patching Heuristic Ladder

For the overlapping suffix $`k^* \ldots \text{top}`$, `LivePatchEngine` applies a strict, deterministic **4-tier heuristic ladder**, choosing the lowest-cost tier whose soundness preconditions are **statically proved** (failing closed down the ladder whenever a stricter tier cannot be proved safe):

#### Tier 0 — `ZeroRewindSwap` (No Active Stack Overlap)
- **Precondition:** No active frame on any paused stack overlaps $\Delta F$ or holds an incompatible migrated value/closure.
- **Action:** Atomically swap `FnSlotId` entries for $\Delta F$, run `ReconcileState` on memo/reactive roots, and resume all threads at their exact paused PCs.
- **Complexity:** $`O(\vert\Delta F\vert + \vert\text{dirty\_roots}\vert)`$; **0 frames unwound**.

#### Tier 1 — `StructuralOsrMigration` (In-Place On-Stack Replacement)
- **Precondition (all 4 must hold for every overlapping frame $`k \in [k^*, \text{top}]`$):**
  1. **RVSDG Skeleton Isomorphism:** The enclosing RVSDG region nesting (`Gamma`/`Theta`/block path) at `old_pc` in `old_zir` maps uniquely to a corresponding safepoint `new_pc` in `new_zir`.
  2. **Backward-Slice Preservation:** Every live local variable $v$ required at `new_pc` either (a) exists at `old_pc` with a semantically compatible type (or valid `MigratePlan`) **and** its backward definition slice from function entry to `old_pc` is α-equivalent between `old_zir` and `new_zir`, OR (b) is a newly introduced pure variable whose backward slice depends only on already-available surviving locals/args (computable immediately via `interpret_zir`).
  3. **No Intervening Unexecuted/Divergent Side Effects:** The prefix of `new_zir` before `new_pc` performs the exact same sequence of `writesExternal` / `readsExternal` port operations as the already-executed prefix of `old_zir` before `old_pc`.
  4. **Linear Handle Conservation:** Every active `mustConsume` handle in frame $k$ maps 1-to-1 to a matching live handle slot at `new_pc`.
- **Action:** Construct the new frame state for $f'$, transfer surviving local RCs (applying `MigratePlan` if needed), Perceus-drop removed locals immediately, evaluate newly added pure locals via `interpret_zir`, bind `new_pc` in `f'`, retire `old_zir`/`old_code_page` on epoch drain, and resume directly inside `f'`!
- **Why this matters:** Long-running loops or event loops whose body after the safepoint changed (or that added logging/inspection/new helper calls downstream) continue right where they paused with **zero lost iteration progress**.

#### Tier 2 — `PureEntryRewindAndReplay` (Default Robust Wind-Back & Wind-Forward)
- **Precondition:** Tier 1 OSR cannot be proved (e.g., loop structure, control flow, or earlier computations in $f$ changed substantially), **AND** every frame in $`k^* \ldots \text{top}`$ satisfies:
  - `has_committed_external_write == false` (statically proved pure `writesExternal == false`, OR all writes were confined to an uncommitted `StoreTxn` / transactional buffer that can be rolled back cleanly), **AND**
  - Any `readsExternal` calls performed since `frame[k*].port_log_cursor` are recorded in the deterministic `PortReplayLog` (`ZEDRLOG3` / `ZEDRLOG2`).
- **Action (Wind-Back -> Patch -> Wind-Forward):**
  1. **Wind Back (`top` down to `k*`):** Pop frames `top ..= k*` in strict reverse order. For each popped frame, release all local variable RCs via Zed's iterative Perceus `DropQueue`, roll back any uncommitted `StoreTxn`, release any frame-local `RetainedHandle`s, and restore the runtime's `PortReplayLog` cursor to `frame[k*].port_log_cursor`. Preserve `frame[k*].entry_args_words` (which remain live and owned by caller `k* - 1`).
  2. **Patch:** Atomically install new `FnSlotId` entries for $\Delta F$ and run `ReconcileState` (preserving all `Clean` memo/reactive values outside $\Delta F$'s dirty cone!).
  3. **Wind Forward (Re-Execute from `k*` Entry):** Re-invoke `FnSlotId(frame[k*].fn_slot)` with `frame[k*].entry_args_words` in replay-then-live mode:
     - While newly executed port reads match the recorded `PortReplayLog` sequence from `port_log_cursor`, feed the exact recorded values deterministically (so prior user inputs / timestamps / packets are faithfully replayed without re-prompting!).
     - On the first divergence from the recorded trace (or once caught up to the pre-pause frontier), seamlessly switch to live port I/O (`Replay`/`Continue`, integrating with `zedc live-debug`).
     - Any unchanged pure sub-calls invoked during wind-forward hit the reconciled `Clean` memo cache in **$O(1)$** (reactive early cutoff!), so **only the truly modified code paths re-compute**.
  4. **Resume:** Continue normal execution seamlessly with exact caller continuation `k* - 1`.

#### Tier 3 — `EffectBoundaryDeferOrCheckpoint` (Irreversible External Side Effects Already Committed)
- **Precondition:** At least one frame in $`k^* \ldots \text{top}`$ already executed an **irreversible external write** (`has_committed_external_write == true`, e.g., flushed bytes to a live network socket or external file outside a rollbackable transaction), so silently rewinding `k*` would duplicate external side effects.
- **Action (fail-closed — NEVER duplicates irreversible external I/O!):**
  - **Policy A — `DeferToSafepointBoundary` (Default for Live Services / Production Servers):**
    1. Keep the previous `Arc<WxCodePage>` / `VerifiedZir` pinned ONLY for the currently active frame suffix $`k^* \ldots \text{top}`$ (holding its epoch refcount alive).
    2. Install the new `f'` into `FnSlotId(f)` immediately so ALL new calls, sibling threads, and subsequent waves execute `f'`.
    3. Allow the in-flight side-effecting call $`k^*`$ to finish cleanly to its next effect-free wave/function return boundary; upon return, unpin the old epoch and automatically reclaim `f_old`'s code page (`retired_code_pages == 0`)!
  - **Policy B — `ReplayFromWaveCheckpoint` (Explicit Interactive IDE / Playground / Debugger Mode):**
    1. When running under a sandboxed/recorded interactive host (`EvalCap` + `PortMock` / browser playground / debugger), roll back the sandboxed port host to the nearest deterministic wave checkpoint (`wave_epoch`), wind back all frames inside that wave releasing RCs cleanly, apply the patch, and replay deterministically from the wave checkpoint forward.

### 4.4 Phase 4 — Post-Patch Conservation & Telemetry (`LivePatchReport`)

Every live patch emits an immutable `LivePatchReport` (consumable by the LSP, IDE, REPL, and reactive playground) containing:
- Functions analyzed vs. early-cutoff (`alpha_cutoff_count`, `sig_cutoff_count`) vs. recompiled & spliced (`recompiled_count`),
- Selected patch tier per paused thread (`Tier0ZeroRewind` / `Tier1Osr` / `Tier2RewindReplay` / `Tier3Defer` / `Tier3Checkpoint`),
- Reconciled value telemetry (`values_reused_o1`, `values_early_cutoff`, `values_migrated`, `values_dropped_perceus`, `retained_handles_patched`, `retained_handles_released`),
- Exact memory conservation assertion (`leaked_objects == 0`, `leaked_code_pages_after_epoch_drain == 0`, `duplicated_external_writes == 0`).

---

## 5. LSP Server Live-Evolution Integration & REPL Inverse-Futamura Integration

### 5.1 Live-Evolving LSP Server Protocol (`zed/tooling/lsp_core/live_evolve.zed`)

The self-hosted LSP server integrates directly with `LiveCodeTable` and `LivePatchEngine` so that editing source in an IDE or editor transparently evolves attached running binaries with zero full relink (`lld_invocations == 0`):

1. **Incremental Edit-to-Patch Dispatch (`textDocument/didChange` -> `zed/livePatch`):**
   - When an attached live process session is active (`LivePatchCap` granted), every `didChange` edit feeds directly through the reactive 3-checkpoint pipeline (Section 2.2):
     - *Alpha-equivalent edit:* early cutoff (`0` recompiles, `0` slot swaps, `0` runtime pause).
     - *Body-only edit:* compiles and swaps **only** the edited function into a fresh W^X `UnitImage` atom / `FnSlotId` in $`O(\vert f \vert)`$ (independent of workspace size $`N`$), schedules epoch reclamation of the superseded code page, runs `ReconcileState` (preserving `Clean` values in $`O(1)`$), and executes the deterministic 4-tier stack patch ladder (`Tier 0..3`).
     - *Interface/layout edit:* computes the minimal reverse-dependency dirty cone, invalidates dependent `PeSpecialize`/`RetainedPort` entries, applies `MigratePlan` for schema-compatible records, and fails closed to clean rewind on incompatible layout changes.
2. **Dynamic Live-Evolution JSON-RPC Methods:**
   - `zed/livePatch`: explicitly trigger or dry-run a live patch against an attached runtime, returning a structured RFC-8259 JSON `zed/livePatchReport` notification (recompiled vs. early-cutoff counts, chosen recovery tier per thread, reused vs. Perceus-dropped values, retired code pages, `duplicated_external_writes == 0`).
   - `zed/liveAddFn` / `zed/liveRemoveFn`: dynamically add a brand-new function slot or tombstone an obsolete function in the running process.
   - `zed/liveStatus`: inspect active `FnSlotId`s, versions, execution tiers (`InterpretedZir` vs. `NativeCodePage`), active epochs, and retired code-page counts.
   - **Live Hover & Inlay Telemetry:** `lsp_handlers` exposes per-function execution tier, live slot version, last recovery tier (`Tier 0..3`), and early-cutoff reuse statistics in hover cards and inlay hints.

### 5.2 Inverse-Futamura Interactive REPL (`zed/tooling/repl/futamura.zed`)

The self-hosted REPL and single-file script runner executes directly atop the four-mode inverse-Futamura engine (Section 1):

1. **Adaptive Tiered Execution (`:mode auto`, default):**
   - One-shot expressions and cold interactive definitions run immediately via **`interpret_source`** (`M1`: `src -> compile_zir -> eval_zir`, zero native codegen latency).
   - Repeatedly called functions and hot loops accumulate invocation counts and automatically promote to W^X native execution via **`compile_zir_to_native`** (`M4`) once they reach the profile-calibrated break-even threshold $`N_{\text{jit}}^*`$ (`#tiny` / `#balanced` / `#throughput` / `#playground`), with exact semantic continuity across promotion.
2. **Explicit Four-Mode & ZIR Inspection Commands:**
   - `:mode auto | interp | jit` — switch between adaptive inverse-Futamura tiering, forced ZIR interpretation (`M1`/`M3`), and immediate W^X native code splicing (`M2`/`M4`).
   - `:zir <expr_or_fn>` — invoke `compile_source_to_zir` (`M2`) to produce and inspect the canonical α-hashed verified `ZirModule`.
   - `:eval-zir <slot_or_hash>` — invoke `interpret_zir` (`M3`) directly on a compiled, deserialized, or partially-evaluated `ZirModule`.
   - `:compile-zir <slot_or_hash>` — invoke `compile_zir_to_native` (`M4`) to splice a `ZirModule` into executable native code pages and run it.
   - `:parity <expr>` — execute all four modes (`interpret_source == interpret_zir == compile_zir_to_native == compile_source_to_native`) and verify bit-exact agreement with `live_objects() == 0`.
   - **Live Redefinition & Rollback (`:redef` / `:undo`):** Redefining a REPL function updates its `FnSlotId` via `live_replace_fn` and runs `ReconcileState` (preserving unrelated `Clean` session bindings in $O(1)$ while Perceus-dropping stale values and superseded code pages); `:undo` restores the previous slot version cleanly.
3. **Explicit Capability Gating:** Dynamic evaluation and live splicing in the REPL require `EvalCap` and `LivePatchCap` bits in the session capability mask; scripts lacking those grants fail closed with `#capDenied`.

---

## 6. Summary of Formal Guarantees

1. **Zero Semantic Drift:** `interpret_source == interpret_zir == compile_zir_to_native == compile_source_to_native == AOT ELF` across all values, floats, failure atoms, and traces.
2. **Minimal Reactive Recompilation:** Editing one function's body recompiles and swaps **only that 1 function** ($`O(\vert f \vert)`$, $O(1)$ in total program size $`N`$) and drops its superseded code page once its epoch drains.
3. **Zero-Leak Runtime Evolution:** Unchanged values stay pinned in place in $O(1)$; changed values cut off on content equality; obsolete values, closures, handles, and code pages are deterministically released via Perceus `DropQueue` and epoch reclamation (`live_objects() == reachable_new`).
4. **Sound Stack Recovery:** Cooperative Perceus safepoints + the 4-tier heuristic ladder guarantee either safe in-place OSR (`Tier 1`), leak-free pure rewind-and-replay with $O(1)$ memo reuse (`Tier 2`), or zero-duplication deferred/checkpointed transition across irreversible I/O (`Tier 3`).
5. **First-Class Tooling Integration:** The LSP server live-evolves running binaries on every edit with zero LLD relinks, and the REPL exposes all four inverse-Futamura modes with adaptive zero-latency interpretation and hot native promotion.
