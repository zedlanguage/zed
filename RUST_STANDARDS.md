# Zed Rust Engineering Standards

Authoritative Rust engineering standard for the Zed compiler, kernel, solvers,
runtime, and tooling crates. Every pull request and workspace crate must adhere
to these rules.

---

## 1. Fix Ownership & Layout — Never Fight the Borrow Checker

If you find yourself adding `.clone()`, `.to_vec()`, or `.to_owned()` to satisfy
the borrow checker, wrapping state in `Rc<RefCell<...>>` or `Arc<Mutex<...>>`,
or reaching for `unsafe` to bypass aliasing rules, **the data layout or
ownership boundary is wrong**. Resolve borrow conflicts in this exact order:

1. **Narrow the borrow:** finish a `&mut` update before starting a shared read
   (or vice versa).
2. **Split the borrow:** destructure disjoint fields (`let Self { arena, env, .. } = self;`)
   or pass individual fields to focused helper functions.
3. **Move in place:** use `std::mem::take`, `std::mem::replace`, or `Option::take`
   instead of cloning before transforming.
4. **Use flat owning arenas + `Copy` `u32` IDs:** store ASTs, types, terms,
   ZIR nodes, and graphs in owning `Vec<T>` arenas addressed by typed `Copy`
   `u32` handles (`SymId`, `ExprId`, `TermId`, `TypeId`, `NodeId`, `RegionId`)
   with dense `Vec` side-tables.
5. **Clone only for semantic ownership transfer:** never clone merely to silence
   rustc.

### No Fake-`async` Recursion
Do **not** use `async fn` + `Box::pin(dyn Future)` trampolines to avoid stack
overflow in synchronous compiler passes. Use explicit iterative worklists
(`Vec<WorkItem>`) with compact frames, or bounded stack growth at genuine
recursive boundaries.

---

## 2. Well-Nested Acyclic DAG & Small Cohesive Units

- **Strict 6-layer crate DAG (Layers 0–5):** Dependencies flow strictly downward from
  Layer 5 (workspace tooling: `zed-benchkit`, `xtask`) -> Layer 4 -> Layer 3 ->
  Layer 2 -> Layer 1 -> Layer 0. `cargo run -p xtask -- check-dag` enforces
  acyclicity, layer ordering, runtime isolation (`zed-rt` has zero compiler
  dependencies), and verifier isolation (`zed-verify` never depends on `zed-opt`
  or `zed-check`).
- **Keep high-fan-in crates tiny:** Layer 0 crates (`zed-span`, `zed-intern`,
  `zed-hash`, `zed-num`, `zed-diag`) and `zed-kernel` hold only minimal stable
  data representations and core operations—never giant solvers or formatters.
- **No `dylib` build hacks:** All library crates build as standard `rlib`s with
  LLD linking and `opt-level = 0` in `[profile.dev]`.
- **Small files and functions:** Target **<= 500–800 LOC** per source file and
  **<= 60–100 LOC** per function. Decompose before any file crosses 1,000 LOC.
  Avoid god-structs and minimize monomorphization bloat via non-generic inner
  functions.

### DRY & Bottom-Up Layering Across the DAG
1. **Reuse lower layers first:** Before writing any algorithm or data structure,
   check whether it already exists in a lower layer of the crate DAG. If it
   does, use it—cleanly generalizing the lower-layer abstraction when needed
   rather than copying or re-implementing it upstream.
2. **Lift cross-crate primitives once:** When a needed algorithm or data
   structure does not yet exist, ask whether it is broadly useful across
   multiple crates (for example: generic `Arena<Id, T>`, `BitSet`, `UnionFind`,
   iterative DFS/SCC/Bourdoncle weak topological ordering/dominators, radix
   sort, interval/range operations, or persistent trees). If so, place it
   **once** in the appropriate lower layer rather than duplicating variants
   across `zed-domains`, `zed-types`, `zed-zir`, `zed-opt`, or other crates.
3. **Keep local code genuinely crate-specific:** Implement an algorithm or data
   structure locally only when it is specific to that single crate.
4. **Enforce on every review:** Reviews check for cross-crate algorithm and
   data-structure duplication; duplicated primitives must be lifted into the
   right lower layer before merging.

---

## 3. Zero Hidden Global State

- **No `thread_local! { RefCell<...> }` or global `static Mutex<...>` caches or
  toggles** in compiler, kernel, or solver crates. Pass explicit `&Context` /
  `&mut Session` / `&Interner` parameters.
- **One mathematical `Eq`/`Ord`/`Hash`:** Never alter comparison or hashing via
  ambient flags. Use explicit comparator functions or wrapper newtypes for
  alternate orderings.
- **Zero interior mutability in map/set keys:** `clippy.toml` permits **zero**
  `ignore-interior-mutability` exemptions.

---

## 4. `O(n log n)` Complexity, Tractable Fragments & Determinism

- **Default ceiling = `O(n log n)`:** Every compiler pass, solver path,
  optimizer pass, and runtime operation must target `O(n log n)` or better.
  Under `zed-benchkit`, an `8x` input-size increase must stay **`<= 9.0x`
  preferred** and **`< 10.5x` hard limit** in both CPU work (retired
  instructions / wall time) and allocated bytes. Never add quadratic escape
  hatches or widen thresholds to pass tests.
  - **Optimization barriers (`black_box` / `keep`):** Inside every
    `zed-benchkit` measured closure, feed inputs and sink outputs through
    `zed_benchkit::black_box` (and `zed_benchkit::keep(&buf)` for borrowed
    buffers) so release optimization under `--profile bench-test` never
    constant-folds or dead-code-eliminates the measured workload.
  - **Optional throughput reporting (`ThroughputUnit` / `ThroughputReport`):**
    Alongside the mandatory `1x -> 8x` hardware-PMU `ScalingReport` checks,
    numeric, collection, and codegen benchmarks may compute a zero-allocation
    `ThroughputReport` from an existing `ScalingReport` using
    `ThroughputUnit::{Elements, Bytes, Flops}` (reporting `instr/unit`,
    `bytes/unit`, and throughput scaling without altering `ScalingReport`
    thresholds or accepting zero unit counts).
- **Tractable fragments & deterministic refusal for superlinear/NP-complete
  problems:** When a problem is NP-complete or provably worse than `O(n log n)`
  with no general `O(n log n)` algorithm:
  1. Identify the **largest tractable subset** of practical real-world cases
     that can be **provably solved exactly** in `O(n log n)` via a clean
     fast-path algorithm (such as intervals, congruences, difference
     constraints, UTVPI, acyclic or bounded-treewidth linear systems,
     Horn/monotone fragments, or structural fast paths).
  2. **Deterministically refuse** inputs outside that tractable fragment that
     would trigger quadratic or exponential blowup, returning a clear
     structural refusal diagnostic with an actionable repair menu—never
     heuristic wall-clock timeouts or silent unsound approximations.
- **Strict `O(n^2)` and `O(n^3)` exceptions:**
  - `O(n^2)` is allowed **only** when all `n^2` pairs or items must genuinely
    be examined individually and no index, tree, or hash table can reduce the
    complexity to `O(n log n)`. Every such routine must document this proof
    explicitly in a code comment.
  - `O(n^3)` or worse is **never acceptable** except in the rarest provably
    irreducible cases (for example, matrix-chain multiplication dynamic
    programming where `O(n^3)` cannot be avoided), and even then must carry an
    explicit bound and justification comment.
  - **Fixed-budget binomial checkpointing (`O(T^{1 + 1/s})`):** When a caller
    explicitly caps reverse-mode AD checkpoint storage to a constant `s` slots
    (`VjpTapePolicy::Checkpointed { max_slots: s, .. }`), Griewank–Walther
    Revolve and Stumm–Walther online binomial checkpointing achieve the
    information-theoretically optimal `O(T^{1 + 1/s})` recomputation work
    (for `s = 4` across an `8x` step increase, `8^{1 + 1/4} = 13.45x`, with
    unknown-`T` online scheduling adding a bounded constant overhead factor).
    Every benchmark suite covering this regime must: (a) verify the
    logarithmic-slot `O(T log T)` regime (`max_slots = ceil(log2 T)`) through
    `zed-benchkit` under the standard `< 10.5x` ceiling; and (b) assert tight
    lower and upper bounds derived from `8^{1 + 1/s}` (rejecting `O(T^{1.5})`
    and `O(T^2)` blowups) while citing this `§4` exception.
- **Zero behavior-changing thresholds or heuristics:** Algorithm output,
  precision, completeness, ordering, and diagnostics must **never** change
  across any input-size threshold, iteration cap, round limit, or arbitrary
  cutoff. Everything must be clean, generic, and predictable.
  - *Sole quasi-exception — strictly equal-output performance crossovers:*
    Switching between two algorithms `A` and `B` at a crossover point is
    allowed **only** when `A` and `B` have genuinely different performance
    strengths and weaknesses across input sizes (dramatic curve crossing) and
    carry a **mathematical proof (documented inline in code comments) that
    `A(x) == B(x)` for all inputs `x`**—never merely empirical testing near the
    threshold.
  - Every such crossover must: (a) never alter any result, ordering, or
    diagnostic, verified by differential tests checking `A(x) == B(x)` across
    sizes straddling the crossover on top of the mathematical proof; and (b)
    keep the crossover parameter isolated and platform-calibrated (or
    dynamically determined at runtime where appropriate), never baked into
    language semantics or altered by whether instrumentation/metering is active.
- **Deterministic collections:** Prefer dense `Vec` indexed by `u32` ID,
  `BTreeMap`/`BTreeSet`, or sorted slices. Use `zed_hash::FastHashMap` only for
  lookup-only tables and **never** iterate hash maps in order-sensitive paths
  without sorting by a canonical key first.
- **Intern symbols:** Represent identifiers and atoms with `zed_intern::SymId`
  (`Copy`, 4 bytes), never `Arc<str>` or `String` map keys.

---

## 5. Type-Driven Design, Typed Errors & Zero Production Panics

- **Make illegal states unrepresentable:** Prefer enums carrying their data over
  parallel booleans or correlated `Option`s.
- **Exhaustive `match` on internal enums:** Avoid `_ =>` catch-alls on
  crate-owned enums so adding variants forces explicit handling everywhere.
- **Typed library errors:** Every library crate exposes a `thiserror` error
  enum preserving causes via `#[from]`/`#[source]`. Never return
  `Result<T, String>` from public library APIs. Binary crates (`zedc`, `xtask`)
  may aggregate errors with `anyhow::Result`.
- **Zero production `.unwrap()`, `panic!()`, `todo!()`, `unimplemented!()`, or
  `dbg!()`:** Enforced by workspace Clippy lints. Use lazy `*_else` combinators
  (`unwrap_or_else`, `ok_or_else`, `map_or_else`) whenever fallbacks compute or
  allocate. Keep `Drop` non-panicking.

---

## 6. Strict `unsafe` Boundaries & Workspace Lints

- `unsafe_code = "forbid"` is the workspace default across all compiler, kernel,
  solver, and `xtask` crates.
- Only low-level runtime/FFI/JIT/allocator crates (`zed-rt`, `zed-codegen`,
  `zed-benchkit`) may replicate the workspace lint table with
  `unsafe_code = "deny"`. Every `unsafe` block inside those crates must carry a
  local `#[expect(unsafe_code, reason = "...")]` attribute and an immediately
  preceding `// SAFETY:` comment (`undocumented_unsafe_blocks = "deny"`).
- `#[allow(...)]` is denied workspace-wide; justified suppressions must use
  `#[expect(lint, reason = "...")]`.
- Never use `#[ignore]` on tests.

---

## 7. Write "Zed-esque Rust" (Bootstrap-Ready Style)

Write all Rust compiler, kernel, and solver code so that reimplementing the
compiler in **Zed itself** is direct and mechanical:

1. **Pure value-to-value data-flow passes:** Structure every pass as a clean
   acyclic transformation over immutable inputs returning explicit outputs
   (`Source -> Ast -> Resolved -> Checked -> Zir -> OptZir -> Object`). Keep
   arena/builder mutation strictly encapsulated inside local builders—zero
   tangled mutable object graphs or spooky action at a distance.
2. **Direct 1-to-1 Zed idioms:** Favor plain structs, algebraic enums (tagged
   unions), flat indexed tables (`u32` handles), explicit `Result` error enums
   (mirroring Zed's `T | #atom` failure-as-data), clean map/filter/fold
   pipelines, and explicit loop/generation state.
3. **Avoid non-Zed-translatable Rust tricks:** No complex lifetime-soup borrow
   webs, no proc-macro magic or deep trait-level type gymnastics, no `Deref`
   coercion tricks, no `Cell`/`RefCell`/`Mutex`/`OnceLock`/`thread_local!`, no
   `Rc`/`Arc`, no fake-`async`, and no `unsafe` in compiler/solver/kernel
   crates.
4. **Bootstrap-ready boundaries:** Keep every crate, file (`<= 500–800 LOC`),
   and function (`<= 60–100 LOC`) small, self-contained, and cleanly typed so
   each module ports cleanly into self-hosted Zed.

---

## 8. Definition of Done

Every change must pass the complete workspace checks before landing:

```bash
cargo run -p xtask -- check
```

which runs:
1. `cargo run -p xtask -- check-dag` (crate DAG layers, acyclicity, lint hygiene, `docs/plan_dag.md` verification)
2. `cargo fmt --all -- --check`
3. `cargo clippy --workspace --all-targets --all-features -- -D warnings`
4. `cargo test --workspace --all-targets --all-features -- --test-threads=1` and `cargo test --workspace --doc --all-features`
5. `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps --all-features`

Performance-sensitive passes must additionally pass `zed-benchkit` `n` vs `8n`
scaling checks (`< 10.5x` hard ceiling, `<= 9.0x` preferred, using
`zed_benchkit::black_box`/`keep` barriers and optional `ThroughputReport`
metadata) under `cargo run -p xtask -- bench` (which runs
`ZED_BENCH_REQUIRE_PMU=1 cargo test --workspace --all-features --profile bench-test -- --test-threads=1`).

### Mandatory Audit Regression Tests & Benchmarks

Whenever any defect is discovered during an audit or multi-reviewer review and
confirmed against the specification, its existence proves that the tests and/or
benchmarks merged with the original code failed to catch it. Therefore:

1. **Functional, soundness, verifier, parity, and hygiene defects:** Every
   confirmed fix must add a dedicated, non-vacuous unit, integration, or 4-way
   differential parity regression test that exercises the exact broken case
   (failing without the fix and passing with it).
2. **Complexity, scaling, and allocation defects:** Every confirmed fix must
   add a dedicated `zed-benchkit` hardware-PMU `1x` vs `8x` scaling benchmark
   (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`, explicit
   `BytesExpectation::{MustAllocate, ExpectZero}`, zero setup/teardown noise
   inside measured closures) reproducing the exact broken workload shape.
3. **Verification enforcement:** Missing or vacuous regression tests or scaling
   benchmarks for any confirmed audit fix are blocking rejections during peer
   verification and subsequent review rounds.
