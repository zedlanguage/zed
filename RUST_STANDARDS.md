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

- **Strict 5-layer crate DAG:** Dependencies flow strictly downward from
  Layer 4 -> Layer 3 -> Layer 2 -> Layer 1 -> Layer 0. `cargo run -p xtask -- check-dag`
  enforces acyclicity, layer ordering, runtime isolation (`zed-rt` has zero
  compiler dependencies), and verifier isolation (`zed-verify` never depends on
  `zed-opt` or `zed-check`).
- **Keep high-fan-in crates tiny:** Layer 0 crates (`zed-span`, `zed-intern`,
  `zed-hash`, `zed-num`, `zed-diag`) and `zed-kernel` hold only minimal stable
  data representations and core operations—never giant solvers or formatters.
- **No `dylib` build hacks:** All library crates build as standard `rlib`s with
  LLD linking and `opt-level = 0` in `[profile.dev]`.
- **Small files and functions:** Target **<= 500–800 LOC** per source file and
  **<= 60–100 LOC** per function. Decompose before any file crosses 1,000 LOC.
  Avoid god-structs and minimize monomorphization bloat via non-generic inner
  functions.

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

## 4. `O(n log n)` Complexity & Determinism by Construction

- **Strict scaling rule:** Every compiler pass, solver path, and runtime
  operation must scale as `O(n log n)` or better. Under `zed-benchkit`, an `8x`
  input-size increase must stay **`<= 9.0x` preferred** and **`< 10.5x` hard
  limit** in both CPU work (retired instructions / wall time) and allocated
  bytes. Never add quadratic escape hatches or widen thresholds to pass tests.
- **Zero result-changing arbitrary thresholds:** No hidden iteration caps,
  round limits, or retry budgets whose crossing changes compiler verdicts.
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
3. `cargo clippy --workspace --all-targets -- -D warnings`
4. `cargo test --workspace`
5. `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps`

Performance-sensitive passes must additionally pass `zed-benchkit` `n` vs `8n`
scaling checks (`< 10.5x` hard ceiling, `<= 9.0x` preferred) under
`cargo run -p xtask -- bench`.
