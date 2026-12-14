# Ports, Capabilities, and Compilation Units (Part 2 (§6.8–§6.11))

> **Previous:** [Part 1 (§6.1–§6.7)](./06-ports-capabilities-and-units.md)

## 6.8 Stored Collections and Schema Agreement

**Normative.** Attaching `with store(postgres(...))`, `with store(file(path, format))`
(requiring a `Codec` for read-write stores), or `with store(kv(endpoint))`
elaborates the collection to a `port`:

1. Fusion, erasure, and retention inference stop at the store boundary (reads
   stay demand-driven; queries push down to the store's index/planner).
2. The `store` facet never propagates to derived collections.
3. Every `store` names a **compile-time pinned schema artifact** (e.g.,
   `sql("db/orders.sql")` — never a live database at compile time), elaborating
   to `K ->? V` with mandatory non-null primary key / unique index (preserving
   `#notFound` for missing rows vs stored `#none` for SQL `NULL`).

### Bidirectional Subtyping Agreement and Drift Handshake

- **Reads:** Require `StoreRow <: ProgramRow` (width subtyping allows
  projecting only needed columns).
- **Writes:** Require `ProgramRow <: StoreRequiredCols` (covering every
  `NOT NULL` column without a default, checking widths like `varchar(80)` and
  `int32` at compile time).
- **Collisions:** On `#transactional` stores, a unique constraint can discharge
  a remap collision via a checked `| #collision` return type (disallowed under
  `#raw`).
- **Startup catalog handshake:** Before the first query, the runtime compares a
  fingerprint of the **used columns** against the live catalog (failing loudly
  on schema drift; opt-out `check: #off` is logged as `Assumed(site)`).
- **Generation transactions:** Primed updates to stored collections accumulate
  a delta and commit wave-atomically at the generation boundary (no `initial`
  statement required; opt-out `commit: #perWrite`).

---

## 6.9 Boundedness, Derived Queue Sizes, and Port Overflow Policies

**Normative.** Every accumulating collection or queue must be bounded.

### Overflow Policies Belong Strictly to Ports

Only a port's own input/output/call buffer may declare `with bound(n, overflow: policy)`
(`#block`, `#dropOldest`, `#dropNewest`, `#full`; or `bound(#window)` matching
derived reader look-ahead). Declaring `overflow:` on a non-port value is
rejected — **no blocking data structure can be written in pure Zed**.

| Port Kind | Default Policy (Explicit in Kind Decl) | Permitted Policies |
|---|---|---|
| Pausable input (`stdin`, `files`, child `stdout`/`stderr`, socket `input`) | `bound(#window, overflow: #block)` | `#block`, `#dropOldest`, `#dropNewest` |
| `listen` | `bound(#window, overflow: #block)` | `#block`, `#dropNewest` |
| Outputs (`stdout`, `stderr`, file write, child `stdin`, socket `output`, `log`) | `bound(#window, overflow: #block)` | `#block`, `#full`, `#dropOldest`, `#dropNewest` |
| Call ports (store, FFI, peer, `randomBytes`) | `bound(#window, overflow: #block)` | `#block`, `#full` |
| Non-pausing sources (`clock`, input devices, datagram socket) | **None** (must declare policy or `coalesce`) | `#dropOldest`, `#dropNewest`, `coalesce` |
| `m.signals` | Fixed 1 unread slot per signal (second stops run) | None |

- **`v::batches`:** A read-only input view returning `Stream([T])` of non-empty
  arrival batches up to the port's bound (recorded for replay).
- **Threadless blocking:** Waiting on `#block` suspends the region continuation
  on a FIFO waiter list or toggles `epoll` interest (`EPOLLIN` off when full)
  without holding an OS thread or polling.

### Derived Internal Queue Sizes and Deadlock Freedom

For any internal stream queue `q` with smallest enclosing writer region `W`,
its **derived size** is `1 + max key pushed to q ordered before any non-q value
of W read outside W` (`1` if none), computed in `O(n + e)` via one reverse
topological pass. Holding every queue at least at its derived size eliminates
artificial capacity wait cycles (proved by marked-graph token conservation).
Writing `bound(n)` without `overflow:` on an internal queue checks
`n >= derived_size` at compile time.

### Carried State Inside Loops and Recursions

Identified via Tarjan SCCs + offline LCA (`O((R + Q)·α(R))`). A collection both
written and read inside a loop or recursion is **carried state** (blocking
structures are forbidden inside cycles) and must prove bounded growth by one of
three rules:
1. The loop/recursion has a proven step or call bound.
2. Each step removes at least as many entries as it adds.
3. Each entry added maps 1-to-1 to a fresh key inserted into an input-bounded
   domain (e.g., DFS worklist paired with a visited set over graph nodes).

---

## 6.10 Capability Grants and Foreign Library Tables

**Normative.** A unit under a different package root than its importer is a
**dependency**. With no grant, a dependency reaches **no** foreign library,
store, or self-declared port (ports passed as call arguments need no grant).

- **`grants` in `zed.manifest`:**
  `grants = "vendor.geo: foreign(c); vendor.db: store(postgres), port(Socket);";`
  Grants are **transitive and intersectional**: every manifest along an import
  chain must grant a reached capability (`O(c + p log g)` reachability walk
  from `main` or library exports). Own-unit `foreign(lib)` entries also
  authorize foreign assertions under `--strict`. Short manifest aliases
  canonicalize deterministically to their `port(...)` forms during grant
  matching (`crates/zed-resolve/src/manifest.rs::Capability::canonical`):
  `fs` → `port(Files)`, `clock` → `port(Clock)`, `rand` → `port(Random)`,
  `proc` → `port(Process)`, `net` → `port(Socket)`, and `pmu` / `bench` →
  `port(Pmu)`.
- **`libraries` in `zed.manifest`:**
  `libraries = "sqlite: x86_64-linux = libsqlite3.so.0, x86_64-windows = sqlite3.dll;";`
  The **root package's** table alone maps `@foreign` library names per target
  (`<arch>-<system>`), preventing dependencies from redirecting granted names.
  `c` is reserved for the target's C library; conflicting dependency mappings
  stop the build; declaring one C symbol under two library names resolving to
  the same physical file is rejected (`O(d log d)`). Both `grants` and
  `libraries` enter the build's content address.

---

## 6.11 Compilation Units, Imports, and Content-Address Pins

**Normative.**

- **Units and manifest:** Each `.zed` file is a static namespace named by its
  dotted path from the nearest enclosing `zed.manifest` (holding string-literal
  bindings only: `prelude`, `grants`, `libraries`, `compiler`, `options`,
  `cprefix`, `version`). Units are not first-class values.
- **Declarations only at top level:** A unit's top level accepts declarations
  only (no top-level pushes, `while`/`until`/`break`/`return`, or executable
  statements — eliminating import-time side effects).
- **Visibility (`local`):** Top-level declarations are exported by default;
  `local` hides a declaration (or a `struct` field!) from external naming
  without changing structural equality, hashing, or printing. Outside its
  defining unit, reading, constructing, pattern-matching, or structurally
  matching a `local` struct field is rejected — providing ML-style abstract
  data types with zero extra keywords.
- **Imports and acyclic graph:** Three forms (`import a.b;`, `import a.b as g;`,
  `import a.b.{x, T};` — **no wildcard imports**), valid in any scope. The
  import graph is strictly acyclic (verified linearly via Tarjan SCCs with
  canonical cycle reporting). Re-exporting requires an explicit definition
  (`f = b.f;`).
- **Four-tier resolution order:** (1) enclosing block scopes + block imports,
  (2) unit top-level (incl. `local`), (3) top-level selective imports, (4)
  manifest `prelude` unit. Ambiguous selective imports are rejected at use
  sites (never ranked by import order). Function overload sets merge across
  tiers (2)–(4): disjoint arrow domains compose freely across units, while
  overlapping incomparable arrows are rejected (repaired by qualified call).
- **Content-address pinning (`@hash` and `zed.pins`):**
  1. **Unit `@hash`:** The build writes `import geometry.shapes @hash("...");`
     hashing exported declarations (immune to comments, formatting, and local
     binders; sensitive to exported names, fields, and public callable
     parameter names). Re-pinning reports
     interface/port diffs and executes the old unit's `test` tables against the
     new exports.
  2. **Compile-time `buildFile(path)` pins:** Files read at compile time
     (relative path staying inside package root, decoded via standard codec
     layers `via`) pin the file hash alongside every elaborated type and
     computed top-level value in `zed.pins`.
  3. **Dependency `bytes` pins:** Every dependency package gets a framed
     BLAKE3-256 hash (`bytes <hex> <pkg>`) over every file and symlink target
     under its root, verified **before lexing** (`O(b + f log f)`). If a
     compiler upgrade changes `@hash` canonical rules while `bytes` matches,
     `zedc` auto-repins `@hash` with a diagnostic report; if `bytes` differs,
     the build halts immediately before parsing.

---

## Cross-References

- Kernel `port` generator, `T-Port`, Law 23, and pure-region context:
  [Chapter 1: Kernel Calculus](./01-kernel-calculus.md)
- `Signal` closed atom union and failure bubbling:
  [Chapter 2: Values, Equality & Failure](./02-values-and-equality.md)
- Composable byte/text/format codecs (`via` and `then`):
  [Section 3.8](./03-collections-and-remapping-part2.md#38-layered-codecs-via-and-then)
- Streams, hierarchical wave stamps, and DBSP incremental execution:
  [Chapter 5: Streams, Waves & DBSP](./05-streams-waves-and-dbsp.md)
- FFI memory ownership, releases, and security taint tracking:
  [Part V: FFI & Interoperability](../05-compilation-and-runtime/06-ffi-and-interoperability.md)
