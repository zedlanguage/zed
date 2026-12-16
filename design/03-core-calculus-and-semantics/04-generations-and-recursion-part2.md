# Generations and Recursion (Part 2 (§4.6))

> **Previous:** [Part 1 (§4.1–§4.5)](./04-generations-and-recursion.md)

## 4.6 Two Iteration Orders, Push-Mode State, Retention Windows, and Termination

### Two Orders, Two Loops — No Third

**Normative.** Every stateful or recursive computation is ordered either by
**information** or by **time**:

| Order | Kernel Generator | Mathematical Structure | Execution Freedom |
|---|---|---|---|
| **Information** | `fix` (`Lattice` or `Definedness`) | Monotone inflationary steps on join-semilattice with ACC / `p`-stability, or partial-map definedness lattice | Chaotic / asynchronous / wavefront / coordination-free parallelism; unique least fixed point |
| **Time** | `gen` | Arbitrary step function over explicit clock `Gen -> T` with guards and checkpoints | Sequential across dependent steps; key-only work parallel across counted steps |

A `loop` elaborates to `fix` when its step satisfies the `T-Fix` monotonicity,
totality, and chain premises with no semantically active guard (or a
convergence guard); any active `while`/`until`/`break;` forces `gen`.
Monotonicity checking for `fix(Lattice)` is **fail-closed across the entire
update cone**:

- Every branch condition (`if` / `match` scrutinee) governing a lattice update,
  every payload inserted under an absence guard, and every user function called
  along the update path **MUST** be statically proved monotone with respect to
  the lattice order (non-monotone tests such as `!s.contains(k)` guarding a
  lattice union, or unverified calls `s.union(f(s))`, are rejected from
  `fix(Lattice)` and MUST elaborate to `gen` instead).
- Lattice carriers **MUST** carry a static ACC / finite-height witness (for
  example, finite-domain sets or bounded integer intervals; unbounded `int`
  under `max`/`min` lacks ACC and MUST NOT classify as terminating
  `fix(Lattice)` without explicit finite bounds) and **MUST** be total on the
  carrier (zero loose failure atoms).

### Push-Mode State and One-Writer Disjointness

A generation variable or piecewise indexed family may be written in push style
(`x' <- e` inside a loop; `x[i + 1] <- e` in an indexed definition) or split
across multiple piecewise equations:

<pre><code>x[i <b>in</b> 0..&lt;warm] = coldStart(i);

x[i <b>in</b> warm..&lt;n] = anneal(x[i - 1]);</code></pre>

Inside a `loop`, `x[i + 1] <- e` is rejected (repair: `x'[i + 1] <- e`,
writing entry `i + 1` of the frame being built). Across all writers targeting a
family, target domains **MUST** be **provably pairwise disjoint** — checked in
`O(w log w)` for sorted intervals, residue classes of a common modulus,
distinct waves, and full ancestor branch-path exclusivity across nested
`if`/`match` arms — OR arbitrated by an explicit reducer (`with reducer((+))`).
Disjointness checking is **fail-closed**: whenever two writers are neither
proved disjoint nor provably colliding, the checker **MUST** emit a mandatory
`#assertEmpty` proof obligation (or reject compilation if undischarged) and
**SHALL NEVER** silently accept an unverified overlap. Gaps between pieces are
absences (`#notFound`), never collisions.

### Inferred Retention Windows and Zero-Copy Reuse

**Normative.** Semantically, `x` denotes its entire history `Gen -> T`.
Physically, the compiler computes the maximum **dependence distance** across
all readers of each variable independently:

- `x[i - 1]` → window `1`; `x[i - 2]` → window `2`; bounded dynamic
  `walk::frames[t - k].x` (`k : int[1..=W]`) → window `W`;
  `::frames with bound(n)` → window `n`; full scan compressed to running
  accumulator → window `1`. Unbounded, zero-offset, or forward lookbacks are
  compile-time errors and NEVER collapse to window `0`.
- **Floor = 0 (static in-place overwrite):** Whenever every read of old `x`
  precedes the write `x'` in the dependency partial order, the required window
  is **`0`**: the update overwrites storage in place with zero copy and zero
  runtime reference-count branch (static Perceus reuse; see
  [Part V: ZIR & Memory](../05-compilation-and-runtime/01-zir-and-memory.md)).
- Stored collections (`with store(...)`) lie outside retention inference; their
  durability and history belong to the external store.

### Termination, `total` Mode, `@fuel(n)`, and Negative Recursive Types

**Normative.**

- **Possible divergence is a static facet, never a value:** No expression
  returns `#diverges`.
- **Descent evidence & ZIR-bound `TerminationCert` (DDG Tier 3):** Loops and
  recursions with a strictly decreasing, lower-bounded measure (either inferred
  from guards/structural recursion or declared via `@measure(e)`, including
  multi-variable linear variants such as `hi - lo` and conditional step updates)
  are proven terminating and emit a ZIR-bound **`TerminationCert`** checked
  independently by `zed-verify`. Every `TerminationCert` **MUST** bind directly
  to the ZIR graph:
  - A `BoundedLoop` certificate **MUST** verify the actual ZIR `Theta` loop
    guard, step updates, and finite domain / Farkas variant constraints (never
    merely counting `Theta` regions).
  - A recursive-function certificate (`StructuralDescent`, `NumericDescent`,
    `LexicographicRank`, `ExplicitMeasure`, or `FiniteCombinator`) **MUST**
    jointly verify both recursive call-edge descent AND every embedded `gen` /
    `Theta` or `fix` loop inside the recursive body (a structurally descending
    function containing an unverified infinite inner loop is NOT terminating).
- **`total` compiler mode and `@fuel(n)`:** Under `total` mode, any loop or
  recursion lacking descent evidence is rejected unless bounded explicitly with
  `@fuel(n)` (`n : int[1..]` compile-time constant; no implicit default). Each
  step or recursive call consumes 1 unit of fuel; exhaustion returns
  `#fuelExhausted` (`sim : S | #fuelExhausted` on loops).
- **Negative recursive types:** Zed permits recursive types with negative
  occurrences (such as `type Loop = (Loop) -> int` or
  `type Visitor = (Node, Visitor) -> int`), unlike strict-positivity proof
  assistants. Any call through a value whose unfolded type contains a negative
  recursive occurrence (across records, tuples, atoms, both sides of arrows,
  refinements, facets, unions, intersections, complements, and mutually
  recursive definitions) is classified statically as potentially non-terminating
  (requiring `@fuel(n)` under `total` mode and carrying the non-total facet for
  scheduler demand-honesty).

---

## Cross-References

- Kernel `fix`, `gen`, definedness lattice, and schedule determinism:
  [Chapter 1: Kernel Calculus](./01-kernel-calculus.md)
- Streams, hierarchical waves, and DBSP incremental generations:
  [Chapter 5: Streams, Waves & DBSP](./05-streams-waves-and-dbsp.md)
- Stored collection transactions and carried-state bounded growth:
  [Chapter 6: Ports, Capabilities & Units](./06-ports-capabilities-and-units.md)
- Perceus in-place reuse and memory planning:
  [Part V: ZIR & Memory](../05-compilation-and-runtime/01-zir-and-memory.md)
