# Values and Equality (Part 2 (§2.6–§2.7))

> **Previous:** [Part 1 (§2.1–§2.5)](./02-values-and-equality.md)

## 2.6 Failure as Data and Atom Bubbling

**Normative.** Zed has **no exceptions, no panics, and no hidden throw
channels**. Every runtime failure is an ordinary tagged atom value (such as
`#divByZero`, `#notFound`, `#outOfBounds`, `#invalid`, `#ioError(...)`).

### Loose Atoms vs Named Atom Families

- **Loose failure atoms** (`#notFound`, `#outOfBounds`, `#divByZero`, `#invalid`,
  `#ioError(...)`, `#timeout`, `#full`, `#badEncoding(...)`, `#syntaxError(...)`,
  `#parseError(...)`, `#exists`, `#missing`, `#skippedByBreak`, `#fuelExhausted`)
  are not wrapped in a closed nominal type and **bubble automatically** through
  strict expressions and `map` when not explicitly consumed.
- **Named atom families** (declared closed unions such as `type IoReason = ...`,
  `type Signal = ...`, `type FileKind = #file | #dir | #link | #other`, or user
  `type Color = #red | #green | #blue`) are ordinary algebraic values; they
  never bubble implicitly and are inspected with `match` or `==`.

### Explicit `else` Recovery (No Bare `else`)

**Normative.** Recovery from loose failure atoms uses `else` with an **explicit
atom pattern list**:

<pre><code><i>// Single atom recovery</i>
rate = total / count <b>else</b> <b>#divByZero</b> -&gt; 0r;

<i>// Multiple atom recovery</i>
cfg = main::files["app.json"] <b>else</b> (<b>#notFound</b> | <b>#ioError</b> | <b>#badEncoding</b>) -&gt; "{}";</code></pre>

- Writing bare `e else d` without a pattern + `->` is a fail-closed parse
  error (`E_SYN_BARE_ELSE`), and chaining `e else ... else ...` is rejected
  (`E_SYNTAX_CHAINED_ELSE`); combine distinct atom fallbacks into one `else`
  clause (`e else #a -> d1, #b -> d2` or braced `e else { #a -> d1, #b -> d2 }`).
  Explicit wildcard `e else #_ -> d` (or `e else _ -> d`) is accepted as an
  explicit catch-all, while listing the exact failure atom(s) (`else #atom -> d`,
  `else (#a | #b) -> d`, or multi-arm `else #a -> d1, #b -> d2`) is strongly
  preferred (and mandatory in self-hosted `zed/selfhost/` code) so adding a new
  failure mode upstream never disappears silently into an unrelated fallback.
- An `else` clause listing an atom statically proved absent from `e`'s type
  emits an **unreachable `else` diagnostic** (with repair removing the dead
  atom).
- Atoms in `e` that are **not** listed in `else (...)` pass through unchanged
  and keep bubbling.

### All-or-Failures Argument Bubbling and `#errs` Merge

When a strict operation or call receives multiple operands:

- If exactly one operand yields a loose failure atom `#a` (and all others yield
  valid values), the operation produces `#a` without executing its body.
- If multiple independent operands fail (e.g., `f(a, b)` where `a` yields
  `#notFound` and `b` yields `#divByZero`), the failures merge into
  `#errs(items)` carrying the deduplicated set of failure atoms and their
  keypath origin sets, preserving sibling errors rather than masking one behind
  another.
- A static type error in a sibling operand is never masked by a runtime failure
  in another operand.

### The Ten Hard Boundaries Where Bubbling Stops

Loose failure atoms stop bubbling at exactly **ten boundaries**:

1. **`else #a -> d`**: Consumes listed atoms and evaluates `d`; unlisted atoms
   continue bubbling.
2. **`match e { ... }`**: Scrutinee is inspected directly as data; arms match
   atoms explicitly.
3. **`e is T` / `e is #a`**: Tests atom membership and returns a `bool`.
4. **`==` and `!=`**: Compare atoms structurally as values (`#notFound == #notFound`
   is `true`).
5. **Tuple construction `(e1, e2)`**: Stores each operand's value (or atom) in
   its tuple slot without aborting the tuple.
6. **Record construction `{ f: e }` and `r with { f = e }`**: Stores atoms in
   their fields without failing the surrounding record.
7. **Family / array / map construction and `fam` / `for` bodies**: An entry
   expression yielding `#a` stores `#a` at that key `k` rather than collapsing
   the entire family (so per-key failures remain inspectable with
   `m.where(v -> v is #atom)`).
8. **Callee parameters admitting the atom**: Calling `f(x)` where `f`'s
   parameter type explicitly includes `#a` (or `FoldOp::Func` with
   `consumes_atoms == true`) passes `#a` directly into `f`.
9. **Short-circuit logic and conditionals (`&&`, `||`, `implies`, `if`)**:
   Follow the exact truth table below.
10. **Loop guards and unread port acknowledgments**: A guard (`while`/`until`)
    yielding an atom terminates the loop and returns that atom as the loop's
    value; an unread failing push acknowledgment bubbles out of its enclosing
    block as that block's value.

### Short-Circuit Atom Truth Table

**Normative.** Short-circuit operators evaluate left-to-right and stop when the
left operand determines the Boolean result, even if the right operand would
fail:

| Expression | Left = `false` | Left = `true` | Left = `#a` |
|---|---|---|---|
| `lhs && rhs` | `false` (`rhs` skipped) | `rhs` (yields `#b` if `rhs == #b`) | `#a` (`rhs` skipped) |
| `lhs \|\| rhs` | `rhs` (yields `#b` if `rhs == #b`) | `true` (`rhs` skipped) | `#a` (`rhs` skipped) |
| `lhs.implies(rhs)` | `true` (`rhs` skipped) | `rhs` (yields `#b` if `rhs == #b`) | `#a` (`rhs` skipped) |
| `if c { t } else { f }` | evaluates `f` (`t` skipped) | evaluates `t` (`f` skipped) | `#a` (both skipped) |

### Parallel Temporal Short-Circuit Operators (`&&&` and `|||`)

**Normative.** Whereas `&&` and `||` serialize operands in strict left-to-right source order, Zed provides parallel **temporal short-circuit** Boolean operators **`&&&`** (parallel AND) and **`|||`** (parallel OR):

<pre><code>ok = checkFast(x) &amp;&amp;&amp; checkHeavyA(x) &amp;&amp;&amp; checkHeavyB(x);

found = searchIndexA(q) ||| searchIndexB(q) ||| searchIndexC(q);</code></pre>

1. **Flat N-ary parallel eligibility, cost-gated splitting, and temporal cancellation:**
   - A homogeneous chain `e_1 &&& e_2 &&& ... &&& e_k` (`k >= 2`) flattens into a single N-ary unordered conjunction (`ParAnd`), and `e_1 ||| e_2 ||| ... ||| e_k` flattens into a single N-ary unordered disjunction (`ParOr`).
   - **Permission, not mandatory thread spawning:** Writing `&&&` or `|||` authorizes unordered concurrent evaluation and temporal cancellation, but does **not** force the compiler or runtime to spawn OS tasks for minuscule operands. The static execution planner ([Part V, 05 §3.5](../05-compilation-and-runtime/05-runtime-and-parallelism.md#35-static-operand-level-fork-point-planning-speculative-branching-and-coarsened-sub-dag-chunk-scheduling)) evaluates cheap operands (`W_ub < tau_fork`) inline first (in ascending cost order as a zero-overhead fast filter) and only emits a `CancelGroup` / stealable fork over the remaining `>= 2` nontrivial operands (`>= tau_fork`, or behind a `ForkMode::Guarded` runtime size predicate). Static checking rules (effect/port restrictions, non-narrowing, symmetric constant pruning) always hold uniformly regardless of whether a site lowers inline or forks.
   - **Temporal short-circuiting:** When nontrivial operands execute concurrently under a `CancelGroup`, as soon as **any** operand finishes with the absorbing value (`false` for `&&&`, `true` for `|||`), the group immediately cancels/kills all remaining sibling tasks (recursively cancelling nested parallel tasks) because those branches can no longer change the Boolean outcome, waits for structured teardown so all Perceus reference counts drain cleanly (`live_objects() == 0`), and returns that absorbing Boolean. If no operand produces the absorbing value, the expression returns `true` (for `&&&`) or `false` (for `|||`) once all `k` operands complete.
2. **Strict static effect and port-order restrictions via backward demand-cone tracing (checked post-specialization):**
   - **General concurrent-operand rule vs. cancellable `&&&`/`|||` (Normative):** Because Zed evaluates expressions and statements in **data-dependency / demand-driven (lazy / pull) order** rather than textual line order and is free to parallelize across **any** operator (`x + y`, `f(x, y)`, `(x, y)`, `[x, y]`), **two unordered sibling demand cones** anywhere in Zed **MUST NOT** both carry `writesExternal`, both carry `readsOrderDependentExternal`, or mix a write with an order-dependent read (`E_CONCURRENT_EXTERNAL_EFFECT`; see [Section 6.1](./06-ports-capabilities-and-units.md#implicit-external-effect-facts-readsexternal-and-writesexternal)):
     <pre><code>x = readPort();

y = readPort();

z1 = x + y;  <i>// REJECTED (E_CONCURRENT_EXTERNAL_EFFECT): x and y are unordered lazy reads!</i>

z2 = f(x) &amp;&amp;&amp; f(y);  <i>// REJECTED (E_PAR_BOOL_ORDER_DEPENDENT_READ): same race + cancellation hazard!</i></code></pre>
     For non-cancelling operators like `+`, sequencing `y = @after(x) readPort();` establishes a strict order `x ≺ y` so `z1 = x + y;` becomes valid (both operands execute unconditionally without cancellation). For **cancellable** `&&&` and `|||`, a sibling short-circuiting can kill an unforced read or write before or mid-flight, so **even a single** unforced `writesExternal` or `readsOrderDependentExternal` anywhere in $`\text{DemandCone}(e_i)`$ is forbidden — backward demand tracing (`O(V + E)` memoized) stops **only** at strict pre-evaluation boundaries: strict function/wave/generation inputs, or bindings explicitly sequenced and forced **prior to the `&&&`/`|||` expression itself** via `@after(...)` (`x = readPort(); y = @after(x) readPort(); @after(y) (f(x) &&& f(y))`). Every expression and unforced binding in $`\text{DemandCone}(e_i)`$ **MUST** satisfy both rules below:
   - **No external writes (`E_PAR_BOOL_WRITES_EXTERNAL`):** Nothing in $`\text{DemandCone}(e_i)`$ **MAY** carry `writesExternal`. Because operands run concurrently and may be cancelled at arbitrary points when a sibling short-circuits, external writes would cause unpredictable, schedule-dependent side effects. The error diagnostic **MUST** explain this reason explicitly, render the demand trace chain (`operand -> binding -> callee -> write site`), and offer replacing `&&&`/`|||` with sequential `&&`/`||`.
   - **No order-dependent external reads (`E_PAR_BOOL_ORDER_DEPENDENT_READ`):** Nothing in $`\text{DemandCone}(e_i)`$ **MAY** carry `readsExternal` **unless** every reachable external read is statically classified as **order-independent** (`orderIndependentRead`, e.g., OS entropy `randomBytes`, immutable `main::args`, snapshot `m.env`, or a read-only port explicitly declared `with orderIndependent()` / `commutes(#interchangeable)` excluding clocks; see [Section 6.1](./06-ports-capabilities-and-units.md#implicit-external-effect-facts-readsexternal-and-writesexternal)). Order-dependent ports (`m.stdin`, `main::files`, `fs::dir`, stores, clocks `now()`/`wallTime()`/`systemZone()`, sockets, child process streams, unannotated `@foreign`) are statically rejected — even when written in earlier unforced bindings (`x = readPort(); y = readPort(); f(x) &&& f(y)`) — because under lazy/pull evaluation concurrent branches can still demand reads from the same port in a race-condition-dependent order (or cancel a branch before/during a read), causing downstream logic to behave indeterminately. The error diagnostic **MUST** explain this reason explicitly (including why an unforced earlier binding does not serialize lazy reads), render the demand trace chain (`operand -> unforced binding -> port read`), and offer **sound** repairs: replacing `&&&`/`|||` with sequential `&&`/`||`, or explicitly pre-sequencing and forcing the reads before the parallel Boolean expression with `@after(...)` (never merely hoisting into a plain unforced binding!).
   - **Dead-branch & specialization synergy:** Because effect checks settle after `CompileDag` specialization quiescence ([Part V, 02 §2.10](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md#210-call-site-polyvariant-specialization-canonical-post-fold-deduplication-and-quiescent-fact-wave-propagation)), a specialized call whose external write or order-dependent read branch was statically pruned (`maybeLog(false)`) satisfies both `E_CONCURRENT_EXTERNAL_EFFECT` and `E_PAR_BOOL_*` cleanly.
3. **Symmetric compile-time constant pruning & narrowing rules:**
   - Unlike sequential `&&`/`||`, `&&&` and `|||` are **symmetric** on compile-time absorbing constants: if **any** operand in `e_1 &&& ... &&& e_k` is statically proved `false` (or `true` in `|||`), **all** sibling operands — both to the left and to the right — are statically pruned by `GuardSelect` (contributing zero runtime tasks and zero propagated facts/taints/reads).
   - **No cross-operand narrowing:** Because operands run concurrently, `e_i` does **not** narrow variables inside sibling `e_j` (`x != 0 &&& 10 / x > 2` does not prove `x != 0` in the right operand; use sequential `&&` when left-to-right guard narrowing is required).
   - **Downstream narrowing preserved:** After `e_1 &&& ... &&& e_k` evaluates to `true` (e.g., in the `then` branch of `if (a &&& b)`), all operands' truth facts hold simultaneously; after `e_1 ||| ... ||| e_k` evaluates to `false` (e.g., in the `else` branch of `if (a ||| b)`), all operands' negated facts hold simultaneously.
4. **Failure atoms and `@cryptosafe`:**
   - On failure-free `bool` operands, `&&&` and `|||` are **100% deterministic** across any core count (matching `&&`/`||` on all terminating inputs, and terminating whenever any operand yields the absorbing Boolean even if a sibling would diverge).
   - If an operand yields a loose failure atom `#a` before any absorbing Boolean arrives, the task group cancels remaining siblings and bubbles `#a` (or `#errs(...)` if multiple fail concurrently before cancellation takes effect). The rare absorbing-Boolean-vs-failure race on operands with unhandled failure atoms is enumerated explicitly in the Determinism Contract ([Section 6.1](./06-ports-capabilities-and-units.md#determinism-contract)); `--strict` warns on unhandled failure atoms inside `&&&`/`|||` offering `else #a -> ...`.
   - Inside `@cryptosafe`, `&&&`/`|||` on secret operands automatically executes full-scan branch-free (`ctselect`, zero temporal cancellation) with a build note so secret timing is never leaked.

### Operations That Always Fail (and Six Explicit Limits)

**Normative.** If static domain analysis proves that an operation can **only**
produce a failure atom for every reachable input — such as `x / 0`,
`xs[xs::len]` on `0..<xs::len`, or `#insert` at a key proved present — the
compiler **rejects the program at compile time** as an operation that always
fails.

This rejection is bounded by six explicit limits so legitimate idioms remain
writable:
1. Explicit atom literals (`#invalid`, `#notFound`) are values, not failing
   operations.
2. Unreachable branches narrowed away by prior conditions (`if false { ... }`)
   are checked for deadness rather than always-fail.
3. Generic or polymorphic definitions are checked against their declared
   interface bounds, not only concrete empty instantiations.
4. Test tables explicitly expecting a failure atom (`"bad" -> #invalid`) accept
   the expected failure row.
5. External port failures (`#ioError`, `#timeout`) are never proved "always
   failing" from static domains alone unless a declared test double forces them.
6. Explicit `#bug(...)` assertions follow the `--strict` rule below.

### `#bug`, `--strict`, and `@cryptosafe` Branchless Atoms

- **`#bug(msg:, at:)`:** Represents a programmer-asserted invariant failure. In
  standard builds it evaluates to a `#bug` failure atom; under `--strict`, any
  reachable `#bug` not statically discharged as unreachable is a **compile-time
  error**.
- **`@cryptosafe` branchless atoms:** Inside a `@cryptosafe` function,
  producing, testing, or recovering from secret-dependent failure atoms compiles
  to constant-time branchless tagged selections (evaluating both branches and
  masking with zero secret-dependent control flow or memory access; see
  [Part IV: Facets, Units & Security](../04-type-system-and-verification/04-facets-units-and-security.md)).

---

## 2.7 Signals as a Closed Atom Union

**Normative.** Operating-system signals are represented everywhere — in child
process exit statuses (`#signal(Signal)`) and `main` signal handlers
(`with handles(#sigint)`) — by the closed prelude union `Signal`:

<pre><code><b>type</b> Signal = <b>#sigint</b>
  | <b>#sigterm</b>
  | <b>#sighup</b>
  | <b>#sigkill</b>
  | <b>#sigquit</b>
  | <b>#sigpipe</b>
  | <b>#sigabrt</b>
  | <b>#sigsegv</b>
  | <b>#sigfpe</b>
  | <b>#sigill</b>
  | <b>#sigbus</b>
  | <b>#sigalrm</b>
  | <b>#sigusr1</b>
  | <b>#sigusr2</b>
  | <b>#sigchld</b>
  | <b>#sigstop</b>
  | <b>#sigtstp</b>
  | <b>#sigcont</b>
  | <b>#sigxcpu</b>
  | <b>#sigxfsz</b>
  | <b>#other</b>(number: <b>int</b>);</code></pre>

Because `Signal` is a named atom family, programs inspect it with exhaustive
`match` without coupling to platform-specific signal numbers (only `#other(number:)`
exposes raw host signal numbers for non-standard signals).

---

## Cross-References

- Kernel evaluation rules for equality, ordering, and bubbling:
  [Section 1.8](./01-kernel-calculus-part2.md#18-reference-evaluator-operational-semantics-items-aj)
- Floating-point reductions and canonical balanced trees:
  [Section 3.4](./03-collections-and-remapping.md#34-reductions-canonical-trees-and-scans)
- Domains, interval narrowing, and `@approx` / `Fixed` / `Quant`:
  [Part IV: Numerics & Approx](../04-type-system-and-verification/05-numerics-and-approx.md)
- Signal handling on `main` and child processes:
  [Section 6.4](./06-ports-capabilities-and-units.md#64-main-entry-point-resource-limits-and-signals)
