Zed is a general-purpose programming language built on a single foundational premise: **every program's runtime execution trace is statically proved at compile time to be an acyclic data-dependency graph (DDG)**. Every value is written once and read only after it is complete; the only thing that orders two pure computations is one value depending on another. From that single rule, the compiler parallelizes ordinary code across cores without threads, locks, or `async` function coloring, reclaims memory and OS resources deterministically without a tracing garbage collector or manual lifetime annotations, recomputes only what changed when inputs or live source code edit, and produces bit-identical results at any core count by default.

Around that core, Zed eliminates entire classes of everyday bugs and security flaws statically, without forcing programmers to write proofs or leave familiar syntax behind. Everything in Zed is explicit and obeys **No-Surprises Invariance**: there are no implicit numeric conversions, no user-defined operator overloading, no ambient semantic mode flags, no null, and no unchecked exceptions. A minimal Zed program is already statically typed, parallel, memory-managed, and deterministic before you write a single annotation. Everything added on top—written types, refinement domains, physical units, taint and constant-time policies, laws, proofs, cost bounds, opt-in quantization or approximation, reactive profiles, or hardware placement—is an optional layer that checks or accelerates a program without silently altering its meaning.

This essay explains why Zed exists, the design goals and precedence rules that govern every tradeoff, and how its mechanisms fit into one unified architecture—from the Three-Tier Algebraic DDG and seven-generator pure calculus beneath the surface to unified reactivity, inverse-Futamura live evolution, verifiable optimization certificates, and a self-hosting compiler.

## Contents

1. [Design Goals, Precedence, and Formal Limits](#1-design-goals-precedence-and-formal-limits)
2. [One Premise, One Calculus: Three-Tier Acyclic DDGs, Morphisms, and the 7-Generator Core](#2-one-premise-one-calculus-three-tier-acyclic-ddgs-morphisms-and-the-7-generator-core)
3. [Pause-Free Memory Management: Perceus Reuse and Universal Resource Lifecycles](#3-pause-free-memory-management-perceus-reuse-and-universal-resource-lifecycles)
4. [Set-Theoretic Types, Refinement Domains, and Total Failure Handling](#4-set-theoretic-types-refinement-domains-and-total-failure-handling)
5. [Numbers, Bit-Identical Reductions, and Opt-In Quantization and Approximation](#5-numbers-bit-identical-reductions-and-opt-in-quantization-and-approximation)
6. [State, Time, Effect-Oriented Programming, and Incrementality](#6-state-time-effect-oriented-programming-and-incrementality)
7. [Unified Reactivity, Four-Axis Partial Evaluation, and Live Binary Evolution](#7-unified-reactivity-four-axis-partial-evaluation-and-live-binary-evolution)
8. [Units, Facets, Security, and Vulnerabilities That Cannot Occur](#8-units-facets-security-and-vulnerabilities-that-cannot-occur)
9. [Cost Bounds, Laws, Proofs, Verification-Hardening, and Human+Agent Ergonomics](#9-cost-bounds-laws-proofs-verification-hardening-and-humanagent-ergonomics)
10. [Grammars, Symbolic Math, Foreign Interop, Multi-Tier Targets, and Self-Hosting](#10-grammars-symbolic-math-foreign-interop-multi-tier-targets-and-self-hosting)
11. [Intentional Non-Goals of Zed](#11-intentional-non-goals-of-zed)

---

## 1. Design Goals, Precedence, and Formal Limits

Every mechanism in Zed serves ten explicit design goals (`G1`–`G10`) laid out in the language specification:

1. **Fast, predictable, parallel-by-default execution (`G1`):** Ordinary sequential-looking code exposes maximal safe multicore (and optional GPU) parallelism with zero-allocation native speed on scalar and array kernels.
2. **Safety without ceremony (`G2`):** Memory safety, data-race freedom, bounds safety, null absence, and exhaustive failure handling hold by default without lifetime annotations, manual borrow management, or tracing GC pauses.
3. **Deterministic, reproducible semantics (`G3`):** Pure computations yield bit-identical results across any core count, task schedule, or evaluation order; external nondeterminism enters exclusively through typed, replayable capability ports.
4. **Human and machine ergonomics (`G4`):** Concise, canonical, low-ceremony syntax with one meaning per symbol, fast compilation, concrete counterexamples, and machine-verified closed repair menus—equally clear to human engineers and automated tooling or coding agents.
5. **Scripting-to-systems spectrum (`G5`):** The same language scales smoothly from short unannotated scripts to verified, bounded-memory, zero-allocation systems and numerical code without rewriting as requirements tighten.
6. **Unified semantic core (`G6`):** Arrays, maps, sets, records, blocks, functions, loops, generations, and streams share one morphism model (`K -> V`) lowering into a small, checkable seven-generator kernel calculus.
7. **Opt-in progressive rigor (`G7`):** Types, refinement domains, units, taint, laws, proofs, cost bounds, and precision tradeoffs form optional verification and optimization layers that check or accelerate core code with zero cost when unused.
8. **Explicitness and zero hidden magic (`G8`):** No implicit numeric coercions, no user-defined operator overloading, no silent collision overwrites, and no unchecked exceptions.
9. **Verifiable compilation (`G9`):** Every non-trivial algebraic rewrite, fusion pass, or proof discharge is backed by either a small trusted kernel or an independently verifiable certificate, cross-checked by a 4-way differential oracle.
10. **Self-hosted, modular simplicity (`G10`):** Zed and its standard library (`libzed`) are expressive enough to implement Zed's own compiler cleanly in pure value-to-value Zed with strictly acyclic module structure and `O(n log n)` scaling.

### Goal precedence and inviolable invariants

When goals pull in opposite directions, Zed resolves conflicts in a fixed hierarchy:

- **Soundness and determinism outrank performance heuristics and surface brevity.** An optimization that alters observable semantics without explicit opt-in is invalid.
- **Explicit opt-in resolves strictness vs. specialized hardware speed.** Strict IEEE 754 floats and canonical balanced-tree reductions are always the default; `unordered` folds, `@approx`, `Fixed(m, n)`, and `Quant(...)` are local, explicit opt-ins tracked through the facet system.
- **Predictable polynomial checking outranks open-ended proof search.** Rather than hiding brittle millisecond timeouts or undecidable solver stalls, the core checker stays strictly inside a decidable $O(n \log n)$ fragment and issues deterministic structural refusals with concrete repair menus, delegating deeper theorems to explicit `law` / `proof { }` obligations.

Binding these rules together is **No-Surprises Invariance (`P13`)**: every operator and core construct has the exact same meaning in every file (*context invariance*), no compiler flag or pragma silently changes the semantics of unmodified syntax (*no ambient semantic modes*), and enabling higher optional layers never changes the parse tree, type, or value of any valid lower-layer program (*layer monotonicity*).

---

## 2. One Premise, One Calculus: Three-Tier Acyclic DDGs, Morphisms, and the 7-Generator Core

### Removing the mutable place

Most programming languages let code read the *current* value of a mutable variable. That single capability creates a cascade of complexity: which write a read sees depends on execution order and timing, so the program's real data dependencies stay hidden until run time. Compilers and out-of-order CPUs spend enormous effort trying to rediscover the parallelism the source text serialized away, while programmers reintroduce concurrency by hand with threads, locks, and async runtimes—bringing along data races and deadlocks the underlying computation never had.

Zed removes mutable places completely. Every binding names one immutable value. Inside a loop, each step's bindings belong to that step rather than overwriting a shared slot. When multiple computations contribute to the same key, an explicit combining operator merges them:

<pre><code>hist: <b>int</b> -&gt;? <b>int</b> <b>with</b> reducer((+));
<i>// Each word pushes 1 to its length bucket; (+) merges once all pushes finish.</i>
<b>for</b> w <b>in</b> words { hist[w.len] &lt;- 1; };</code></pre>

With mutable places gone, the source text directly defines a directed acyclic graph (DAG) of values. Paths in the graph form a partial order; any two computations without a dependency path between them can run on separate cores simultaneously. Within a block, names are written above their uses for human readability, yet line order never constrains evaluation order. Data races cannot be expressed, and internal deadlocks cannot form because the value graph has no cycles. See [Solving the Multicore Dilemma](Solving-the-Multicore-Dilemma.md) for the full parallelization argument.

### Three-tier algebraic DDG stratification and fail-closed acyclicity

Real programs are richer than fixed straight-line dataflow diagrams: they branch on runtime values, index collections dynamically, iterate over evolving state, unfold recursive trees, and process unbounded event streams. Zed unifies all of them under **Three-Tier Algebraic DDG Stratification**, proving *algebraically at compile time* over the entire family of reachable runtime traces that every read targets an immutable version strictly earlier than any write (`rank(u) < rank(v)`):

| DDG Tier | Graph Class | Runtime Trace Structure | Compile-Time Algebraic Proof Mechanism |
|---|---|---|---|
| **Tier 1** | **Static DDGs** | Exact origin and version of every value dependency is fixed in source. | Direct static DAG acyclicity over module imports, bindings, and intra-step expressions (`topo(u) < topo(v)`). |
| **Tier 2** | **Dynamic DDGs** | Conditionals (`if`, `match`, `else`) select static subgraphs; dynamic indexing, scatter/gather, `.patch`, and `.splice` select keys at run time. | Every dynamic read binds to an immutable prior snapshot/wave (`ver(read) < ver(write)`), or intra-wave writes carry a static disjoint-partition / algebraic injectivity witness or declared associative/commutative reducer. |
| **Tier 3** | **Higher-Order Unfolding DDGs** | Generational loop unrolling, multi-dimensional stencils, recursive unfolding, and nested reactive/DBSP wave graphs. | Positive generation lag (`t - k`, `k >= 1`) or `d`-D hyperplane wavefront (`n · d_k >= 1`) with acyclic break checkpoints; ZIR-bound `TerminationCert` for recursion; strictly positive Naiad path-summary cycles (`Δ(C) > 0`) across `z^{-k}` delays. |

Every accepted program carries a compact **`TraceOrderCert`** checked independently by the small trusted verifier `zed-verify` (whose core soundness theorems are mechanized in Lean 4 with `--trust=0`). Whenever exact version binding or well-founded acyclicity cannot be proved within Zed's polynomial fragment, compilation **fails closed** with a structured diagnostic and verified repair menu—never silently falling back to unchecked runtime ordering or racy mutation.

### Everything is a morphism

In most languages, arrays, maps, sets, structs, blocks, functions, loops, and streams are separate constructs with separate rules and standard-library APIs. Zed unifies them into one semantic object: a *morphism* `K -> V`, a map from a tracked key domain `K` to values `V`. Familiar forms differ only in what their keys are and whether entries are stored or computed on demand:

| Surface form | Morphism reading |
|---|---|
| `42` | `() -> int`, a scalar value (map from the unit key) |
| `[a, b, c]` | `int[0..<3] -> T`, a contiguous sequence keyed by range |
| `{ "a" -> 1 }` | a finite key-value map from `"a"` to `1` |
| `{ "a", "b" }` | a set: a map sending each element to itself |
| `{ x = f(a); .y = g(x); }` | a block: private locals feeding explicitly exposed fields |
| `double(x) = x * 2` | a function: a map computed on demand |
| `for i in D { ... }` | a loop: a map from `D` to each iteration's result |
| a loop variable over time | a map from generation step numbers to values |
| a stream | a map over an unbounded, ordered sequence of wave keys |
| the whole program | a map from its input ports to its output ports |

Calling a function and indexing a collection are the same lookup operation. A two-parameter function is a map of maps, so `f(x, y)` is `f[x][y]`, and struct field access `p.x` is `p[#x]`. Function arguments accept a positional prefix followed by an optional named suffix (with canonical `x:` punning whenever argument and parameter names match), while struct constructors always name their fields explicitly for clarity:

<pre><code>add(a, b) = a + b;
inc = add[1];                            <i>// partial application: b -&gt; add(1, b)</i>
greet(name: <b>Utf8String</b>, punct = "!") = "Hello, ${name}${punct}";
hello = greet("Al", ...);                <i>// fixes name, leaves punct open</i></code></pre>

Because every collection shares this shape, one small vocabulary (`map`, `where`, `group`, `join`, `sort`, and the reduction operator `><`) works uniformly across arrays, maps, struct fields, loop histories, and streams. Every value also carries a *keypath*—the chain of keys across loop indices, collection keys, step numbers, and input waves that produced it—unifying provenance, incremental recomputation keys, and distributed partitioning. Cyclic data structures (such as arbitrary graphs) are written as maps from identifiers to nodes (`Id ->? Node`), so looking up a missing node returns `#notFound` and dangling pointers cannot exist.

Combining two collections is likewise one morphism rule. Given two maps, every key falls into one of three disjoint regions: left-only, shared, or right-only. A join specifies per region whether to keep it, drop it, or require the checker to prove it empty. Concatenation, `zip`, set difference, and inner/left/right/outer joins are all cases of that single rule. Because a loop doing keyed lookups elaborates to the same IR as a join, the compiler freely executes either as a hash join or a nested loop according to cost, and builds secondary key indexes only when keyed lookups demand them.

### Default-local and dot-exposed blocks

Inside any block (`{ ... }`, braced function, `if`/`else`, `match` arm, `for`, or `loop`), most bindings are private intermediate helpers. Zed therefore makes bare bindings **private block-local by default** (`x = expr;`, with zero `local` keyword clutter), and uses an explicit leading dot (`.field = expr;`, `.(a, b) = expr;`, `.{ a, b } = expr;`) to expose output fields on a block's structural record—visually mirroring the `res.field` projection that callers read:

<pre><code><i>// Form 3 bare-return function: bare bindings stay private by default</i>
hypot_scaled(x: <b>f64</b>, y: <b>f64</b>) -&gt; <b>f64</b> {
  ax = abs(x);
  ay = abs(y);
  hi = max(ax, ay);
  lo = min(ax, ay);
  <b>if</b> hi == 0.0 { 0.0 } <b>else</b> {
    r = lo / hi;
    hi * sqrt(1.0 + r * r)
  }
}

<i>// Form 2 exposed-record conditional: `.field` visibly marks exported outputs</i>
stats = <b>if</b> xs.len &gt; 0 {
  n = xs.len;
  s = xs &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; 0.0;
  .count = n;
  .mean = s / <b>f64</b>(n);
} <b>else</b> {
  .count = 0;
  .mean = 0.0;
};</code></pre>

Every block falls cleanly into one of four checked forms: **Form 0** (effect-only, such as port pushes or loop state updates), **Form 1** (single bare tail expression), **Form 2** (one or more `.x` exposed fields forming a structural record in a value-consuming context), and **Form 3** (private locals plus one bare tail expression). Conditionals offer both brace-less expression chains (`if cond then a else b`) and braced blocks (`if cond { ... } else { ... }`) with strict branch-form symmetry and exact branch-shape/exposed-field agreement, while any computed binding with zero downstream consumers triggers `W_UNUSED_VALUE`—catching both dead work and forgotten leading dots immediately. (`local` remains strictly for unit-private top-level declarations and private `struct` fields.)

### The 7-generator pure calculus

Beneath the surface syntax, the entire language lowers into **seven generators** over an acyclic Regionalized Value State Dependence Graph (RVSDG) intermediate representation called **ZIR**, cleanly partitioned into five pure (Causality Tier 0) and two causal (Causality Tier 1) primitives:

1. **`fam`** *(pure)* — construct a lazy, demand-driven family (morphism) over a key domain.
2. **`reindex`** *(pure)* — rearrange keys (`map`, `rekey`, `group`, slicing, projection) subject to keypath integrity.
3. **`discard`** *(pure)* — restrict or truncate a domain; unreferenced subgraphs prune cleanly.
4. **`fold` (`><`)** *(pure)* — merge multiple values onto one key using an operator whose algebraic laws are checked.
5. **`fix`** *(pure)* — monotone information-ordered fixpoint iteration (recursion, dataflow equations, transitive closure).
6. **`gen`** *(causal)* — time-ordered generational iteration (`loop`, sliding history windows, waves).
7. **`port`** *(causal)* — ordered interaction with the external world (I/O, clocks, files, sockets, stores, processes).

ZIR has no basic blocks and no raw control-flow back edges: conditionals, loops, and recursive groups are structured regions with typed value edges (carrying types, domains, aliasing, and facets) and linear state edges (ordering ports). Every ZIR node carries an alpha-invariant BLAKE3 content address computed from its canonical form, enabling deduplication, exact build and test-verdict caching, library distribution without re-checking source, and independent certificate verification.

### Remapping without silent collisions

Changing a collection's keys in a way that could map two values onto the same key is a compile error, never a silent last-write-wins overwrite. Suppose `revenue` is keyed by `region -> day -> sku -> r`. Dropping `sku` collapses multiple products onto one `(region, day)` pair and is rejected unless you keep the distinguishing key, discard the values, or specify an explicit reduction with `><`:

<pre><code><i>// Compile error: two skus can land on one (region, day) keypath</i>
<i>// daily = revenue</i>
<i>//   as (region -&gt; day -&gt; sku -&gt; r)</i>
<i>//   into (region -&gt; day -&gt; r);</i>

<i>// Accepted: colliding values combine explicitly with (+)</i>
daily = revenue
  <b>as</b> (region -&gt; day -&gt; sku -&gt; r)
  <b>into</b> (region -&gt; day -&gt; r &gt;&lt; (+));</code></pre>

A fixed, decidable catalog of one-to-one key transforms (such as keeping the original index as an inner key: `byLower = words into (w.lower -> i -> w);`) needs no reducer. Anything outside the catalog produces a deterministic rejection listing every valid resolution: retain the key, supply a reducer, prove injectivity, or group into `#collision` on duplicates. Because reduction is the only operation that merges values, concurrent writes to a key can never race.

---

## 3. Pause-Free Memory Management: Perceus Reuse and Universal Resource Lifecycles

In mainstream languages, automatic memory management forces an unpleasant choice: a tracing garbage collector with latency pauses and memory overhead, or manual ownership and lifetime annotations (`&'a mut`, borrow-checker gymnastics) across every signature.

Zed avoids both because the value graph is **acyclic**. On an acyclic graph, reference counting is exact—reference cycles cannot form among heap values, so no tracing collector and no cycle detector are needed:

- **Static last-use drops and borrow inference:** Where the dependency graph reveals a value's exact last reader statically, the compiler inserts a direct release or passes the value borrowed without touching any reference count.
- **Unboxed scalars by domain proof:** Whenever the domain checker proves an `int` fits inside a machine word (for instance `int[0..=1_000_000]`), it unboxes cleanly to an immediate 64-bit register with zero heap allocation and zero reference-count traffic.
- **Perceus refcount-1 in-place reuse & Value-Hole TRMC:** When a value is consumed at its last use (reference count `1`) and a new value of matching layout is constructed—updating a struct with `with`, patching a persistent vector, or stepping a loop frame—the runtime reuses the memory slot directly in place with zero allocation and zero copying. Tail-recursive constructors (Tail Recursion Modulo Cons) lower through Value-Hole reuse into flat constant-stack loops, and non-escaping closures lower to zero-allocation Frame Callables with outcome-conditioned argument restitution.
- **Constant-stack iterative release (`DropQueue`):** Dropping deeply nested structures (such as a 100,000-node tree or chain) runs an explicit iterative worklist in $O(1)$ stack space, eliminating stack-overflow crashes on drop.
- **Share-analyzed RC:** Values that never escape to another worker thread use non-atomic reference counts; atomic operations are emitted only on edges proven to cross thread boundaries.

### Universal Perceus resource lifecycles (`PerceusResource`)

Because Perceus reference counting is exact, deterministic, and cycle-free, Zed extends the exact same ownership mechanism from heap memory to **every external OS, FFI, and retained handle**—file descriptors, shared VFS slices, temporary spill files, sockets, database transactions, GPU buffers, DOM handles, and user-defined resources—completely eliminating `try-with-resources`, `using`, and `finally` boilerplate.

Any built-in or user-defined resource participates via a three-hook `ResourceSpec(R, Cfg, E)` contract:

<pre><code>interface ResourceSpec(R, Cfg, E) {
  init:    (cfg: Cfg) -&gt; R | E,
  onError: (r: R, err: FailureAtom) -&gt; (),  <i>// optional; default does NOT close</i>
  close:   (r: R) -&gt; (),                    <i>// idempotentWrite: true by default</i>
}</code></pre>

- **Single deterministic owner of `close`:** Acquiring a resource allocates a Perceus-counted handle carrying an internal `closed` latch (`rc = 1`). Sharing the handle across nested views (such as a `VfsSlice` referencing an inner archive inside an open file), closures, or collections simply increments `rc`. The exact instant the final owner finishes (`rc == 0`)—often earlier than lexical block exit, and identically on failure-atom unwinding—Perceus invokes `close` once.
- **Non-closing default `onError` & latched idempotent `close`:** By default, `onError` performs failure-path cleanup (such as rolling back an uncommitted transaction or annotating diagnostics) without closing `r`, guaranteeing surviving owners never suffer use-after-close. Because `close` is `idempotentWrite == true` and latched by default, explicit early `close`, custom error hooks, and final Perceus `rc == 0` drops compose cleanly with zero double-close hazards.
- **Zero-leak conservation:** Deeply nested resource chains tear down in reverse dependency order via `DropQueue` in $O(1)$ stack space (`live_objects() == 0 && open_resources() == 0`). Linear `mustConsume(by: [commit, rollback])` annotations remain available strictly for protocol handles requiring an explicit semantic choice before release.

Memory and resource safety are therefore automatic, pause-free, deterministic, and virtually invisible in everyday code.

---

## 4. Set-Theoretic Types, Refinement Domains, and Total Failure Handling

### Types are sets of values

In Zed, a type is a set of values combined by union (`|`), intersection (`&`), complement (`!`), and difference (`\`). Subtyping is semantic set inclusion: `A` is a subtype of `B` if and only if `A & !B` is empty. There is no nominal inheritance hierarchy to maintain.

Structs are structural records with width subtyping and pure functional updates (`with { field = expr }`). Methods are ordinary functions invoked via uniform call syntax (UFCS), and a method that updates a receiver returns the next value ahead of its result (`c', v = c.bump(3);` or shorthand `v = c*.bump(3);`). Any plain two-parameter function can be written infix with `~name~`:

<pre><code><b>struct</b> Point { x: <b>int</b>, y: <b>int</b> }
plus(a: Point, b: Point) = Point(x: a.x + b.x, y: a.y + b.y);
shifted = p ~plus~ delta;
updated = p <b>with</b> { x = p.x + 1 };</code></pre>

Conditionals (`if`, `is`, `is not`, `match`) narrow types directly by set arithmetic: testing `v is T` narrows the true branch to `old & T` and the false branch to `old \ T`. Multi-interval integer sets (`cp is int[0..<32, 92, 127, 128..=159]`) and the first-class prelude `IntervalSet` (`x in s` / `x not in s`) normalize eagerly into sorted disjoint closed intervals and fold at compile time into 64-bit bitmasks, `.rodata` bitsets, or `O(log K)` binary search (lowering branchlessly under `@cryptosafe`). Every `match` is checked for exhaustiveness via semantic emptiness and rejects missing cases with a concrete counterexample witness.

### Failure is a value: handle it or carry it

Null pointers and unchecked exceptions fail at run time when a caller forgets a check. In Zed, every partial operation declares its failure outcomes directly in its return union using named *atoms* such as `#divByZero`, `#outOfBounds`, `#notFound`, or `#parseError`:

```text
(div) : ((int, int \ 0) -> int) & ((int, 0) -> #divByZero)
```

If the checker proves the divisor excludes `0`, `a div b` has type `int`. If `0` remains possible, `#divByZero` stays in the result type. Array indexing `a[i]` works identically: `#outOfBounds` disappears when `i` is proved in bounds, and stays otherwise.

Unhandled failure atoms bubble automatically into the enclosing function's result type, and callers handle them explicitly in a single `else` clause (`expr else #a -> x, #b -> y, _ -> z` or `else (#a | #b) -> x`) or exhaustive `match` (bare `else` without naming a pattern and chained `else ... else ...` are rejected at parse so failure modes can never be silently swallowed or ambiguously nested):

<pre><code><b>port</b> = parse(text)?.server?.port <b>else</b> <b>#parseError</b> -&gt; 8080, <b>#notFound</b> -&gt; 8000, _ -&gt; 0;</code></pre>

An expression proved to fail for every input (such as dividing by a value proved equal to `0`) is a compile-time error. A programmer-written `#bug("...")` invariant marker is deleted wherever the checker proves the branch unreachable; any surviving `#bug` draws a warning in default builds and fails `zedc build --strict`.

### Tractable $O(n \log n)$ domains and deterministic structural refusal

Zed's constraint store tracks unbounded integer intervals, IEEE `totalOrder` floating-point intervals, modular congruences (`aZ + b`), finite sets, collection lengths, and a tractable $O(n \log n)$ relational fragment (difference constraints, two-variable UTVPI octagons `±x ± y <= c`, and acyclic linear systems) solved via Bourdoncle weak topological order (WTO).

Full Presburger integer arithmetic and arbitrary Boolean-combination emptiness are worst-case exponential. Rather than hiding arbitrary millisecond timeouts or input-size cutoffs that make type checking flaky across machines, Zed obeys a strict algorithmic rule: **solve the largest provably exact $O(n \log n)$ fragment and deterministically refuse inputs outside it**, reporting the exact structural cause and a menu of repairs (narrow a domain, split a constraint, or attach a kernel-checked `proof { }`). Every check therefore has three explicit outcomes—**proved**, **refuted with a witness**, or **undecided**—and never treats "undecided" as proved or false. Every compiler pass is verified under `1x`-vs-`8x` hardware-PMU scaling benchmarks on both retired CPU instructions and allocated heap bytes.

### Error messages that show verified fixes

Every diagnostic follows a four-part contract: the exact cause with stable rule hash, the causal derivation trace showing how facts reached the failing site, types printed in standard Zed syntax, and a closed menu of replacement snippets tagged with `RepairSafety` that **the compiler has already run through the checker** to confirm they compile at that site:

<pre><code>twice(x: <b>int</b>) = x * 2.0;</code></pre>

```text
error: A decimal literal is never an `int`: `x : int * 2.0`.
  Try `twice(x: int) = x * 2` instead.
```

Placing a typed `?` hole anywhere an expression, type, guard, or proof belongs asks the compiler (`zedc query --holes --json` or editor hover) for the expected type, active refinement constraints, and every in-scope binding that fits; `zedc explain <rule-id>` inspects any diagnostic rule offline without triggering a build.

---

## 5. Numbers, Bit-Identical Reductions, and Opt-In Quantization and Approximation

### Exact integers and rationals; tracked floating-point rounding

Fixed-width integer overflow is a perennial source of silent corruption and exploits. A Zed `int` has arbitrary precision and never overflows; its tracked range selects the machine width automatically (`int[0..=255] + int[0..=255]` yields `int[0..=510]`, fitting unboxed in 16 bits). Exact arbitrary-precision rationals (`rat`) are built in as well. Fixed-range `@checked` integer and float types surface `#overflow`, `#NaN`, and `#inf` explicitly as failure atoms instead of wrapping silently.

Zed performs zero implicit numeric conversions: `x: f64 = 9007199254740993;` is rejected because `f64` cannot hold `2^53 + 1` without rounding, and `1 / 2` is rejected unless you state the carrier (`1r / 2` for exact rational one-half, or `1.0 / 2.0` for `f64`). Floating-point rounding is tracked statically by the `inexact()` flow facet, so code demanding exact binary floats rejects rounded inputs at compile time:

<pre><code>exactSum = 0.5<b>f64</b> + 0.25<b>f64</b>;   <i>// 0.75, exact: no inexact() facet</i>
rounded  = 0.1<b>f64</b> + 0.2<b>f64</b>;    <i>// 0.30000000000000004 with inexact()</i>
twice(x: <b>f64</b> <b>with</b> inexact(<b>false</b>)) = x * 2.0;
<i>// Compile error: rounded value reaches inexact(false) parameter</i>
<i>// bad = twice(rounded);</i></code></pre>

Instead of ambient mode-flipping flags that break context independence, float hazard safety uses refined types (`f64[nonNaN]`, `f64[finite]`) and `@checked` carriers so every operation has one meaning everywhere. Complex numbers, quaternions, octonions, and shape-checked tensors `[T; d1, ..., dk]` are built into the numeric prelude.

### Parallel reductions and bit-identical floats

To parallelize `xs >< op` across CPU cores, the checker proves algebraic laws (associativity, commutativity, idempotence, identity) directly from `op`'s definition—even for user-defined functions—and rejects invalid reductions with a concrete counterexample (e.g., `((a, b) -> a - b)` fails associativity at `(0, 0, 1)`). Stateful left folds whose transitions compose associatively (such as maximum-prefix-sum over the `(max, +)` semiring) automatically synthesize into parallel $O(\log n)$-depth prefix scans.

Because IEEE 754 floating-point addition is not associative, naive parallel summation varies by thread count. By default, Zed evaluates every floating-point reduction over a **canonical balanced binary tree** determined solely by input length, delivering **bit-identical results across 1, 8, or 128 cores** at logarithmic parallel depth, with no hidden FMA contraction and correctly rounded elementary functions. When you explicitly want a different point on the accuracy-versus-speed curve, you write it directly on the reduction:

```text
// Canonical tree: bit-identical at every core count
total   = readings >< (+);
// Neumaier compensated summation on the canonical tree
precise = readings >< (+) compensated;
// Schedule-dependent speed; variation recorded in the type
fast    = readings >< (+) unordered;
```

### Opt-in quantization, integerization, and fast approximations

Strict IEEE 754 `f64`/`f32` (and exact `int`/`rat`) is Zed's inviolable default everywhere. At the same time, modern hardware—from GPUs and AVX-512/AMX/SME CPUs to WebAssembly SIMD128 and FPU-less microcontrollers—delivers 8× to 100× higher throughput and bandwidth on low-precision integer, fixed-point, microscaling float, and approximate transcendental units. Rather than exposing an unsafe global `-ffast-math` switch, Zed provides three orthogonal, explicitly opted-in mechanisms:

1. **Monotone precision-contamination facet:** Extending `inexact` into a flow lattice (`#exact < #ieee < #approx < #quantized`) prevents approximate or quantized values from ever silently leaking into exact or strict-IEEE code.
2. **Statically error-bounded `@approx(relErr:, absErr:)` for general matmul and non-matmul code:** Generalizing fast approximations beyond matrix multiplication to `exp`, `log`, `sin`, `cos`, `tanh`, `sigmoid`, `gelu`, `softmax`, `sqrt`, `rsqrt`, division, and compound pure expressions. Using `zed-domains` input intervals and symbolic differentiation, the compiler verifies worst-case error bounds statically (in the style of FPTaylor and Daisy) and lowers to the fastest compliant target sequence—vectorized Remez minimax polynomials, SIMD lookup tables (`PSHUFB`/`VPERMB`/`TBL`), Newton-Raphson refinement, shift-add CORDIC on FPU-less MCUs, or **provably overflow-free `Fixed(m, n)` Q-format auto-integerization** where `zed-domains` proves every intermediate width safe from overflow.
3. **Explicit storage quantization and verified GPU `fp64` emulation:** First-class `Fixed(intBits, fracBits)` (exact deterministic scaled integer semantics) and `Quant(elem, scale, rounding)` descriptors cover `i1` (binary XNOR-popcount), `1.58-bit` ternary (`{-1, 0, +1}`, BitNet-style zero-multiply LUT kernels), `i2`, `i4`, `i8`, `fp4`/`fp6`/`fp8`/`fp16`/`bf16`, OCP Microscaling (`MXFP4`/`MXFP6`/`MXFP8` with `E8M0` scales), `NVFP4`, and explicitly seeded deterministic stochastic rounding (`#stochastic(seed:)`). On AI-focused GPUs where native `fp64` throughput is starved, opt-in CRT-based Ozaki II emulation accelerates `fp64` matrix multiplication using low-precision matrix units, guarded by verified hardware accumulator capabilities and kernel-checked bilinear certificates.

---

## 6. State, Time, Effect-Oriented Programming, and Incrementality

### Loops are values over generations

A Zed loop describes one step from the previous frame (`x`) to the next (`x'`), seeded at step 0 by `initial`:

<pre><code>sim = <b>loop</b> t {
  <b>while</b> t &lt; maxSteps;
  <b>initial</b> .pos = p0;
  <b>initial</b> .vel = v0;
  pos' = pos + vel * dt;
  vel' = vel + a(pos) * dt;
  <b>until</b> pos'.x &gt; bound;
};</code></pre>

The loop itself is a value: `sim.pos` is the final state, `sim::frames` is the step-indexed history (`Frame | #outOfBounds`), and `sim::len` is the step count. Within conditional branches inside a loop, Zed enforces **automatic state carry-forward with path-sensitive single-mutation soundness**: every loop variable may be assigned `x' = ...` zero or one times along any reachable path (duplicate writes on the same path are a compile error; unassigned variables carry forward automatically, and redundant `x' = x;` draws a warning). Early exits via `break;` evaluate cleanly on upstream-closure checkpoints so partially computed updates never leak or commit. Storage follows demand per variable: if nothing reads `sim::frames` and every read of `pos` finishes before `pos'` writes, the sliding window shrinks to zero and updates overwrite in place via Perceus reuse.

### Ports are the sole boundary with the outside world

Files, standard streams, clocks, sockets, databases, and child processes enter a Zed program exclusively through explicit *ports*; everything outside ports is pure. Execution begins at `main(m: MainArgs)`, and two operations on the same port must either commute or be ordered by data dependency or `@after`:

<pre><code>main(m: <b>MainArgs</b>) {
  m.stdout &lt;- "Hello, world!";
}</code></pre>

Because ports are ordinary values, tests substitute any port with plain data without a mock framework:

```text
late(deadline: Instant) -> bool = now().s > deadline.s
  test with now = () -> Instant(s: 3600r) {
    Instant(s: 3599r) -> true,
    Instant(s: 3600r) -> false
  }
```

Persistent tables (`store(...)` checked against SQL schemas at build time) and lossless layered codecs (`m.stdin::bytes.via(utf8Text().then(json(Event)))`) attach directly to ports. The checker sizes every internal queue directly from the dependency graph (confining back-pressure strictly to external ports) and launches child processes directly from argument arrays with no shell.

### The `idempotentWrite` effect trait and Effect-Oriented Programming without monads

Most effect systems treat all external writes as equally opaque, forcing a painful split between unsafe blind retries and heavy monad-transformer stacks (`ZIO`, `Effect-TS`, viral effect polymorphism). Zed separates the algebra cleanly along two axes:

1. **Exact `idempotentWrite` semantics (`0 != 1` vs. `1 == 2`):** Every external write (`writesExternal == true`) carries a statically inferred, fail-closed boolean trait `idempotentWrite` (defaulting to `false` except on `ResourceSpec::close` and verified `@idempotent` port operations such as `kv.put`, atomic file replacement, HTTP `PUT`/`DELETE`, or SQL `UPSERT`). Because an idempotent write still mutates external state on its first call (**`0 != 1`**), Zed **strictly rejects** idempotent writes in speculative short-circuiting (`&&&`/`|||`), dead-code elimination, unguarded hoisting out of potentially 0-trip loops, and unordered overlapping concurrent writes. Conversely, wherever an operation is already guaranteed to execute at least once (**`1 == 2`**), `idempotentWrite == true` statically unlocks sound `retry`/`hedge` policies (failing closed on non-idempotent writes without an explicit idempotency key), leak-free Perceus `close`, Tier-2 live-patch rewind, at-least-once RPC recovery, retained-port re-synchronization, and adjacent/loop write coalescing.
2. **Effect-Oriented Programming (EOP) with zero function coloring:** Because ports are ordinary typed values and pure subgraphs parallelize automatically, Zed delivers the full operational vocabulary of modern Effect-Oriented Programming directly in `libzed`—composable `Schedule` retry/backoff algebras statically gated on `!writesExternal || idempotentWrite`, declarative `Wire`/`Layer` dependency DAGs, deterministic virtual `TestClock`/`TestRandom`/`TestAspect` harnesses, `SingleflightCache`, `RateLimiter`/`Bulkhead`/`CircuitBreaker`, structured `CancelGroup` (`race`, `delay`, `onInterrupt`), and lock-free `PureRef`/`SyncRef`—with zero monad ceremonies, zero `async`/`await` coloring, and `< 1 MB` stripped native binaries.

### DBSP incremental streams and waves

Because values are immutable facts keyed by keypath and generation, Zed unifies batch computation, streaming pipelines, spreadsheets, and reactive applications under one DBSP-inspired incremental engine:

- **Algebraic delta fast path:** Collections lift internally to signed integer-weighted Z-sets; linear operators (`map`, `where`, `group`) incrementalize to themselves, joins incrementalize via bilinear delta rules, and group-invertible folds update in $O(1)$ per edit ($`O(\log n)`$ via augmented PAM trees for associative non-invertible folds).
- **Content-addressed `@memoized` dirty cones:** User functions fall back to BLAKE3 fact-addressed memoization (freed cleanly at `@memoizationArena` boundaries—no arbitrary LRU eviction) with compare-before-propagate cutoffs. Every incremental result is guaranteed bit-identical to from-scratch recomputation.

---

## 7. Unified Reactivity, Four-Axis Partial Evaluation, and Live Binary Evolution

### One evaluator for compile time and run time

C has preprocessor macros; C++ and Rust maintain separate, restricted compile-time dialects (`constexpr`, `const fn`, procedural macros). Zed uses **one evaluator** for build time and run time alike. Any pure, checked expression whose inputs are known at build time—constant arithmetic, schema readers (`types = protobuf("schema/orders.proto"); type Order = types.Order;`), or generic type inspection (`T::shape`, `T::fields`)—evaluates at compile time and specializes away, leaving no need for a separate macro or template language.

The standard JSON decoder illustrates the result. It is ordinary Zed code inspecting `T::shape` and `T::fields`; for a concrete `struct User`, partial evaluation strips away all generic dispatch and emits a dedicated decoder with no intermediate tree, and a literal input folds to a constant at build time:

<pre><code><b>struct</b> User { id: <b>int</b>, name: <b>Utf8String</b> }
u: User | <b>#parseError</b>(..) = Json.decode(text);
<i>// Folds completely at build time when input is a static literal</i>
ok: User | <b>#parseError</b>(..) =
  Json.decode("{\"id\": 5, \"name\": \"John\"}");</code></pre>

Programs can invoke the same specialization machinery at run time via `compile`, turning an interpreter for a regular expression, query, or rule set into specialized native code keyed by content hash.

### Unified theory of reactivity and soft-reactive hoisting

Traditional compilers treat constant folding, partial evaluation/LUTs, loop-invariant hoisting, and reactive DAG memoization as four unrelated subsystems. In Zed, all four are one single $O(V + E)$ static analysis and cost-bounded placement pass over ZIR, governed by a five-tier variability lattice (`ChangeStratum`):

```math
\mathbf{S}_0 \text{ (Static)} \;\lt\; \mathbf{I}_1 \text{ (InitOnce)} \;\lt\; \mathbf{L}_d \text{ (LoopInvariant)} \;\lt\; \mathbf{W}_D \text{ (WaveReactive)} \;\lt\; \mathbf{H}_\infty \text{ (HotTransient)}
```

- **Compile-time folding & static LUTs ($`\mathbf{S}_0`$):** Expressions independent of runtime inputs fold directly or emit `.rodata` lookup tables over finite domains (Jones's trick) within explicit budgets.
- **Automatic "soft-reactive" hoisting ($`\mathbf{I}_1`$, $`\mathbf{L}_d`$):** Pure runtime expressions that do not vary across waves or inner loop iterations hoist automatically into direct frame/register slots—executing once when inputs arrive with **zero** hash-table or dependency-tracking overhead (while strictly preventing spurious traps on potentially 0-trip loops).
- **Opt-in wave-reactive memoization ($`\mathbf{W}_D`$):** Inside `@reactive` scopes, DBSP streams, or live playgrounds, **only** the forward hot-path transitive closure of wave-varying inputs re-executes, placing Adapton-style early-cutoff checkpoints selectively at high-density narrow-waist boundaries (such as AST digests, counts, or predicates) whose unchanged outputs halt downstream recomputation in $O(1)$.
- **Uncacheable ceiling ($`\mathbf{H}_\infty`$):** Impure I/O and `#secret` / `@cryptosafe` values are strictly barred from memo tables and LUT indexing, eliminating cache-timing and hit/miss side channels by construction.

Every build target or `@reactive(...)` scope chooses an explicit **four-axis `ReactivityProfile`** (`#tiny`, `#balanced`, `#throughput`, or `#playground`) balancing compile work, binary/LUT bytes, runtime memo RAM, and non-overridable safety ceilings—guaranteed bit-identical across every profile (`Reactive == Batch == Kernel`). The exact same model extends across external ports via **`RetainedPort` staging**, unifying immediate-mode rendering, stored state, and retained external resources (DOM trees, GPU pipelines, prepared SQL statements) through deterministic diff/patch commutation adapters.

### Inverse-Futamura compiler-as-interpreter and live-evolving binaries

Classical partial evaluation derives a compiler from an interpreter (the first Futamura projection). Starting from its verified self-hosted compiler, Zed applies the **inverse-Futamura lens**: because one shared front-end (`compile_zir`) produces canonical, typed, RC-planned, `TraceOrderCert`-verified ZIR, the runtime unifies four capability-gated execution modes with zero semantic drift:

1. **`interpret_source`** — direct REPL probes, watch expressions, and interactive playgrounds with zero codegen latency.
2. **`compile_source`** — producing hashable, shippable `ZirModule` artifacts or native machine code.
3. **`interpret_zir`** — running dynamic or partially-evaluated ZIR below the native break-even call count $`N_{\text{jit}}^*`$.
4. **`compile_zir_to_native`** — promoting hot or staged ZIR straight into W^X-sealed executable pages (`RW -> RX`).

Applying Zed's reactive theory to the `Source -> ZIR -> Native` pipeline itself enables **live-evolving binaries** without full relinks:

- **Three early-cutoff checkpoints:** Whitespace or local-rename edits hit alpha-equivalence cutoff (`0` recompiles, `0` pause). Editing a single function's body with an unchanged signature compiles and atomically swaps **only that one function** in $O(|f|)$ time—independent of total program size $N$—through an indirect `LiveCodeTable` whose superseded code pages reclaim deterministically once active epochs drain. Only signature or layout changes propagate down the minimal reverse-dependency cone.
- **Leak-free Perceus reconciliation (`ReconcileState`):** Live values outside the dirty cone stay untouched in $O(1)$; compatible structural records migrate fields by name with zero deep copying (`MigratePlan`); stale values, closures, and handles tear down deterministically via `DropQueue`.
- **Four-tier cooperative stack-patching ladder:** At clean Perceus safepoints, paused call stacks apply the lowest-cost provably sound transition—**Tier 0** zero-rewind swap (no stack overlap), **Tier 1** structural On-Stack Replacement (OSR) migrating in-place inside active loops, **Tier 2** pure or `idempotentWrite`-safe wind-back and deterministic replay with $O(1)$ memo reuse, or **Tier 3** fail-closed deferral/wave-checkpoint across already-committed irreversible external writes—guaranteeing zero leaked objects, zero leaked code pages, and zero duplicated external I/O.

---

## 8. Units, Facets, Security, and Vulnerabilities That Cannot Occur

### Physical units and unified facets

Units of measure, taint, sort order, layout hints, idempotency, and numeric precision are all instances of one mechanism—well-typed *facets* (`Facet(E, V)` and `Reduction(E, R, V)`) checked uniformly alongside types. Physical units track rational exponents over base dimensions (`ℚⁿ`) with lossless compile-time rescaling, distinct quantity kinds (so torque and energy cannot be added), and affine temperature rules:

<pre><code>noon: <b>f64</b> <b>with</b> <b>units</b>("°C") = 20.0<b>f64</b> <b>with</b> <b>units</b>("°C");
morning: <b>f64</b> <b>with</b> <b>units</b>("degC") = 12.5<b>f64</b> <b>with</b> <b>units</b>("degC");
rise = noon - morning;      <i>// 7.5 with units("K")</i>
absolute = noon.to("K");    <i>// 293.15 with units("K")</i>
<i>// Compile error: cannot add two affine point readings</i>
<i>// bad = morning + noon;</i></code></pre>

Dropping a removable facet must be written explicitly with `without`, and the checker verifies the value actually carries the facet being removed (`"${n without units("m")}"`).

### Taint, constant-time crypto (Intel DOIT / Arm DIT), and hash-pinned dependencies

Untrusted inputs carry a monotone taint facet (`#clean < #untrusted`) that propagates through both data and control flow until cleared by a declared `@sanitizer`, stopping SQL and command injection statically. Functions marked `@cryptosafe(#secret)` are verified all the way down to emitted machine instructions: no branch, memory address, allocation size, cache-indexed LUT, or variable-latency instruction may depend on `#secret` values. Lowering enforces published hardware Data-Independent Timing instruction whitelists (**Intel DOIT**, **Arm `PSTATE.DIT`**, and **RISC-V `Zkt`**—explicitly excluding variable-time `div`/`idiv` and non-DOIT instructions such as `POPCNT`/`LZCNT`/`TZCNT` on secret paths), activates hardware DIT where available, and wipes secret buffers and registers on return:

<pre><code><b>type</b> SecretByte = <b>u8</b> <b>with</b> <b>taint</b>(<b>#secret</b>);
<b><i>@cryptosafe</i></b>(<b>#secret</b>)
tagsMatch(expected: [SecretByte; 16], got: [SecretByte; 16]) =
  (0..&lt;16).map(i -&gt; bitXor(expected[i], got[i])) &gt;&lt; bitOr == 0;</code></pre>

Third-party imports are pinned by canonical BLAKE3 `@hash` lockfiles (`zed.pins`) and receive zero ambient access to files, networks, stores, or foreign libraries unless explicitly granted in `zed.manifest`. Updating a dependency diff-checks every exported type, proof grade, and port capability and re-runs the prior version's test tables.

### Vulnerabilities that cannot occur in Zed

MITRE's Common Weakness Enumeration (CWE List Version 5.0, October 2026) catalogs 955 weaknesses, and the OWASP Top 10:2025 groups the major web-application risks. Excluding hardware, deployment, and process entries outside a language's control, 434 entries concern what a program does. Of those, **166 cannot be written in Zed at all**, and another **81 require an explicit, searchable source escape** (foreign code, declared taint/secrets, or an explicit trust waiver rejected by `zedc build --strict`).

The table lists classes of vulnerability behind well-known attacks, each with example CVEs, and the Zed rule that prevents it:

| Vulnerability | CVEs | Why it cannot happen in Zed |
|---|---|---|
| Out-of-bounds read (CWE-125) | Heartbleed (CVE-2014-0160): OpenSSL copied up to 64 KB of memory past a heartbeat record into its reply, leaking private keys and passwords | This class of vulnerability is impossible in Zed, and checked when the program is compiled: either the checker proves `i` is in range, or the type of `a[i]` includes `#outOfBounds` and the checker requires the program to handle a miss. No Zed program reads raw memory addresses; only foreign code can. |
| Out-of-bounds write and heap overflow (CWE-787, CWE-122) | The libwebp overflow (CVE-2023-4863), exploited through crafted images; sudo's "Baron Samedit" heap overflow (CVE-2021-3156), caused by an off-by-one error in argument parsing | These classes of vulnerability are impossible in Zed, by the same compile-time rule: a write names a key, and either the checker proves the key is in the domain, or the write yields a failure value that the program must handle. No write can reach a neighboring object. |
| Use after free, double free and uninitialized use (CWE-416, CWE-415, CWE-457, CWE-908) | The Internet Explorer use after free (CVE-2014-1776), exploited before a patch existed | These classes of vulnerability are impossible in Zed. A program's data dependency graph is determined statically and must be acyclic ([The Fundamental Principle](Solving-the-Multicore-Dilemma.md#the-fundamental-principle)). No operation runs before its inputs are complete, so nothing is read uninitialized. Because the graph is acyclic, reference counting is exact and values release only after their last reader finishes ([Memory without a garbage collector](Solving-the-Multicore-Dilemma.md#memory-without-a-garbage-collector)). Only a foreign pointer marked `@borrowed` can outlive its owner. |
| Null pointer dereference (CWE-476 in OWASP A10:2025) | Linux kernel CVE-2009-2692: a socket operations table left out a function pointer, so the field was NULL, and calling it gave a local user root privileges | This class of vulnerability is impossible in Zed: there is no null. Absence is a typed atom such as `#none` or `#notFound` that the compiler requires the program to handle explicitly. |
| Integer overflow and wraparound (CWE-190, CWE-191, CWE-680) | The BEC token (CVE-2018-10299): `batchTransfer` multiplied a recipient count by an amount, the product wrapped to zero, and the balance check passed while 2^256 tokens were created | These classes of vulnerability are impossible in Zed: `int` has arbitrary precision and cannot overflow, and its range is tracked at compile time. In a `@checked` fixed-range type, any operation that may leave the range includes `#overflow` in its result type and must be handled; no value silently wraps. |
| Race conditions (CWE-362 in OWASP A06:2025, CWE-366) | Dirty COW (CVE-2016-5195): a race in the Linux kernel's copy-on-write handling let any local user write to read-only files that user could read | These classes of vulnerability are impossible in Zed: no value is mutated in place. Multiple contributions to one key merge only through a declared reducer, and operations on one port must commute or be ordered by data dependency. |
| Type confusion (CWE-843, CWE-704, CWE-681) | Chrome's V8 engine (CVE-2021-30551), exploited to corrupt the heap from a web page | These classes of vulnerability are impossible in Zed: no cast reinterprets raw bits, no number converts implicitly, and every type test narrows via sound set arithmetic. |
| OS command injection through a shell (CWE-78; OWASP A05:2025) | Shellshock (CVE-2014-6271): Bash ran commands appended to function definitions in environment variables, reached through web servers that ran CGI scripts | This class of vulnerability is impossible in Zed: child processes start from an explicit argument array with no shell, so program-constructed text never passes through a shell parser. |
| Deserialization of untrusted data (CWE-502; OWASP A08:2025) | Oracle WebLogic (CVE-2015-4852): a serialized Java object in a network message ran arbitrary commands through classes in Apache Commons Collections | This class of vulnerability is impossible in Zed: there is no runtime reflection. Every decoder specializes at build time to construct only the static target type, and input bytes can never name a type or code to execute. |
| Changing fields chosen by input (CWE-915 in OWASP A08:2025, CWE-470 in OWASP A05:2025) | Spring4Shell (CVE-2022-22965, filed by NVD as CWE-94): request parameters followed `class.module.classLoader` to Tomcat's logging settings and wrote a web shell | These classes of vulnerability are impossible in Zed: struct fields are fixed by the static type, decoders populate only declared fields, and no runtime string can select a field or class. |
| Format string from input (CWE-134) | sudo (CVE-2012-0809): the program name was passed into a `vfprintf` format string, allowing `%n` to write to memory | This class of vulnerability is impossible in Zed: no function interprets runtime text as a format string. String interpolation `"${x}"` desugars at compile time into `++` and explicit conversions. |
| Malicious code in a dependency (CWE-506; OWASP A08:2025) | The xz backdoor (CVE-2024-3094), hidden in release tarballs and inserted during the build | A dependency can do nothing the manifest does not grant: it has no port, foreign call, or build step of its own unless granted. Imports are pinned by content hash, the checker never runs untrusted user build scripts, and re-pinning reports every changed export or port capability. |
| Timing that reveals a secret (CWE-208) | Lucky Thirteen (CVE-2013-0169): the time that TLS/DTLS CBC padding checks took to reject malformed records leaked plaintext | This class of vulnerability is impossible in code marked `@cryptosafe(#secret)`: no branch, memory address, allocation size, cache-indexed LUT, or variable-time / non-DOIT instruction may depend on a `#secret`-tainted value, verified down to machine code. |

The same rules eliminate division by zero (CWE-369), non-exhaustive `match` and switch fallthrough (CWE-478, CWE-484), assignment in conditions (CWE-481), duplicate keys in literals (CWE-462), and ungranted remote/local capability escapes (CWE-829).

---

## 9. Cost Bounds, Laws, Proofs, Verification-Hardening, and Human+Agent Ergonomics

### Cost bounds, termination, and build tiers

On every build, the checker reports termination and peak-live-memory verdicts per definition (with concrete diverging witnesses such as `n = 1` for `halve(n - 2)` when `n: int`). Where demanded by `f::cost`, `@cost`, `@noalloc`, `@preallocated`, or `@stack`, the compiler derives symbolic asymptotic work and depth bounds over input sizes and rejects violations:

<pre><code><i>// Compile error: derived cost is O(n ^ 2), exceeding @cost(O(n))</i>
<b><i>@cost</i></b>(O(n))
table(n: <b>int</b>[0..]) =
  <b>for</b> i <b>in</b> 0..&lt;n { <b>for</b> j <b>in</b> 0..&lt;n { i * j } };</code></pre>

Three strictly monotonic build tiers govern enforcement:
- **`zedc build`** (default): rejects type, range, collision, and explicit law/claim failures; warns on surviving `#bug`, unbounded memory, unisolated foreign calls, `@assume` waivers, or undetermined termination.
- **`zedc build --strict`** (production): turns every warning except intentional long-running service loops into a hard compile error.
- **`zedc build --total`** (contracts, real-time, hardware synthesis): adds proved termination (structural recursion, inferred ranking measure, or explicit `@measure`/fuel) and finite timeouts on every wait.

### Laws, inline tests, and sealed proof checking

A `law` asserts a property for all inputs of its parameter types and is checked through a fixed, deterministic ladder (finite enumeration, polynomial/domain decision procedures, proved-law rewriting, structural/loop induction, case splits, bounded model checking, and written `proof { }` certificates checked by an isolated tiny-TCB proof kernel `zed-verify`):

<pre><code>law sixDivides(x: <b>int</b>) = (x^3 - x) <b>mod</b> 6 == 0;   <i>// proved</i>
law fourDivides(x: <b>int</b>) = (x^3 - x) <b>mod</b> 4 == 0;  <i>// refuted at x = 2</i>

sum_to(n: <b>int</b>[0..]) -&gt; <b>int</b> = <b>loop</b> i {
  <b>while</b> i &lt; n;
  <b>initial</b> s = 0;
  <b><i>@invariant</i></b>(2 * s == i * (i + 1) &amp;&amp; i &lt;= n);
  s' = s + (i + 1);
  s'
};</code></pre>

Lightweight unit tests sit right beside functions as typed input-output tables (`double(x) = x * 2 test { 0 -> 0, 2 -> 4 }`), paired with compile-time negative controls (`test reject <DiagRuleId>`), scope-exact branch coverage with witness synthesis (`zedc cover`), full-domain checking over small types (`@exhaustive`), boundary-and-spec mutation testing (`zedc test --mutate`), and persistent α-invariant ZIR-hash test verdict caching (skipping unchanged pure or mocked tests automatically across formatting, renames, or branch switches).

### Algebra under the syntax and verifiable optimization

Category theory and abstract algebra govern Zed's optimizer while staying completely out of the surface syntax. Reductions are unique homomorphisms out of lists or bags; recursive `.fold` satisfies its unique fold equation (proving `size(mirror(t)) == size(t)` without manual induction); joins followed by reductions form semiring matrix products; and reverse-mode automatic differentiation is the transpose of the graph's edges.

Because algebraically equal programs can have very different costs, Zed's optimizer (`zed-opt`) applies proved algebraic laws, Weld-style loop/builder fusion, cross-function producer-consumer register streaming, and congruence-closure e-graph equality saturation, selecting the lowest-cost plan according to the cost model. Critically, **the optimizer is untrusted**: every rewrite and fusion emits a compact certificate independently checked by the sealed **`zed-verify`** crate (which shares zero rewrite or solver code with `zed-opt` and whose core verification theorems — `374` kernel theorems with `374` `#print axioms` guards and `0` `sorry`/`admit` — are formally mechanized in Lean 4 under `--trust=0`).

### Verification-hardening, hardware-PMU scaling, and human + AI-agent ergonomics

Software is increasingly authored, reviewed, and audited jointly by humans and automated agents. Zed's single-meaning surface and canonical ZIR turn the compiler itself into a zero-drift inspection, editing, and hardening workbench directly inside `zedc`:

- **Canonical formatting & semantic merging:** `zedc fmt` enforces one unique, non-configurable 110-column Wadler–Lindig layout (verifying structural AST equality before atomic file replacement), paired with an optional Git 3-way declaration-level `zedc merge-driver`.
- **Zero-drift human & agent query surface:** `zedc skills` serves version-locked language documentation straight from the installed compiler; `zedc view`, `zedc query` (references, callers, port usage, type-directed subtyping search, `?` holes, and α-equivalent duplicates), `zedc edit --expect-hash`, `zedc rewrite`, `zedc diff` (α-invariant semantic and capability-escalation diffs), `zedc mem`, `zedc size`, `zedc ports`, and `zedc mcp` expose exact compiler facts in plain-text-first and `--json` formats.
- **Adversarial verification-hardening:** `zedc test` supports `--distrust` boundary refutation, `--hostile` / `--fault-all` multi-fault port injection, BLAKE3 Merkle-chained `ZEDRLOG3` execution replay logs, and executable offline-MathML documentation checks (`zedc doc --test`).
- **Native hardware-PMU scaling verification (`zedc bench --require-pmu`):** Through a narrow, capability-gated `Pmu` port (inaccessible to `@pure` or `@cryptosafe` code), pure-Zed code and libraries run native `1x -> 8x` retired-instruction and heap-allocation scaling assertions—rejecting hidden quadratic regressions (`<= O(n log n)`) and enforcing zero-allocation (`ExpectZero`) invariants without external profiling scripts.

---

## 10. Grammars, Symbolic Math, Foreign Interop, Multi-Tier Targets, and Self-Hosting

### Bijective grammars

One `grammar` declaration on a struct generates both its parser and its canonical printer, checking emission-disjointness statically so `T.parseText(v.serializeText) == v` (and `T.parseBytes(v.serializeBytes) == v` for binary grammars) holds by construction—for both text and endian-pinned binary wire formats:

<pre><code><b>struct</b> Vec3 <b>grammar</b> { "(" x: <b>f64</b> "," y: <b>f64</b> "," z: <b>f64</b> ")" }
v = Vec3.parseText("(1.0, 2.0, 3.0)")
  <b>else</b> <b>#syntaxError</b> -&gt; Vec3(x: 0.0, y: 0.0, z: 0.0);
s = v.serializeText;</code></pre>

### Symbolic math and automatic differentiation over `::zir`

While `::source` exposes the raw concrete syntax tree (with comments and layout) for formatting and diagnostics, **`::zir`** exposes a declaration's canonical, name-resolved, hash-consed DAG as ordinary data. Built-in symbolic algebra and automatic-differentiation operators perform simplification, differentiation (`derivative`), integration (`integral` returning kernel-verified antiderivatives or `#notElementary` / `#notInCarrier`), forward-mode `jvp`, reverse-mode `vjp` and `grad`/`gradient`, and Hessian-vector products `hvp`—propagating SI and affine physical units functorially, using parameter types directly as mathematical assumptions, and surfacing non-differentiable kinks (`#notDifferentiable`) explicitly:

<pre><code>loss(w: [<b>f64</b>]) -&gt; <b>f64</b> = w.map(x -&gt; x * x) &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; 0.0;
g = gradient(loss);   <i>// canonical ZIR for (w: [f64]) -&gt; w.map(x -&gt; x + x)</i></code></pre>

### Explicit, isolated C interop

Calling C never silently breaks Zed's safety guarantees. Pointer reads check alignment and nulls, ownership rules (`@borrowed`, `release`, `keeps`, `consumes`) are explicit, foreign calls restore Zed's pinned floating-point environment on return, and marking a foreign library `isolate: true` runs it in a sandboxed child process that turns crashes into ordinary `#signal` failure values. Exporting Zed libraries to C (`@export("c")`) uses a symmetric flat arena that preserves DAG sharing in $O(N)$ space rather than exploding shared graphs exponentially.

### Target-overridable `@intrinsic` dispatch and multi-tier backends

Because ZIR preserves the dependency graph, static domains, algebraic laws, and cost expressions, one source program compiles cleanly across hardware targets—cross-compiling all **7 zero-external-SDK release targets** (6 native OS/ISA platforms `{linux, macos, windows} x {x86_64, aarch64}` plus `wasm32-wasip1` / `wasm32-wasi`) and producing **standalone stripped AOT executables under `1 MB`** (down to **`536 B`** for Tier-0 static-syscall Linux ELF64 programs) with zero compiler symbols and exact `live_objects() == 0` teardown:

- **Target-overridable `@intrinsic` & post-specialization tree-shaking:** Prelude and standard-library (`libzed`) primitives carry pure-Zed bodies that serve as both normative executable specifications and universal fallbacks, while `@intrinsic(...)` lets each backend substitute bit-identical native hardware instructions per CPU feature tier (e.g., x86-64 baseline / `v2+` / `v3+` / `v4+` avoiding wide-vector downclock hazards, ARM64 NEON/SVE2/crypto, Wasm SIMD128, and GPU SPIR-V/PTX). Post-specialization tree-shaking strips every unused fallback body cleanly from the final binary.
- **Adaptive lowering for ranges and switches:** Multi-interval `is` / `IntervalSet` tests and dense `match` switches lower through a six-tier adaptive strategy—bitmasks, `.rodata` bitsets, zero-relocation jump/value LUTs, and `O(log K)` binary search—automatically switching to branchless lowering inside `@cryptosafe`.
- **Unified multi-target pipeline:** Active primary targets cover multicore CPUs (pthreads work-stealing on x86-64 and ARM64 via both Cranelift and pure-Zed native backends), WebAssembly (including browser-hosted tooling and SIMD128), MLIR/LLVM, and GPUs (live CUDA and Vulkan/SPIR-V tiled compute, zero-copy DLPack, quantized/microscaling kernels, and Ozaki II `fp64` emulation)—with the same ZIR architecture extending cleanly to future distributed clusters, FPU-less microcontrollers (overflow-free `Fixed(m, n)` auto-integerization and CORDIC), and `--total` hardware synthesis.

### Modular self-hosting (`Zed₀`) and ecosystem

Zed's self-hosting compiler is structured as strictly acyclic, pure value-to-value passes over flat owning arenas with compact `Copy` handles, guarded by a **4-way differential parity oracle** (`zed-kernel` definitional interpreter == Pre-PE JIT == Post-PE JIT == stripped AOT ELF) alongside `374` Lean 4 `--trust=0` kernel proofs (`374` `#print axioms` guards, `0` `sorry`/`admit`), `>= 95%` per-file coverage, and pinned hardware-PMU `O(n log n)` scaling suites. Alongside the compiler stand **`libzed`** (an 8-domain pure-Zed standard library covering core collections, I/O, codecs, crypto, EOP workflows, and math) and **`zed-benchmarks`** (a cross-language benchmark suite verifying native performance and bit-exact outputs). Hermetic self-compilation compiles `stage1 -> stage2 -> stage3` with bit-identical `stage2 == stage3` binaries and Diverse Double-Compiling (DDC) verification.

---

## 11. Intentional Non-Goals of Zed

A language is defined as much by what it refuses to add as by what it includes:

- **Classes, inheritance, and object identity.** Structs, structural interfaces, and uniform call syntax cover data modeling without duplicating concepts, and omitting object identity removes shared mutable state and data races.
- **User-defined operator overloading and custom precedence.** `+` and `*` mean the same thing in every file so readers never hunt for hidden definitions and the compiler can rely on algebraic laws for automatic parallelization.
- **General dependent types.** Arbitrary term equality inside types makes type checking undecidable and turns routine code into proof obligations; Zed's set-theoretic types, tractable $O(n \log n)$ refinement domains, and compile-time partial evaluation capture the practical safety wins while staying decidable and fast.
- **Viral effect annotations (`throws`, `async`, monad-transformer stacks, effect polymorphism).** Effect annotations cascade through every caller's signature on small internal changes. In Zed, external interaction enters exclusively through explicit typed ports, delivering Effect-Oriented Programming without function coloring.
- **Ambient mode-flipping flags (`-ffast-math`, global strict/unsafe toggles).** A function's meaning must be visible in its source text, never altered silently by a build flag or enclosing mode; precision and ordering tradeoffs are always explicit, localized, and error-bound checked.
- **A fixed lazy or strict evaluation strategy.** Unbounded default laziness causes unpredictable space leaks; strictness computes values nobody reads. Because Zed's semantics are order-independent, the compiler chooses demand-driven vs. eager evaluation by cost.
- **Separate preprocessor or syntactic macro dialects.** Compile-time specialization, schema/codec derivation, and symbolic transforms run through one uniform partial evaluator (`mix`) and typed `::zir` / `T::fields` introspection over ordinary Zed code.
- **Surface-level category-theory jargon.** Monads, functors, and adjunctions stay inside the compiler's algebra and optimizer rather than becoming a prerequisite vocabulary for reading application code.
