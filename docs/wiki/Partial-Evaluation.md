# Partial Evaluation in Zed

Most programming languages accumulate a dozen separate, mutually incompatible sub-languages over time: a static type checker, a runtime validation layer, a restricted `const fn` or `constexpr` dialect, a textual preprocessor (`#ifdef` / `#[cfg]`), templates or `const generics` alongside dynamic vtables, a separate macro system or external parser generator (`protoc`, `yacc`), a monolithic runtime archive alongside `no_std` forks, and manual caching or reactive frameworks.

Beneath the surface, every one of those mechanisms is a restricted fragment of a single mathematical idea: **Partial Evaluation (PE)** — specializing a program $p$ with respect to its early-known inputs $s$ to produce a residual program $\text{mix}(p, s)$ such that for all late-arriving inputs $d$:

```math
\text{eval}\big(\text{mix}(p, s),\, d\big) \;=\; \text{eval}(p,\, s,\, d)
```

Because every pure Zed subgraph is referentially transparent and every runtime execution trace is statically proved to be an acyclic data-dependency graph (DDG), Zed elevates Partial Evaluation into one **universal, composable mechanism** across the entire compiler, standard library, and runtime.

---

## 1. Two Generalizations That Unify Everything

Textbook partial evaluation splits inputs into just two buckets — concrete compile-time constants vs. unknown runtime values. Zed generalizes that model along two axes:

1. **Abstract values as early inputs (Domain PE):** The early input $s$ does not have to be a single literal number. It can be an abstract set of values tracked by `zed-domains`: an exact integer interval (`int[1..=65535]`), a congruence (`x mod 4 == 0`), a structural union, a physical dimension (`units("m s^-2")`), or a taint label (`#untrusted`). Partially evaluating a safety predicate against abstract inputs *is* static typechecking and proof discharge.
2. **A five-tier variability spectrum (`ChangeStratum`):** Inputs do not arrive only at compile time or per call. Every value-producing node in Zed's RVSDG IR (`ZirModule`) sits on a totally ordered variability lattice:

```math
\mathbf{S}_0 \;<\; \mathbf{I}_1 \;<\; \mathbf{L}_1 \;<\; \dots \;<\; \mathbf{L}_{D-1} \;<\; \mathbf{W}_D \;<\; \mathbf{H}_\infty
```

| Stratum | Name | When It Stabilizes | Compiler Action |
| --- | --- | --- | --- |
| **$`\mathbf{S}_0`$** | `Static` | Build time (literals, pinned `@hash` files, `TargetSpec`, types, shapes, units) | Constant folding, `mix` specialization, `.rodata` LUTs, dead-arm erasure |
| **$`\mathbf{I}_1`$** | `InitOnce` | Once at startup/session boundary (CLI flags, loaded config, schema) | One-shot hoisting into a direct slot — zero per-wave tracking overhead |
| **$`\mathbf{L}_d`$** | `LoopInvariant(d)` | Invariant across inner loop levels $d+1 \dots D$ | Trap-safe loop-invariant code motion (LICM) |
| **$`\mathbf{W}_D`$** | `WaveReactive(D)` | Changes across reactive waves, stream ticks, or live edits | Selective `@reactive` / DBSP incremental memoization with early cutoff |
| **$`\mathbf{H}_\infty`$** | `HotTransient` | Impure ports, `@cryptosafe` / `#secret` values, trivial transients | Inline recomputation; **never** cached, specialized, or LUT-indexed |

Because type checking and partial evaluation depend on each other (types can depend on compile-time values, and PE requires resolved, type-checked pure expressions), `zed-stage` schedules fine-grained facts in a single **interleaved Check–PE `CompileDag`** governed by a zero-duplication PE-blocker barrier.

---

## 2. How PE Powers Every Layer of Zed

- **Unified static and dynamic checking (Domain PE):** Every partial operation (division, array indexing, narrowed contracts) obeys one pure `T | #failureAtom` semantics. Partially evaluating the check against `zed-domains` either proves it statically (pruning the failure atom and emitting zero runtime guard), refutes it statically (producing a concrete counterexample witness), or leaves it residual as an explicit runtime check.
- **Constant folding and `S0` / `S1` staging (`mix`):** Any pure Zed function runs at compile time under explicit, deterministic resource caps (`StageLimits(W, M)`, defaulting to $W = 10^8$ abstract steps and $`M = 64\text{ MiB}`$). Call-site polyvariant specialization projects arguments onto a relevance mask (`SpecMask`) so irrelevant constants never cause code bloat, deduplicates folded clones by content hash (`CanonicalSpecHash`), and applies **Jones's "The Trick"** to turn small finite-domain dynamic lookups into `.rodata` tables.
- **Runtime tree-shaking (`< 1 MB` standalone binaries & `536 B` static-syscall ELF64):** Zed's pure-Zed runtime is ordinary library code parameterized by an `S0` `TargetSpec` record (`os`, `arch`, `cores`, `threads_allowed`, `freestanding`, `has_fpu`, `has_pmu`). Passing `--single-core`, `--no-threads`, or `--freestanding` specializes over `TargetSpec` and prunes unreachable arms, dropping unused subsystems (`pthreads`, work-stealing, `BigInt`, DBSP, hardware PMU) to `0 B`, downgrading single-core and WASI reference counting from atomic to non-atomic without maintaining a separate `no_std` fork, and keeping stripped standalone executables strictly under `1 MB`. When $`\mathbf{S}_0`$ PE folds `main` all the way down to constant `stdout`/`stderr` writes and an exit code, Tier-0 static-syscall Linux ELF64 emission (`x86_64` / `aarch64`) elides `libc` and `zed-rt` completely to emit a **`536 B` zero-dependency static executable** (`Hello, World!`).
- **Target, ISA, and OS specialization (`BuildEnv` / `TargetSpec`):** Build and platform configuration are ordinary typed `S0` records (`BuildEnv` and `TargetSpec`). Every OS and ISA branch is parsed and type-checked on every build; `GuardSelect` evaluates the `S0` condition and erases non-matching target branches completely — eliminating `#ifdef` / `#[cfg]` bit-rot.
- **Physical unit, taint, and contract erasure:** Physical units (`units("m s^-2")`, affine `units("degC")`), taint labels, `@erased` ghost proof fields, and symbolic/AD unit metadata sit at $`\mathbf{S}_0`$. Once verified and unit conversions are folded (`km -> m` folds to `* 1000.0`), projecting away $`\mathbf{S}_0`$ leaves raw unboxed registers with zero runtime overhead.
- **Futamura projections, dual-strategy lowering, and runtime staging:** One generic or shape-polymorphic function specializes via `mix` when type descriptors or matrix dimensions are $`\mathbf{S}_0`$, and lowers cleanly through witness/stride descriptors when dynamic. Declarative `struct ... grammar` codecs, format strings, regex matchers, HTTP/gRPC routers, and static bijective maps (`K <-> V`) are pure Zed interpreters that `mix` specializes via **Futamura's first projection** ($`\text{mix}(\text{interp}, \text{spec})`$) into straight-line native loops and zero-heap `.rodata` tables — while runtime `compile(...)` and Zed's **inverse-Futamura** shared `ZirModule` pipeline (`interpret_source`, `compile_source`, `interpret_zir`, `compile_zir_to_native`) reuse the exact same verified IR for dynamic staging and live binary evolution.

---

## 3. Concrete Before / After Examples

### 3.1 Platform Specialization: `#ifdef` / `#[cfg]` vs. Typed `BuildEnv` / `TargetSpec` PE

In **C/C++** and **Rust**, conditional compilation uses a separate preprocessor or attribute dialect that strips inactive tokens before type checking, so a typo in a non-host OS branch silently rots until CI runs on that OS.

**Before (C / Rust — untyped textual or AST-stripping conditional compilation):**

```c
// C: inactive branch is never even parsed or type-checked on Linux
#if defined(_WIN32)
  uint64_t ticks = win32_qpc_ticks(); // typo here goes undetected on Linux!
#elif defined(__linux__)
  uint64_t ticks = linux_monotonic_ns();
#endif
```

**After (Zed — ordinary typed `match` on `S0` `TargetSpec`, dead arms erased by `GuardSelect`):**

<pre><code><i>// Zed: every branch is type-checked on every host; GuardSelect prunes dead OS arms at S0.</i>
<i>// Unreachable target imports, capability grants, and runtime helpers drop to 0 bytes.</i>
<b>struct</b> <b>TargetSpec</b> {
  os: <b>#macos</b> | <b>#linux</b> | <b>#windows</b> | <b>#wasi</b>,
  arch: <b>#aarch64</b> | <b>#x86_64</b>,
}

pick_page_size(target: <b>TargetSpec</b>) -&gt; <b>int</b> {
  <b>match</b> target.os {
    <b>#macos</b> -&gt; <b>if</b> target.arch == <b>#aarch64</b> <b>then</b> 16384 <b>else</b> 4096,
    <b>#linux</b> -&gt; 4096,
    <b>#windows</b> -&gt; 4096,
    <b>#wasi</b> -&gt; 65536,
  }
}</code></pre>

When compiling for `aarch64-macos`, PE folds `pick_page_size(target)` to the literal constant `16384` and erases all other OS branches — while still type-checking every branch on Linux, macOS, and Windows builds alike.

---

### 3.2 Static vs. Dynamic Checking: Siloed Type Systems & JITs vs. Unified Domain PE

In **TypeScript** and **Python**, static type annotations are erased or ignored at runtime, forcing developers to duplicate every invariant as manual runtime `if` checks (while Python/Java JITs such as PyPy or HotSpot try to speculate those checks away only after warm-up).

**Before (TypeScript & Java — duplicated runtime guards or speculative JIT elimination):**

```ts
// TypeScript: static types cannot express non-zero or bounded range; must duplicate runtime checks
function normalizedBucket(xs: number[], idx: number, scale: number): number {
  if (scale === 0) throw new Error("div by zero");
  if (idx < 0 || idx >= xs.length) throw new Error("out of bounds");
  return xs[idx] / scale;
}
```

```java
// Java: bytecode always emits runtime bounds/zero checks and relies on a warm-up JIT to speculate them away
static int normalizedBucket(int[] xs, int idx, int scale) {
  return xs[idx] / scale; // ArrayIndexOutOfBoundsException / ArithmeticException at runtime
}
```

```python
# Python: type hints are unchecked at runtime; invariants require explicit guards or JIT tracing
def normalized_bucket(xs: list[int], idx: int, scale: int) -> int:
    if scale == 0:
        raise ValueError("div by zero")
    return xs[idx] // scale
```

**After (Zed — one `T | #failureAtom` semantics specialized by Domain PE):**

<pre><code><b>type</b> PositiveScale = <b>int</b>[1..=1000];

<i>// Caller with a statically bounded divisor: Domain PE proves `scale != 0` at S0.</i>
<i>// `#divByZero` is pruned from the return union (`#outOfBounds` bubbles automatically).</i>
scale_item(xs: [<b>int</b>], idx: <b>int</b>, scale: PositiveScale) -&gt; <b>int</b> | <b>#outOfBounds</b> =
  xs[idx] <b>div</b> scale;

<i>// Caller with an unrefined runtime divisor: `#divByZero` stays residual alongside</i>
<i>// `#outOfBounds`, handled cleanly in a single comma-separated multi-arm `else` clause.</i>
safe_bucket(xs: [<b>int</b>], idx: <b>int</b>, scale: <b>int</b>) -&gt; <b>int</b> =
  (xs[idx] <b>div</b> scale) <b>else</b> <b>#outOfBounds</b> -&gt; -1, <b>#divByZero</b> -&gt; 0;</code></pre>

One semantics covers both ends of the scripting-to-systems spectrum: refine the domain and the check disappears statically; leave the input dynamic and the failure atom remains explicit and checked.

---

### 3.3 `constexpr`, Templates & `const generics` vs. Stage-Polymorphic `mix`

In **C++** and **Rust**, compile-time evaluation is confined to a restricted sub-language (`constexpr`, `const fn`), while compile-time specialization (templates, `const generics`) and runtime polymorphism (`virtual`, slices, `dyn Trait`) require separate syntax and duplicate function signatures.

**Before (C++ templates/`constexpr` & Rust `const generics` — split static vs. runtime signatures):**

```cpp
// C++: separate template + constexpr overload for compile-time N vs. runtime span
template <size_t N>
constexpr double dot_static(const double (&a)[N], const double (&b)[N]) {
  double acc = 0.0;
  for (size_t i = 0; i < N; ++i) acc += a[i] * b[i];
  return acc;
}
```

```rust
// Rust: const-generic fixed-array API cannot unify with runtime &[f64] slices without duplicating code
const fn dot_static<const N: usize>(a: &[f64; N], b: &[f64; N]) -> f64 {
    let mut acc = 0.0;
    let mut i = 0;
    while i < N { acc += a[i] * b[i]; i += 1; }
    acc
}
```

**After (Zed — one ordinary function; `S0` dimensions specialize, `I1`/`W_D` dimensions run dynamically):**

<pre><code><i>// One pure Zed function — no `constexpr`, no template syntax, no separate runtime copy.</i>
dot(a: [<b>f64</b>], b: [<b>f64</b>]) -&gt; <b>f64</b> {
  n = <b>if</b> a.len &lt; b.len <b>then</b> a.len <b>else</b> b.len;
  <b>loop</b> i {
    <b>initial</b> acc = 0.0;
    <b>while</b> i &lt; n;
    av = a[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0.0;
    bv = b[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0.0;
    acc' = acc + av * bv;
    acc'
  }
}</code></pre>

When `a` and `b` have small `S0`-known lengths (or literal arrays), `mix` specializes and folds `dot` directly at compile time; when lengths arrive at runtime, the exact same function lowers to a tight native loop with `zed-domains` eliminating both `#outOfBounds` guards inside `i < n`.

---

### 3.4 External Parser Generators, Macros & Runtime JITs vs. Futamura Staging (`mix` & `compile`)

In **C/C++**, **Rust**, **Java**, and **Haskell**, zero-overhead binary parsers, serialization codecs, and static lookup tables usually require external code generators (`protoc`, `yacc`), fragile procedural macros, or complex type-level programming (`Template Haskell`, type families), while runtime specialization of user queries or rules requires embedding a separate bytecode interpreter or JIT engine.

**Before (External code generator, Rust `proc-macro` token-stream expansion, or hand-rolled runtime JIT):**

```text
schema.proto  -->  protoc / #[derive(Decode)] proc-macro  -->  generated parser/serializer code
runtime rule  -->  separate custom bytecode VM or ad-hoc JIT engine
```

**After (Zed — one pure interpreter specialized at `S0` via `mix` or at runtime via `compile`):**

<pre><code><i>// 1. Build-time Futamura 1st projection: declarative pure-Zed grammar derives both</i>
<i>//    parser and serializer, specialized at S0 into zero-allocation native byte loads/stores.</i>
<b>struct</b> GgufHeader <b>grammar</b> {
  bytes(0x47, 0x47, 0x55, 0x46)
  version: <b>u32</b> <b>with</b> endian(<b>#little</b>)
  tensor_count: <b>u64</b> <b>with</b> endian(<b>#little</b>)
  kv_count: <b>u64</b> <b>with</b> endian(<b>#little</b>)
}

<i>// 2. Runtime specialization: `compile(...)` invokes the exact same verified `mix` pipeline</i>
<i>//    on a late-arriving `I1` rule or threshold, emitting content-hashed W^X native code.</i>
make_threshold_filter(cutoff: <b>int</b>) -&gt; (<b>int</b> -&gt; <b>bool</b>) =
  compile((x: <b>int</b>) -&gt; x &gt;= cutoff);</code></pre>

---

### 3.5 Monolithic Runtime & `no_std` Forks vs. Slim PE Runtime (`< 1 MB` Down to `536 B`)

Traditional languages either link a large monolithic runtime archive (GC, thread pool, reflection, formatting tables) into every binary or force the ecosystem to maintain a parallel `no_std` / embedded fork.

In Zed, the runtime is parameterized by `BuildEnv` and `TargetSpec` at $`\mathbf{S}_0`$:

- A `--single-core`, `--no-threads` (`#noThreads` single-core specialization), `--freestanding`, or `wasm32-wasip1` / `wasm32-wasi` build specializes with `threads_allowed = false`, pruning the work-stealing thread pool (`0 B`) and lowering reference-count updates to plain non-atomic increments/decrements.
- A program that never uses `BigInt`, DBSP streams, or hardware PMU counters prunes those runtime modules completely (`0 B`), producing stripped standalone native executables strictly below `1 MB` with zero leaked compiler symbols.
- When $`\mathbf{S}_0`$ PE folds `main(m: MainArgs)` down to constant `stdout`/`stderr` writes and a constant exit status (such as `m.stdout <- "Hello, World!\n";`), Tier-0 static-syscall Linux ELF64 emission (`x86_64` and `aarch64`) elides `PT_INTERP`, `libc`, and `zed-rt` altogether — emitting a **`536 B` zero-dependency static executable** backed directly by raw `SYS_write` (with `EINTR` + short-write retry) and `SYS_exit_group` syscalls.

---

### 3.6 Symbolic Algebra, Automatic Differentiation, & Physical Units at $`\mathbf{S}_0`$

In traditional ecosystems, symbolic differentiation, automatic differentiation, algebraic simplification, and dimensional analysis live in separate external libraries (SymPy, CasADi, Boost.Units) that either incur runtime AST overhead or rely on brittle C++ template metaprogramming. In Zed, `derivative`, `integral`, `simplify`, `grad`, `jvp`, `vjp`, and `hvp` operate over canonical hash-consed ZIR alongside SI and affine (`degC`) dimensional checking, then erase all unit metadata at $`\mathbf{S}_0`$ before machine code emission:

<pre><code>fall(t: <b>f64</b> <b>with</b> <b>units</b>("s")) -&gt; <b>f64</b> <b>with</b> <b>units</b>("m") =
  0.5 * (9.81 <b>with</b> <b>units</b>("m s^-2")) * t * t;

<i>// Specialized at S0: `derivative(fall)` simplifies to `9.81 * t` with unit `m s^-1`,</i>
<i>// `grad`/`jvp` propagate units functorially, and unit metadata erases to a single `fmul`.</i>
speed_at(t: <b>f64</b> <b>with</b> <b>units</b>("s")) -&gt; <b>f64</b> <b>with</b> <b>units</b>("m s^-1") = derivative(fall)(t);</code></pre>

---

### 3.7 ML Compiler-Pushdown: Custom C++/CUDA Kernels & Tracing JITs vs. Pure-Zed PE Fusion

In **Python** ML stacks (**PyTorch**, **JAX**), writing quantized matrix multiplies, online softmax, or batched transforms in plain user code materializes large intermediate tensors and stalls on memory bandwidth. Achieving peak throughput requires dropping into hand-written C++/CUDA kernels or wrapping code in a separate tracing JIT (`torch.compile`, `jax.jit`) with distinct control-flow restrictions.

**Before (Python — separate tracing JIT or hand-written C++/CUDA fused kernels):**

```python
# Python / PyTorch: naive dequantize allocates a full fp32 weight tensor unless
# rewritten as a custom C++/CUDA/Triton kernel or traced by an external JIT compiler.
w_fp = q_weights.float() * scale   # temporary O(N) tensor allocation
out = (w_fp * x).sum()
```

**After (Zed — pure-Zed fused quantized dot, online softmax, and `vmap` specialized at $`\mathbf{S}_0`$):**

<pre><code><i>// Pure-Zed fused Q8 dequantize-dot + online softmax + vmap batching.</i>
<i>// When block/scale parameters or batch functions are S0, PE specializes and fuses</i>
<i>// dequantization into the inner GEMM / softmax reduction without temporary buffers.</i>
q8_dot_fused(q_weights: [<b>int</b>], scale: <b>f64</b>, x: [<b>f64</b>]) -&gt; <b>f64</b> {
  n = <b>if</b> q_weights.len &lt; x.len <b>then</b> q_weights.len <b>else</b> x.len;
  <b>loop</b> i {
    <b>initial</b> acc = 0.0;
    <b>while</b> i &lt; n;
    qw = q_weights[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
    xi = x[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0.0;
    acc' = acc + (<b>f64</b>(qw) * scale) * xi;
    acc'
  }
}

online_softmax_denom(logits: [<b>f64</b>]) -&gt; <b>f64</b> = <b>loop</b> i {
  <b>initial</b> .m = -1.0e300;
  <b>initial</b> .d = 0.0;
  <b>while</b> i &lt; logits.len;
  v = logits[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0.0;
  next_m = <b>if</b> v &gt; m <b>then</b> v <b>else</b> m;
  m' = next_m;
  d' = d * exp(m - next_m) + exp(v - next_m);
}.d;

vmap_f64(f: <b>f64</b> -&gt; <b>f64</b>, xs: [<b>f64</b>]) -&gt; [<b>f64</b>] = <b>loop</b> i {
  <b>initial</b> .out: [<b>f64</b>] = [];
  <b>while</b> i &lt; xs.len;
  x = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0.0;
  out' = out.push(f(x));
}.out;</code></pre>

Because `q8_dot_fused`, `online_softmax_denom`, and `vmap_f64` are ordinary pure-Zed functions with explicit acyclic loop recurrences, `mix` specializes `S0`-known scale factors, block geometries, and mapped closures directly into tight native or GPU loops — fusing dequantization in registers and reusing `RC=1` output buffers in place without a separate kernel DSL.

---

## 4. Unification Map: Traditional Mechanisms vs. Zed PE

| Traditional Siloed Mechanism | Common Languages | What It Really Is | How Zed Unifies It via PE |
| --- | --- | --- | --- |
| `#ifdef`, `#[cfg]`, build tags | C, C++, Rust, Go | Untyped textual/AST pruning of compile-time flags | Type-checked `S0` `BuildEnv` & `TargetSpec` records pruned by `GuardSelect` |
| `constexpr`, `const fn`, `comptime` | C++, Rust, Zig | Restricted subset of the language evaluated at `S0` | Any pure Zed function runs at `S0` under deterministic `StageLimits(W, M)` |
| Templates, monomorphization, `const generics` | C++, Rust | Compile-time specialization over `S0` types/constants | Stage-polymorphic `mix` + `SpecMask` + Dual-Strategy Lowering |
| Static typechecker vs. runtime guards | TypeScript, Python, Java | Split checking: compile-time vs. always-runtime | Unified Domain PE over `zed-domains` and `T \| #failureAtom` |
| JIT tracing & inline caches | Java (HotSpot), Python, JS | Late dynamic specialization over hot runtime values | `ChangeStratum` hoisting (`I1`/`L_d`) + explicit `@reactive` / `mix` |
| Proc-macros, `protoc`, `yacc`, regex JITs | Rust, C++, Java | Ad-hoc staging / Futamura 1st projection | Pure-Zed interpreters (`struct ... grammar`, codecs, routers) specialized by `mix` |
| Type families, rewrite rules, phantom types | Haskell, Rust | Encoding `S0` metadata inside the type system | First-class `S0` facets (`units(...)`, taint, `@erased` proofs) erased after checking |
| Monolithic runtime vs. `no_std` forks | Go, Java, Rust | Manually maintaining separate runtime builds per target | `TargetSpec`-parameterized pure-Zed Slim Runtime tree-shaken to `0 B` unused (`< 1 MB` stripped; `536 B` static-syscall Linux ELF64) |
| Manual caches & reactive frameworks | JS, Java, Python | Ad-hoc memoization of partially invariant computations | Unified `ChangeStratum` (`S0` fold, `I1`/`L_d` hoist, `W_D` `@reactive` early cutoff) |
| ML kernel fusion & tracing JITs | Python (PyTorch/JAX), C++/CUDA | Staging quantization, reduction, and batching loops into fused kernels | Pure-Zed loops (fused quant GEMM, online softmax, `vmap`) specialized by `S0` PE & compiler pushdown |

---

## 5. Non-Negotiable PE Invariants

Zed's partial evaluator obeys five strict invariants verified continuously in CI:

1. **Bit-exact 4-way semantic parity:** `zed-kernel == Pre-PE JIT == Post-PE JIT == Stripped AOT` across integers, canonical IEEE-754 floats, balanced-tree parallel reductions, and failure atoms.
2. **Deterministic resource termination:** Specialization never uses wall-clock timeouts. Exceeding `StageLimits(W, M)` or the per-function clone cap (`K_spec`) deterministically residualizes the subgraph at a later stratum with identical semantics.
3. **Hard `@cryptosafe` / `#secret` barrier ($`\mathbf{H}_\infty`$):** Secret-tainted values are statically forbidden from driving branches, specialization keys, code clones, `.rodata` LUT lookups, or reactive memo tables — preserving hardware constant-time execution (Intel DOIT, Arm DIT, RISC-V `Zkt`).
4. **Trap and effect purity:** Impure capability-port operations never reorder or duplicate across stages, and fallible expressions never hoist out of potentially zero-trip loops unless proved total or guarded behind a one-shot lazy slot.
5. **Full inspectability:** Developers and tooling can inspect pre-PE IR (`f::zir`), post-PE specialized IR (`f::residual`), lowered IR and native code (`zedc inspect --emit clif|vcode`), and active laws (`zedc inspect --relevant-laws <TARGET>`) deterministically.

---

## Further Reading

- [Zed Features Catalog](Zed-Features.md)
- [Motivations and Design Philosophy Behind Zed](Motivations-and-Design-Philosophy-Behind-Zed.md)
- [Design Philosophy, Goals & Pillars](https://github.com/ZedPL/zedc/blob/main/design/01-philosophy-and-overview/01-design-philosophy.md)
- [Interleaved Check–PE Compilation DAG, Staging & Totality](https://github.com/ZedPL/zedc/blob/main/design/05-compilation-and-runtime/02-interleaved-check-pe-dag.md)
- [Universal Partial Evaluation, Reactivity & Multi-Axis Staging Theory](https://github.com/ZedPL/zedc/blob/main/design/05-compilation-and-runtime/07-reactivity-and-staging-theory.md)
- [Bootstrapping `zedc` from Source](Bootstrapping.md)
- [Interactive Zed Documentation & Playground](https://zedpl.org/)
