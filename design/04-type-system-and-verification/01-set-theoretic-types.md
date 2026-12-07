# 01 — Set-Theoretic Types, Morphisms, Records, and Theories

[Part IV Index](README.md) › 01 — Set-Theoretic Types

This chapter specifies Zed's type language, kinded semantic subtyping, two-bound morphism variance and domain propagation, structural records and `Set(T)`, level names, recursive `.fold`/`.map` combinators, algebraic property tracking, and algebraic theories.

---

## 1. Type Language and Precedence

### 1.1 Abstract Grammar (Normative)

Every type expression conforms to the surface grammar in [`zed/grammar/syntax.peg`](../../zed/grammar/syntax.peg):

```text
t ::= b                             // base: int, rat, f16, bf16, f32, f64, bool,
                                    //   U8String, Utf8String, Utf16String, Utf32String,
                                    //   char8, char16, char32, Bytes, ()
    | t[r]                          // bracket refinement: interval, comparison, measure, class, self-binder
    | t where p                     // predicate refinement; written `(x: t where p)` apart from a declaration name
    | Utf8String matching grammar { ... }   // nominal grammar-refined string
    | t with f(...)                 // type carrying facet `f`
    | #atom                         // bare singleton atom
    | #atom(t)                      // payload-carrying atom (struct or tuple payload)
    | #atom(..) | #atom()           // atom with any payload; atom with empty-tuple payload
    | 3 | "a" | true                // literal singleton type
    | { l1, ..., ln }               // finite literal-set type (when elements are literals)
    | { f1: t1, ..., fn: tn }       // open structural record (width-subtyped)
    | K -> V                        // exact morphism (`L = U = K`)
    | K ->? V                       // partial-map morphism (`L = empty, U = K`)
    | L .. U -> V                   // general two-bound morphism (`L <: U`)
    | (k: K) -> V                   // named key level; `(a: A, b: B) -> V` is `A -> B -> V`
    | ((A, B)) -> V                 // single level keyed by tuple `(A, B)`
    | [t]                           // array sugar: `int[0..<_] -> t`
    | [t; d1, ..., dk]              // shaped array sugar: `int[0..<d1] -> ... -> int[0..<dk] -> t`
    | (t1, ..., tn) | (t,)          // tuple (n >= 2) and one-tuple
    | t | t                         // union
    | t & t                         // intersection
    | !t                            // kind-local complement
    | t \ t                         // difference (sugar for `t1 & !t2`)
    | N(a1, ..., an)                // named type application (empty args omitted when arity 0)
    | Set(t)                        // self-map set (`t ->? t` with `v == k`)
    | _                             // top type (every value)
    | ?                             // typed hole (prints narrowest derived type in repair menu)
    | #_ | (..) | {..}              // universal atom; universal tuple; universal struct
    | t for X in t1 | ... | tn      // carrier-bounded polymorphic type variable
```

### 1.2 Precedence and Bracket Refinement Words (Normative)

1. **Precedence** (tightest to loosest): postfix `[r]` and `matching` > prefix `!` > `&` > `|` > arrows (`->`, `->?`, `.. ->`, right-associative) > `with` > `where` > `for X in ...`.
2. **Difference `\`:** chains left-to-right only over operands containing neither `&` nor `|` unless parenthesized. Writing `int | f64 \ 0` is a compile error; write `(int | f64) \ 0` or `int | (f64 \ 0)`.
3. **No type-level `else`:** There is no type-level catch-all operator over loose atoms. An `else` expression's type is explicit difference and union (`§5.1`).
4. **Wildcards:** `..` stands alone inside delimiters; `(int, ..)` is not a valid type.
5. **Closed bracket-refinement vocabulary:** The identifiers permitted inside `t[r]` are strictly closed:
   - measures `len`, `card`, `num`, `den` paired with a range or comparison (e.g., `Utf8String[len 1..=80]`, `rat[num 0.., den 1..=16]`);
   - float class keyword `finite` (`f64[finite]`);
   - a binder name standing for the refined value itself (`int[x <= 5]`);
   - comma-separated multi-interval integer unions (`int[0..<32, 92, 127, 128..=159, 8234..=8238]`), equivalent to `int[0..<32] | 92 | 127 | int[128..=159] | int[8234..=8238]`, eagerly sorted and coalesced into minimal disjoint closed intervals (e.g., `127` and `128..=159` coalesce to `127..=159`). Runtime membership is tested via `x is T` / `x is not T` (which also narrows `x` in branches) or via the first-class prelude type `IntervalSet` with `x in s` / `x not in s` ([Code Generation and Targets §5c](../05-compilation-and-runtime/04-codegen-and-targets.md#5c-interval-sets-range-membership-and-switch-lowering)).

   Any other identifier inside `[r]` is a compile error listing these valid forms; general predicates are written with `where`.

---

## 2. Carriers, DNF, and Semantic Subtyping

### 2.1 Kinded Value Universes (Normative)

Types denote sets of runtime values partitioned into disjoint **carriers** (`CarrierMask` in `zed-types`):

| Carrier | Inhabitants | Top Form |
|---|---|---|
| `Unit` | `()` | `()` |
| `Bool` | `true`, `false` | `bool` |
| `Int` | Unbounded exact integers | `int` |
| `Rat` | Reduced exact rationals `p/q` (`q > 0`) | `rat` |
| `Float` | IEEE 754 `f16`, `bf16`, `f32`, `f64` (disjoint formats) | `bf16 \| f16 \| f32 \| f64` (`Float`) |
| `Utf8String`, `U8String`, `Utf16String`, `Utf32String` | Encoded immutable strings | string carrier |
| `Bytes` | Immutable byte sequences | `Bytes` |
| `Atom` | Bare `#tag` and payload `#tag(v)` atoms | `#_` |
| `Tuple` | Fixed-arity tuples `(v1, ..., vn)` | `(..)` |
| `Struct` | Finite-key structural records `{ f1: v1, ... }` | `{..}` |
| `Array` | Exact rank-keyed morphisms `int[0..<n] -> V` | `[ _ ]` |
| `Set` | Self-maps `T ->? T` where every value equals its key | `Set(_)` |
| `Morphism` | General maps and total/partial functions `(L .. U) -> V` | `_ ->? _` |

**Complement rule:** Negation `!t` is taken within the active carrier kind when combined with a positive carrier (`int & !0` is nonzero integers); top-level `!t` denotes `_ \ t` across all carriers. Distinct carriers are pairwise disjoint (`int & f64 == never`, `int & rat == never`, `f32 & f64 == never`).

### 2.2 Canonical Hash-Consed Representation and DNF (Normative)

1. Types are interned in an explicit per-session `TypeArena` referenced by `Copy` `TypeId` handles (zero global mutable state).
2. Every node caches its `CarrierMask` (`O(1)` disjointness fast path).
3. Canonicalization eliminates redundant connectives, flattens nested unions/intersections, absorbs `never`/`any`, and merges scalar domains and open/closed records eagerly.
4. Type printing renders via `TyDoc` in allocation-order-independent canonical order (independent of interner symbol IDs or arena allocation sequence), producing valid Zed surface syntax that parses back to an equivalent type.

### 2.3 Coinductive Semantic Emptiness (Normative)

Subtyping is defined strictly semantically:

$$S <: T \iff \text{is\_empty}(S \mathbin{\&} !T)$$

Runtime testing `x is T` evaluates to `true` iff value `x` inhabits `T`'s set; consequently, `S <: T` holds iff `x is T` is `true` for every value `x` of `S`.

1. **Recursive type admissibility:** Recursive `type` definitions MUST be:
   - **contractive** (every recursive reference is guarded by a constructor: atom payload, tuple, struct, or morphism);
   - **regular** (every recursive reference in a mutually recursive group passes the group's type parameters unchanged, ensuring finitely many reachable type components; non-regular definitions such as `type Nest(positional A) = #leaf(A) | #node(Nest((A, A)))` are rejected);
   - **monotone in emptiness** (checked conservatively: no recursive occurrence appears under `!`, to the right of `\`, or in the guaranteed domain of a morphism whose value type is empty or reaches the same recursive group, rejecting paradoxes such as `type Odd = (Odd) -> (#a & #b)` while admitting `type Loop = (Loop) -> int`).
2. **Sound polynomial emptiness (`EmptyEngine`):** Emptiness decomposes each carrier independently in DNF (scalar intervals/congruences/sets, atom tag/payload BDD-like subtraction, tuple projection splitting, open/closed record field splitting, and two-bound morphism emptiness) with coinductive memoization.
   - Emptiness is **sound and polynomial** and therefore **incomplete** on coNP-hard Boolean combinations: any type not proved empty counts as inhabited, so the checker never accepts an unsound subtyping and emits a case-split repair when a true subtyping falls outside the polynomial core.
   - Opaque fragments (grammar types, opaque `where` atoms, Presburger constraints) enter emptiness solely through recorded implications and derived outer domain elements.

### 2.4 Normative Differences from Classical Castagna Subtyping

| Aspect | Classical Castagna Semantic Subtyping | Zed Specification |
|---|---|---|
| Morphisms & Callables | Relations defined on any subset of domain (`int -> int <: int[0..<10] -> int`) | One two-bound law `(L ⊆ dom ⊆ U) -> V` (`L2 <: L1 ∧ U1 <: U2 ∧ V1 <: V2`): **callable functions** `(P...) -> R` / `A -> B` (`TypeNode::Fn`) carry open permission `U = _` (`P .. _ -> R`, contravariant in `P`), while **observable data morphisms** `L .. U -> V` (`TypeNode::Morphism`, including exact `K .. K -> V`, `K ->? V`, `Map(K, V)`, `[T]`) enforce bounded `U` (`int .. int -> int` is **not** `<: int[0..<10] .. int[0..<10] -> int`); `t -> never` is empty whenever `t` is inhabited |
| Arrow intersections | Unrestricted intersection of arrows | A single morphism has one value type; an overload set is a list of arrows sharing parameter arity, named/positional slots, and carrier bounds, resolved by [Chapter 03 §4](03-checking-and-narrowing.md#4-ufcs-infix-precedence-and-overload-coherence) |
| Recursive emptiness | Arbitrary guarded negation | Monotone-in-emptiness restriction (rejects self-referential empty-codomain arrows) |
| Polymorphism | EXPTIME polymorphic regular subtyping | Universally quantified signature variables treated as rigid opaque carriers in polynomial checking; concrete instantiation at every call site |

---

## 3. Two-Bound Morphism Types and Domain Propagation

### 3.1 Guarantee, Permission, and Variance (Normative)

Every morphism type carries two domain bounds:

- **Guarantee `L`:** keys statically guaranteed to be present;
- **Permission `U`:** keys statically permitted to be present (`L <: U`);
- **Codomain `V`:** type of values at present keys.

Surface forms fix `L` and `U` unambiguously:

| Surface Form | Internal Node | Guarantee `L` | Permission `U` | Lookup `m[k]` / Call `f(x)` |
|---|---|---|---|---|
| `(P1, ..., Pn) -> R` / `A -> B` (callable) | `TypeNode::Fn` | `P` (or `A`) | open (`_`) | Total call `R` on `P`; `::domain` / `::card` / `for` disallowed (`U` open) |
| `K .. K -> V` / `[T]` / literal displays (exact) | `TypeNode::Morphism` | `K` | `K` | `V \| #outOfBounds` if `K = int[lo..<hi]`; else `V \| #notFound` |
| `K ->? V` / `Map(K, V)` (partial) | `TypeNode::Morphism` | `never` | `K` | `V \| #notFound` |
| `L .. U -> V` (bounded) | `TypeNode::Morphism` | `L` | `U` | `V \| #notFound` (when `L` is strictly narrower than `U`) |
| `{ x: T1, y: T2 }` (open record) | `TypeNode::Record` | `{#x, #y}` | open (`#_`) | Field projection `s.x` total on `L`; computed `s[k]` widens to `_` outside `L` |

**Unified variance law (Normative):**

$$(L_1 .. U_1 \to V_1) <: (L_2 .. U_2 \to V_2) \iff L_2 <: L_1 \;\land\; U_1 <: U_2 \;\land\; V_1 <: V_2$$

Records, maps, arrays, sets, and callable functions obey this single variance law: contravariant in `L`, covariant in `U` and `V`. Three immediate consequences follow:

1. **Callable functions (`TypeNode::Fn` = `P .. _ -> R`):** Dual to open structural records (`{#x} .. #_ -> T`), callable function types carry open permission `U = _`. Substituting `U_1 = U_2 = _` reduces the unified law to classical contravariant parameter / covariant return subtyping (`P_2 <: P_1 ∧ R_1 <: R_2`), so `int -> int <: int[0..<10] -> int` holds for callables (enabling zero-ceremony higher-order calls and non-empty overload intersections `(int -> S) & (Point -> S)`), while preventing domain observation (`::domain`, `::card`, `for`) over unenumerable callables.
2. **Observable data morphisms (`TypeNode::Morphism` = `L .. U -> V`):** Bounded and exact collections enforce `U_1 <: U_2`, so `{"a", "b"} .. {"a", "b"} -> int <: Utf8String ->? int` and `{ x: int, y: bool } <: { x: int }`, while `int .. int -> int` is **not** `<: int[0..<10] .. int[0..<10] -> int` (protecting exact `::domain`, `::card`, `.inverse`, and iteration bounds).
3. **Collection-to-callable bridge:** Because `U <: _`, a single-level data morphism `Morphism(L, U, V)` subtypes a callable `Fn([P], R)` if and only if `P <: L ∧ V <: R` — so arrays and exact maps pass directly wherever a callable function is expected (preserving Pillar `P1`, application ≡ indexing), whereas an open-permission callable `Fn` (`U = _`) never subtypes a bounded data morphism with `U_2 != _`.

**Lookup miss-atom law (Normative):**

1. If `k <: L`: lookup `m[k]` has type `V` (total; no runtime check survives).
2. If `k` is disjoint from `U`: **compile error** (a lookup that provably cannot hit is an always-failing operation).
3. Otherwise (including `k` straddling `U`):
   - `V | #outOfBounds` iff `L = U = int[lo..<hi]` is one contiguous integer interval (arrays, strings, indexed definitions over intervals, and loop histories `sim::frames`);
   - `V | #notFound` on every other level (`K ->? V`, `L .. U -> V` with `L != U`, non-interval exact domains like `{0, 2, 5} -> V` or `{"a", "b"} -> V`).
4. A level never produces both miss atoms. Writing `xs[i] else #notFound -> 0` on an array warns that the `#notFound` arm is unreachable and leaves `#outOfBounds` unhandled.
5. A lambda checked against `K ->? V` has its body checked against `V`, not `V | #notFound`, keeping stored atoms distinct from key absence.

### 3.2 Domain Bound Propagation Table (Normative)

Given `m : (L .. U) -> V`, every operation preserves `L' <: U'` with `L'` under-approximating and `U'` over-approximating the runtime domain:

| Operation | Output `L'` | Output `U'` | Output Value / Result Type |
|---|---|---|---|
| `fam(D, i -> e)` / display / function | `D` | `D` | Type of `e` under `i : D` (exact by construction) |
| `m.map(f)` (`f : V -> W`) | `L` | `U` | `W` |
| `f(m)` stripping loose atoms `E` from `V \| E` | `L` | `U` | `V \ E` inside `f`; call result unions `E` (merged failures) |
| `m.where(p)` (runtime predicate) | `never` | `U` | `V` |
| `m.where(p)` (`p` proved on `L0 <: L`) | `L0` | `U` | `V` |
| `m.where(v -> v is T)` | `never` | `U` | `V & T` |
| `.take(n)` / `.drop(n)` / `.slice(r)` | Exact shifted sub-interval if `L = U = lo..<hi` in natural order; else `never` | Same exact sub-interval; else `U` | `V` (rejected on strings; use views) |
| `m[k]` | — | — | `V` if `k <: L`; static error if `k & U == never`; else `V \| #outOfBounds` (exact int interval) or `V \| #notFound` |
| `m.rekey(f)` (proof-grade injective) | Known images `f(L)`, else `never` | Image `f(U)` or `f` codomain | `V`; preserves `card(dom') = card(dom)` |
| `m.group(f)` | Outer: known `f(L)` else `never`; inner: `L = U` exact | Outer: `image(f)`; inner: exact | `V`; every inner group has `card >= 1` (never `#empty`) |
| `m.image` | Guaranteed leaves where known, else `never` | `V` | `Set(V)` (`card <= keypaths`, nonempty if guaranteed keypath) |
| Key widen `w(k) -> k -> v` | Outer `w(L)`; inner `L ∩ w^-1(g)` | Outer `w(U)`; inner `U ∩ w^-1(g)` | `V` where domain arithmetic computes image/preimage; else `group` |
| `m >< op` / `.reduce(op)` | — | — | `V` if `L != never`, or `op` has `identity(e)`, or `else #empty -> init`; static error if `U == never` without `identity`; else `V \| #empty` |
| `.first` / `.last` / `.maxBy` / `.minBy` | — | — | `V` if every traversed `L != never`; else `V \| #none` (`.maxBy`/`.minBy` yield full winning tie class) |
| Truncate `(... -> _)` | Unchanged | Unchanged | Subtrees discarded |
| Piecewise `a ⊎ b` | `L_a \| L_b` | `U_a \| U_b` | `V_a \| V_b` (requires `U_a & U_b == never` or declared reducer) |
| Inner join `k1 && k2` | `L_a & L_b` | `U_a & U_b` | `(V_a, V_b)` |
| Left join `k1 && ?k2` | `L_a` | `U_a` | `(V_a, V_b \| #none)` |
| Outer join `k1 \|\| k2` | `L_a \| L_b` | `U_a \| U_b` | `(V_a \| #none, V_b \| #none)` |
| Difference join `k1 && !k2` | `L_a \ U_b` | `U_a \ L_b` | `V_a` (bounds cross via contravariance) |
| Symmetric diff `joinR(#keep, #drop, #keep)` | `(L_a \| L_b) \ (U_a & U_b)` | `(U_a \ L_b) \| (U_b \ L_a)` | `V_a \| V_b` |
| Foreign-key inner `joinR(#assertEmpty, #keep, #drop)` | `L_a` | `U_a & U_b` | `(V_a, V_b)` |
| Asserted left `joinR(#keep, #keep, #assertEmpty)` | `L_a \| L_b` | `U_a` | `(V_a, V_b \| #none)` |
| `a.zip(b)` (equality join) | `L_a \| L_b` | `U_a & U_b` | `(V_a, V_b)` |
| `.sort(...)` | Outer rank `int[0..<n]` (`L = U`) | Same | `V` (flat `int[0..<N] -> V` on rank-keyed sources) |
| `.orderedValues` | Flat `int[0..<N]` (`L = U`) | Same | `V` |
| `a ++ b` (rank levels `0..<n`, `0..<m`) | `0..<n + m` | `0..<n + m` | `V_a \| V_b` (rejected on non-rank `int`-keyed maps; use `.orderedValues ++` or `merge`) |
| `s with { x = e }` | `L \| {#x}` | `U \| {#x}` | `e`'s type at `#x`; unchanged elsewhere |
| `m.scan(op)` (ranked level) | `L` | `U` | `V` (prefix includes own entry; never `#empty`) |
| `flatMap` / multi-`emit` | Outer unchanged | Outer unchanged | Exact inner level per entry (`card >= 0`) |
| `m.patch(delta)` | `L \ U_delta` (`L \| L_delta` if no `#delete`) | `U \| U_delta` | `V` plus `#exists` / `#missing` / `#outOfBounds` unless statically discharged (always-failing edit is a compile error; `#insert`/`#delete` rejected on rank levels) |
| `xs.splice(delta)` (`int[0..<n] -> V`) | `0..<n'` (`n' = n + I - D`) | `0..<n'` | `V` plus `#missing` / `#outOfBounds` unless discharged (`#insert` in `0..=n`, others in `0..<n`) |
| Store / port read | `never` | Schema domain | `V \| E` (`E` port failure atoms) |

**Unified 3-region join law (Normative):** Every binary join, `zip`, and `⊎` is determined by the region triple `(left-only, both, right-only)` over `P_left = U_a \ L_b`, `P_both = U_a & U_b`, and `P_right = U_b \ L_a`. Removing memberships excluded by `#assertEmpty`, `U'` is the union of kept `P_r` and `L'` is `(L_a | L_b)` minus every dropped `P_r`. If `L' ⊄ U'`, no pair of domains satisfies the `#assertEmpty` assertion and the join is a compile error.

---

## 4. Structural Records, `Set(T)`, and Struct Laws

### 4.1 Open vs. Closed Structural Records (Normative)

1. A record type `{ f1: t1, ..., fn: tn }` denotes a finite-key dependent product whose guaranteed fields are `{#f1, ..., #fn}` with open permission (`{..}`), equivalent to the intersection `{ f1: t1 } & ... & { fn: tn }`. Width subtyping follows directly from intersection subtyping.
2. Internally, `zed-types` distinguishes **open** structural records (standard surface `{ x: int }`, admitting extra fields) from **closed** records (exact field sets, used in internal canonicalization and exact structural meets). Intersecting a closed record with a record carrying any unmentioned field yields `never`.
3. A record display `{ x: 1, y: 2 }` and an atom-keyed map display `{ #x -> 1, #y -> 2 }` denote the same runtime value and type.
4. **Functional `with` update (`s with { a.b = v }`):** Updates preserve all unmodified fields at runtime (including width-subtyped extra fields and branch-specific fields on unions of records). Type-level batch update `record_with_fields` updates `k` fields in `O((|fields| + k) log k)` and distributes through `Union`, `Inter`, and `Diff` (supporting narrowed union intersections such as `({ x: int, y: int } | { x: int, z: bool }) & !{ x: 0 }`).
5. **Computed atom-key lookup `p[k]`:** When `k <: L`, types as the union of the selected fields' types; if `k` may fall outside `L`, types as `_` (since open records permit extra fields of any type) and must be narrowed with `is`.

### 4.2 Struct Declarations, `import`, and `local` Fields (Normative)

1. **Named constructor arguments:** `struct Point { x: int, y: int }` introduces a structural record type alias and a named-argument constructor `Point(x: 1, y: 2)` (punning `Point(x:, y:)` permitted). Positional constructor arguments are rejected with a verified labeling repair.
2. **Field defaults and dependent refinements:** A field's default expression or refinement may reference earlier fields of the same struct (`struct Span { lo: int, hi: int[lo..] }`); forward references are rejected.
3. **Struct `import` composition:** `struct ColoredPoint { import Point, color: Utf8String }` expands `Point`'s fields and laws structurally:
   - Import paths in struct bodies MUST be single-segment struct names visible in scope (unqualified local or selectively imported structs).
   - Cyclic struct imports are rejected; diamond DAG imports are memoized by visited `DefId` in `O(V + E)` (avoiding exponential blowup).
   - Duplicate field rules: importing the same field name with equivalent types (`import + import` or `import + own`) deduplicates cleanly; conflicting field types or duplicate own fields (`own + own`) are rejected with `E_DUPLICATE_FIELD`.
4. **`local` struct fields:** `struct Money { local cents: int[0..] }` exports `Money` while restricting access to `cents` to the declaring unit. Outside that unit, field projection (`m.cents`), construction naming `cents`, pattern binding `Money(cents: c)`, and structural matching `{ cents: int }` are rejected, and `Money::fields` omits `cents`. Equality, hashing, and value printing remain structural over all fields; `struct` declarations remain purely access-controlled structural records without hidden random GUIDs (for explicit nominal distinctness even within the same unit, see item 8 below).
5. **Struct `law` members:** A struct body may contain `law name(params) = expr` obligations over its fields. Laws become part of the type (narrowing the structural record to inhabitants satisfying the laws) and are discharged at construction or ascription sites, keyed by `(value_content_address, law_member)`.
6. **`@erased` ghost fields and abstract interface predicates:** A struct (particularly an opaque struct with `local` fields) MAY declare `@erased` specification fields (for example, `@erased local absorbed: Bytes;`) to track ghost history or abstract invariants across streaming or incremental operations without retaining runtime state:
   - `@erased` fields are type-checked and domain-checked as ordinary pure Zed expressions.
   - Reads of `@erased` fields are permitted **exclusively** inside `law`, `@ensure`, `@invariant`, `proof`, and other `@erased` field expressions; reading an `@erased` field in any runtime expression is a compile error.
   - Every `@erased` field is guaranteed erased to **0 runtime bytes** in `ResidualZir`, memory layouts, `@noalloc`, `@preallocated`, and `@cost` accounting.
7. **Interfaces (duck typing, formalized):** A value meets an `interface` when every required member resolves either as a record field or as an in-scope function taking the value as its first argument. Function-satisfied members elaborate at the call site into `v with { m = m(v) }`, so callees always receive plain structural records and separate compilation is preserved. Runtime `v is { name: _ }` inspects fields only. An `interface` MAY also declare `@erased` abstract specification predicates and abstract `law` obligations, which each implementing struct or model discharges over its own concrete or `local` fields.
8. **Zero-cost nominal distinctness (without hidden GUIDs):** Whenever distinct domain identities share an identical underlying representation (such as `UserId` vs. `OrderId` both backed by `int`), Zed provides two explicit, deterministic, zero-runtime-byte mechanisms strictly derived from canonical plain-text source (`P12`/`P13`, never out-of-band database UUIDs):
   - **Singleton-payload atom wrappers:** `type UserId = #userId(int);` and `type OrderId = #orderId(int);` are disjoint nominal types guaranteed to unbox directly to the bare `int` register representation with `0` heap/tag bytes ([ZIR and Memory §3.1](../05-compilation-and-runtime/01-zir-and-memory.md#31-compiler-derived-safe-domain-and-pointer-niches)).
   - **Prelude `#semantic` `brand(#tag)` facet:** `type UserId = int with brand(#userId);` attaches an explicit nominal brand facet erased completely before codegen (`0` runtime bytes) while rejecting unbranded or mismatched-brand mixing statically.

### 4.3 `Set(T)` (Normative)

`Set(T)` denotes partial self-maps `T ->? T` whose value at every present key equals that key.

1. `Set(T)` is **covariant** in `T` (`Set(int[0..<10]) <: Set(int)`).
2. A value qualifies as a `Set(T)` semantically (not nominally): set displays `{"a", "b"}`, `m::domain`, `T::values`, and maps where every entry satisfies `k == v` qualify; `{ 1 -> 2 }` and `["a", "b"]` do not.
3. Exact sets carry domain guarantees via intersection: `T::values` has type `Set(T) & (T -> T)` and `{"a", "b"}` has type `Set("a" | "b") & (("a" | "b") -> "a" | "b")`.
4. `{T}` and `{..T}` are not set types.

---

## 5. Definitions, Enumerations, `.fold`, and `.map`

### 5.1 Type Definitions and Atom Family Marking (Normative)

1. `type Name = t` and `type Name(X1, ..., Xn) = t` are structural abbreviations (type functions). Type parameters are named by default unless marked `positional`; constructor calls always pass type arguments by name.
2. **Schema-computed types:** `type Order = q.Order` may bind to a type computed by compile-time evaluation from pinned build files (see [Chapter 03 §5.3](03-checking-and-narrowing.md#53-content-addressed-hashing-and-zedpins-normative)).
3. **Family vs. loose atom marking:** Naming a union (`type Color = #red | #green | #blue`) marks its atoms as **family atoms** (data). Inline unions (`int | #notFound`) carry **loose atoms** (failures). Marking propagates through set operations:
   - `a | b` and `a & b` mark an atom if either operand marks it;
   - `a \ b` preserves the marking of `a`;
   - narrowed family atoms print as `Color & #red` so printed types preserve marking when parsed back.
4. **Typing `else`:** For `e : t` and `d : u`, `e else #a -> d` has type `(t \ (#a | #a(..))) | u`, stripping both bare `#a` and payload `#a(..)` regardless of family marking.

### 5.2 Enumerations as Named Atom Families (Normative)

Zed has no `enum` keyword. A named atom union (`type Size = #small | #medium | #large;` or tagged union `type Shape = #circle(r: f64) | #rect(w: f64, h: f64);`) provides four uniform operations:

1. **Order:** Lexical by tag name by default, or declaration order via `with order(#declared)`.
2. **Enumeration:** `Size::values` yields the exact set `Set(Size) & (Size -> Size)` in `Size`'s order.
3. **Text round-trip:** `Utf8String(s)` formats family atoms in surface syntax; `Size(text)` parses back or returns `#invalid`.
4. **Bijective code maps:** An exact map `sizeCode: Size -> int = { #small -> 0, #medium -> 1, #large -> 2 }` supports `.inverse`, which checks injectivity exhaustively (`CheckedExhaustive`) on literal displays and yields `V ->? K | #collision` otherwise.

### 5.3 Recursive `.fold` and Regular `.map` (Normative)

1. **`.fold(alg)`:** Every regular recursive `type Name = t` whose recursive occurrences appear exclusively in **value positions** (union members, struct fields, tuple components, atom payloads, or codomains of type-enumerable morphisms — never in keys or function parameter positions) exposes bottom-up structural catamorphism `.fold(alg)` requiring `alg : layer(Name, R) -> R`.
   - Mutually recursive groups accept one named algebra per member (`e.fold(Expr: fe, Stmt: fs)`).
   - `.fold` guarantees structural termination without extra evidence, permits parallel evaluation of independent children, and satisfies uniqueness and fusion (elaborating to kernel `fix`, not collection-level `fold`).
   - Direct structural recursions (including paramorphisms reading children directly and mutual/tupled structural recursions) and terminating failure-free builds (`b(s).fold(alg)`) are automatically recognized for deforestation/fusion without building intermediate trees.
2. **`.map(Param: f, ...)`:** Every regular parameterized `type Name(X1, ..., Xn) = t` exposes `.map`, taking one named function per mapped parameter (always by parameter name, even if the type parameter is `positional`). Mapped parameters must occur only in value positions. Functor identity, composition, and map-fold fusion laws hold automatically.

---

## 6. Level Names

### 6.1 Four Unified Spellings (Normative)

Every morphism type has key levels (outermost first) and a leaf value. A single concept of **level name** may be written in four equivalent ways:

| Spelling | Example | Names Assigned |
|---|---|---|
| Domain variable in key/leaf position | `name -> score` | level `name`, leaf `score` |
| Named arrow parameter | `(region: Utf8String) ->? int` | level `region` |
| Named shape dimension | `[f32; n: _, h: 224, w: 224, c: 3]` | levels `n`, `h`, `w`, `c` |
| `names` hint facet | `Utf8String ->? [Utf8String ->? int] with names("region", "day", "sku", "quantitySold")` | every level and leaf |

### 6.2 Five Compile-Time Checks and Zero Runtime Cost (Normative)

`names(s1, ..., sn)` is a prelude hint facet checked at compile time by five rules:

1. **Count:** `n` MUST equal the number of key levels plus one for the leaf (`[t]` = 1 level; `[T; d1..dk]` = `k` levels; `(a: A, b: B) -> V` = 2 levels; type variable = 1 level).
2. **Valid identifier:** Each string MUST be a valid Zed identifier (no trailing `'`, not a keyword) or `"_"` (unnamed).
3. **Distinctness:** No two levels of the same type may share a non-`"_"` name (including after generic instantiation when a type variable `V` instantiates to a nested named map).
4. **Agreement:** If another spelling names the same level in one declaration, the names MUST match (unless `names` writes `"_"`).
5. **Compile-time literals:** Every argument MUST be a string literal or compile-time constant folded by partial evaluation.

**Zero runtime cost:** `names` is a hint facet. Type identity and `==` ignore level names, passing a map never checks caller-vs.-callee level names, and runtime representation is identical with or without names.

### 6.3 Propagation Through Remaps, Reductions, and Joins (Normative)

| Output Pattern Construct | Resulting Level / Leaf Name |
|---|---|
| Bare source level or `as` binder | That name |
| Explicit `name: expr` | `name` (never modified) |
| Unnamed derived key/leaf expression | `"_"` |
| Operator reduction `k >< op` | `<word>_<leaf>` (or `<word>` if leaf unnamed) using fixed table below |
| Named function reduction `k >< f` | `f_<leaf>` (or `f`) |
| Lambda / qualified / other reducer | `reduce_<leaf>` (or `reduce`) |
| Join term (`&&`, `\|\|`, `&& ?`, `&& !`) | Operands joined by `_innerJoin_`, `_outerJoin_`, `_leftJoin_`, `_diff_` (parentheses ignored) |
| Derived collision with an existing level name | First free suffix `_2`, `_3`, ... (outermost first; explicitly written clashes stay errors) |

**Fixed operator reduction words:** `(+)` → `sum`, `(*)` → `product`, `(++)` → `concat`, `(&&)` → `all`, `(||)` → `any`, `(-)` → `difference`, `(/)` → `quotient`, `(^)` → `power`, `(div)` → `intQuotient`, `(mod)` → `remainder`.

**Named operations and introspection:**

- **Joins by name:** Tuple sources join on shared level names regardless of which spelling introduced them.
- **Named slicing `m[n: k]`:** Applies lookup `m[k]` at level `n`, preserving remaining levels and their names; multi-name slices apply outermost-first.
- **Introspection & Display:** `x::names` and `T::names` evaluate to a compile-time tuple of string literals (using `"_"` for unnamed levels). Tooling displays maps with at least one named level as aligned tables (except `char32` families, which print as text); `Utf8String(m)` ignores names.

---

## 7. Algebraic Property Tracking and Evidence Grades

### 7.1 Per-Arrow Property Record (Normative)

Algebraic properties are tracked **per arrow** (carrier-specific: `+` is associative on `int` and `rat`, refuted on `f64`), covering:

- **Reduction & parallelism:** `associative`, `commutative`, `idempotent`, `identity(e)`, `zero(z)`, `selective`;
- **Key transforms & staging:** `injective`, `surjective`, `inverse(g)` (one- or two-sided);
- **Monotonicity & fixpoints:** `monotone(↑s | ↑ | const | ↓ | ↓s)` per argument, `inflationary(on L)`;
- **Distributivity:** `leftDistributesOver(g)`, `rightDistributesOver(g)`;
- **Order & equivalence predicates:** `reflexive`, `symmetric`, `transitive`, `total`.

Built-in operator axioms include exact `int`/`rat` ring laws, IEEE 754-2019 `minimum`/`maximum` (`zero(f64(#NaN))`, `identity(f64(#inf))` / `identity(-f64(#inf))`, `-0.0 < +0.0`), float additive identity `-0.0` (not `+0.0`), two's-complement bit identities (`bitOr`: `identity(0)`, `zero(-1)`; `bitAnd`: `identity(-1)`, `zero(0)`; `bitXor`: `identity(0)`), and the integer polynomial residue homomorphism `p(x, ...) mod k == p(x mod k, ...) mod k`.

### 7.2 Evidence Grades and the Soundness Split (Normative)

Every obligation carries a proof term with a trust grade:

$$\text{Axiom} \;>\; \text{CheckedExhaustive} \mid \text{Proved}(\text{cert}) \;>\; \text{Bounded} \;>\; \text{Obligated} \;>\; \text{Unknown}$$

`Derived(rule, premises)` takes the **meet** of its premises' grades. An explicit waiver `@assume(...)` attaches `Assumed(site)` beside the achieved grade without elevating the grade itself.

| Evidence Grade | Typing-Relevant (`injective`, `inverse`, collision elimination) | Static Deterministic Regroupings | Dynamic Scheduling Freedoms (combine-as-arrives, re-delivery) |
|---|---|---|---|
| `Axiom`; `Derived` from proof-grade premises | Yes | Yes | Yes |
| `CheckedExhaustive`; `Proved(cert)`; solver facts | Yes | Yes | Yes |
| `Bounded` / `Obligated` (property tests) | No (rejected) | No (rejected) | No |
| `Assumed(site)` (`@assume`) beside sub-proof grade | No (rejected) | Yes (written trust; canonical deterministic tree; rejected under `--strict`) | No |
| `Unknown` | No | No | No |

### 7.3 Derivation, Exhaustive Checking, and Demand-Driven Discharge (Normative)

1. **Strict tonicity (`↑s` / `↓s`):** Derived structurally over `int` and `rat` intervals (`+`, `-`, `*` on single-sign factors, `x^n`, `div`, `min`, `max`), requiring totality (any possibly-failing subterm caps the grade at non-strict `↑`/`↓`). Any total unary `↑s` or `↓s` function on `int`/`rat` is `injective` at proof grade (never on floats or `@checked` types).
2. **Selection rule:** `(a, b) -> if cmp(K(a), K(b)) { a } else { b }` for total lexicographic key `K` (excluding NaN) is `selective`, `associative`, and `idempotent`, and `commutative` iff `K` is proved `injective`.
3. **Carrier transport:** `(x, y) -> encode(op(decode(x), decode(y)))` transports `associative`, `commutative`, and `zero(encode(z))` under one-sided `decode(encode(a)) == a`, and additionally `idempotent` and `identity(encode(e))` under two-sided invertibility.
4. **Finite-domain `CheckedExhaustive` without `O(N^3)` blowup:**
   - Selective tables are verified in `O(N^2)` via ordered left/right-zero clique decomposition.
   - General `N × N` operation tables use **Light's test** in `O(N^2 log N)` with a generating set `G` (`|G| <= floor(log2 N) + 1`) selected order-independently via Hopcroft color refinement (`O(N^2 log N)`), refusing tables requiring larger generating sets structurally rather than depending on declaration order.
5. **Demand-driven checking:** Zed functions need no `@associative`/`@commutative` annotations; any reduction, scan, `fix`, or optimizer pass discharges required laws automatically from the callee body and caches results by `(content_address, law)`. Refutations reject with concrete counterexamples; foreign operators require `@assume` or a `Proof`.
6. **Overload consistency:** Every built-in arrow of an operator must satisfy that operator's axiomatic laws (e.g., `+` is always commutative; non-commutative concatenation is `++`).

---

## 8. Algebraic Theories, Models, and Derivations

### 8.1 Theories as Interfaces with Laws (Normative)

1. A **theory** is an `interface` declaring at least one `law` member (own or imported via `import BaseTheory(T)`), such as `Semigroup(T)`, `Monoid(T)`, `NonCommRing(T)`, `CommRing(T)`, `Ring(T)`, and `Field(T)`. Theories MAY also declare `@erased` abstract specification predicates (§4.2 item 6) referenced exclusively by `law`, `@ensure`, `@invariant`, and `proof` clauses.
2. **Models are ordinary values:** A struct or record satisfies a theory structurally (supplying any `@erased` predicates over its own concrete or `local` fields). Models are passed explicitly as function arguments (never inferred by global instance search, eliminating type-class diamond coherence problems). All law obligations are checked at proof grade when the model is ascribed or passed, cached by `(model_address, law, type_args)`, while downstream caller proofs key against the **theory/interface content address** rather than the provider model's implementation digest ([Chapter 06 §4.3](./06-contracts-and-proofs.md#43-canonical-zedproof-artifacts---replay-only-and-interface-pinned-reuse)).
3. **Partial theory operations:** An interface field's type may reference earlier fields of the same interface (e.g., `Field.inv : ((a: T where a != zero) -> T) & ((a: T where a == zero) -> #divByZero)`). Models must satisfy every arrow of the intersection; junk totalizations (`inv(0) = 0`) are rejected.
4. **Operator notation elaboration:** Inside any function or law holding a theory parameter over type variable `T`, operators elaborate to the theory's fields (`*` → `mul`, `+` → `add`, unary `-` → `neg`, binary `-` → `sub`, `/` → `mul(a, inv(b))`, `<=`/`<` → `le`/`lt`, `0`/`1`/`n` → `zero`/`one`/`ofNat(M, n)`) subject to four rules:
   - `+` requires a commutativity law on `add`;
   - `/` requires a commutativity law on `mul`;
   - theories with `inv` require proof-grade laws with no refuted carrier axioms (so `f64` is never a `Field` model);
   - two theory parameters over the same carrier providing the same field are rejected as ambiguous (repaired by qualified calls `mon.add(a, b)`).

### 8.2 Theorems, Derivations, Induction, and Reflection (Normative)

1. **Theorems:** A `law` taking a theory binder proves a property once for all models; proof-grade status requires termination evidence for every demanded recursion/loop.
2. **Derivations:** A `proof { a == b == c }` or ordered chain (`<=`/`<`, `>=`/`>`) elaborates to `#chain` proof steps, discharging each link and transitivity obligation through the verification ladder ([Chapter 06](06-contracts-and-proofs.md)).
3. **Integer induction:** `#induction` supports explicit induction over `n: int[lo..]`, generalizing subsequent and dependent binders into base `P(lo)` and step `P(n) => P(n + 1)`.
4. **Theory morphisms:** Functions transforming models (`additive(ring: CommRing(T)) -> Monoid(T)`, `dual(ord)`) transport theorems without code duplication.
5. **Reflected normalizers (`@decides(Theory)`):** A Zed normalizer with a proof-grade soundness law registers into verification rewriting via `#reflect`, reifying theory expressions directly from the meaning function's cases.
6. **Statement quality reports:** The toolchain reports (a) elaborated theorem forms, (b) vacuous laws whose premises are unsatisfiable, and (c) **trivial models** on 1- and 2-element carriers using arc-consistent clause propagation (linear on acyclic law graphs; stops at the first dead-end choice on hard NP-complete cyclic graphs unless `@exhaustive` is written).

### 8.3 Boundary with Dependent Type Theory (Rationale)

Zed deliberately excludes arbitrary value-computed type families (`Π`), undecidable non-`bool` propositions, higher-kinded quantification inside statements, and proof extraction. Instead, refinement types, finite-domain witnesses, erased proofs, and canonical-form kernel equality keep type checking decidable, polynomial, and free of conversion-cache soundness bugs.
