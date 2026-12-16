# Numerics, Precision, Quantization, Linear Algebra, and Symbolic Math

[Zed Specification](../README.md) › [Part IV — Type System and Verification](./README.md) › Numerics, Precision, Quantization, Linear Algebra, and Symbolic Math

**Related chapters:** [Set-Theoretic Types](./01-set-theoretic-types.md) · [Domains and Solvers](./02-domains-and-solvers.md) · [Facets, Physical Units, and Security](./04-facets-units-and-security.md) · [Contracts and Proofs](./06-contracts-and-proofs.md) · [Diagnostics and Repairs](./07-diagnostics-and-repairs.md) · [Values and Equality](../03-core-calculus-and-semantics/02-values-and-equality.md) · [Codegen and Targets](../05-compilation-and-runtime/04-codegen-and-targets.md) · [Bibliography](../07-references/bibliography.md)

---

## 1. Normative Default: Strict IEEE 754 and Exact Arithmetic

1. **Inviolable default:** Unannotated `f64`, `f32`, `f16`, and `bf16` arithmetic obeys strict IEEE 754-2019 semantics (round-to-nearest ties-to-even, full subnormal preservation, canonical quiet NaN, signed zero) with **bit-identical results across every compilation target** (`#native`, `#wasm`, `#gpu`, `#mcu`). Arbitrary-precision `int` and exact rational `rat` never overflow or round.
2. **Zero ambient mode flipping:** Zed has **no** global `-ffast-math` flag, no ambient precision-downgrade mode, and no global strict-mode switch; strict IEEE 754 determinism is unconditional. Precision requirements are expressed directly on types and expressions:
   - Refined float domains exclude non-finite values statically: `f64[nonNaN]`, `f64[finite]`, `f32[-1.0..=1.0]`.
   - `@checked` on a float type surfaces non-finite outcomes as explicit failure atoms (`#NaN`, `#overflow`) in union return types.
   - `inexact(false)` and `precision(#ieee)` on parameters statically refuse rounded or approximate inputs (§3).
   - Opt-in approximations (`@approx(...)`), fixed-point integerization (`Fixed(intBits:, fracBits:)`), storage quantization (`Quant(...)`), and GPU `fp64` emulation (`#ozaki2`) are strictly lexical, explicitly written at the expression or type, and tracked by the precision flow lattice.

---

## 2. Exact Rounding, Decimal Places, and Allocation

### 2.1 Integer Casts vs Explicit Rounding

Converting a `rat` or float to `int` via `int(x)` is a **domain proof**: it is accepted **only** when the type checker proves `x` is mathematically an integer (`x == trunc(x)` and finite). Otherwise it is a compile-time error whose repair menu offers the six explicit rounding functions (`round`, `round(..., ties: #away)`, `floor`, `ceil`, `trunc`, `awayFromZero`), plus the runtime guard pattern `r: f64 = trunc(x); if x.isFinite && x == r { int(x) } else { ... }`.

### 2.2 Rounding to a Whole Number (IEEE 754 Ties-to-Even Default)

Every rounding operation in Zed — float casts (`f32(x)`), decimal literal parsing, float arithmetic, and `round(x)` — defaults to **IEEE 754 round-to-nearest, ties to even** (`ties: #even`). Ties-to-even is statistically unbiased over sums and maps directly to single hardware instructions (`CVTSD2SI`, `ROUNDSD`, PTX `cvt.rni`). Passing `ties: #away` selects ties away from zero (`ties:` accepts only compile-time constants `#even` or `#away`).

| `x` | `round(x)` | `round(x, ties: #away)` | `floor(x)` | `ceil(x)` | `trunc(x)` | `awayFromZero(x)` |
|---|---:|---:|---:|---:|---:|---:|
| `0.5` | `0` | `1` | `0` | `1` | `0` | `1` |
| `1.5` | `2` | `2` | `1` | `2` | `1` | `2` |
| `2.5` | `2` | `3` | `2` | `3` | `2` | `3` |
| `-2.5` | `-2` | `-3` | `-3` | `-2` | `-2` | `-3` |
| `2.4` | `2` | `2` | `2` | `3` | `2` | `3` |

On a float carrier whose domain does not exclude NaN or infinities, converting to `int` returns `int | #notFinite`.

### 2.3 Decimal-Place Rounding (`places: k`)

All six rounding functions accept `places: k` (`k: int`) to round to the nearest multiple of $10^{-k}$ under the same tie rule (even on the last kept decimal digit):
- On `rat`: returns an exact `rat` multiple of $10^{-k}$ (`round(0.25r, places: 1) == 0.2r`, `round(1250r, places: -2) == 1200r`).
- On `int`: returns `x` unchanged when $k \ge 0$, or the rounded `int` multiple of $10^{-k}$ when $`k \lt 0`$ (`round(1250, places: -2) == 1200`).
- **On floats: rejected at compile time** because binary floats cannot hold decimal multiples $10^{-k}$ exactly; the diagnostic repair offers `round(rat(x), places: k)`.

| `x` | `round(x, places: 1)` | `round(x, places: 1, ties: #away)` | `floor(x, places: 1)` | `ceil(x, places: 1)` | `trunc(x, places: 1)` | `awayFromZero(x, places: 1)` |
|---|---:|---:|---:|---:|---:|---:|
| `0.25r` | `0.2r` | `0.3r` | `0.2r` | `0.3r` | `0.2r` | `0.3r` |
| `-0.25r` | `-0.2r` | `-0.3r` | `-0.3r` | `-0.2r` | `-0.2r` | `-0.3r` |
| `0.35r` | `0.4r` | `0.4r` | `0.3r` | `0.4r` | `0.3r` | `0.4r` |

### 2.4 Conservative Allocation (`allocate`)

`allocate(total, weights)` splits an `int` `total` into `[int]` matching `weights` (each weight $\ge 0$, not all zero; all-zero weights yield `#invalid`) whose sum is **exactly** `total`, using the **largest-remainder method**: each share starts at $`\lfloor \text{total} \cdot w_i / W \rfloor`$ and remaining units go to the entries with largest fractional remainders (ties broken toward the earlier index; negative totals negate the allocation of `-total`).

`allocate(total, weights, places: k)` splits an exact `rat` `total` into exact multiples of $10^{-k}$ (`allocate(10r, [1, 1, 1], places: 2) == [3.34r, 3.33r, 3.33r]`). If `total` is not itself a multiple of $10^{-k}$, `allocate` returns `#invalid` as a whole (never a list containing `#invalid`).

---

## 3. Precision-Contamination Lattice and `inexact` Flow Facet

To prevent rounded, approximate, or quantized values from silently contaminating exact or strict-IEEE code, Zed tracks numerical provenance through a monotone, non-removable flow facet (`#semantic`, transfer class 2 in [Facets, Physical Units, and Security](./04-facets-units-and-security.md#25-five-transfer-classes)):

```math
\texttt{\#exact} \;<\; \texttt{\#ieee} \;<\; \texttt{\#approx(relErr, absErr)} \;<\; \texttt{\#quantized}
```

The boolean facet `inexact(b)` (`inexact()` short for `inexact(true)`) is a strict view of the bottom edge of this lattice:
- `inexact(false)` is equivalent to `precision(#exact)`.
- `inexact(true)` is equivalent to `precision >= #ieee`.
- Lattice join takes the supremum across numeric operands (combining error bounds when joining two `#approx` states).

### 3.1 Transfer Rules

1. **Rounding steps raise to `#ieee`:** Float `+`, `-`, `*`, `/`, `fma`, `sqrt`, `^`, math library functions, narrowing float casts, float parses from strings, and decimal literals not exactly representable in the target binary float (`0.1f64`) produce `#ieee` unless proved exact below.
2. **Statically proved exact steps (sufficient sound catalog from `zed-domains`):**
   - `+`, `-`, `*` of two integer-valued operands whose result fits within $\pm 2^{53}$ (`f64`), $\pm 2^{24}$ (`f32`), $\pm 2^{11}$ (`f16`), or $\pm 2^{8}$ (`bf16`).
   - `*` and `/` by an exact power of two whose result is normal (non-subnormal, non-overflowing).
   - `a - b` with $b/2 \le a \le 2b$ (Sterbenz's lemma).
   - Unary `-`, `abs`, `copySign`, `min`, `max`, `minNum`, `maxNum`.
   - Widening float casts (`f32`/`f16`/`bf16` → `f64`; `f16`/`bf16` → `f32`).
   - Float casts of integers within the exact significand range above, or exact binary rationals (`f64("0.5")`, `f16(0.25r)`).
3. **Propagation without erasure:** Exact `int`/`rat` operations, `rat(x)`, `round`/`floor`/`ceil`/`trunc`/`awayFromZero`, and `int(x)` on a proved-whole float preserve the join of their numeric operands' precision facts (casting a rounded float to `rat` yields the exact rational of the rounded bit pattern, which still carries `#ieee`). `without inexact(...)` and `without precision(...)` are always rejected.
4. **Non-numeric boundary:** Comparisons (`==`, `<`, …), `is`, and `Utf8String` casts strip precision facts. Unlike `taint`, branch selectors (`if`/`match`) do **not** join their precision into the branch value.
5. **Opt-in steps:** Any `@approx(...)` expression produces `#approx(relErr, absErr)`; any quantized arithmetic or dequantization produces `#quantized`.

### 3.2 Refusals and Warnings

- **Parameter refusal (compile error):** A parameter typed `x: f64 with inexact(false)` refuses `#ieee`, `#approx`, and `#quantized`; `x: f64 with precision(#ieee)` accepts `#exact` and `#ieee` but refuses `#approx` and `#quantized`. Diagnostics trace every rounding, `@approx`, or quantization origin site along the data-flow chain.
- **Unconditional warnings (never halt build):**
  - `==` or `!=` involving any value carrying `inexact()` / `#approx` / `#quantized` (repair menu: tolerance check `abs(a - b) <= tol`, or `int`/`rat` carrier if applicable).
  - Using a float carrying `inexact()` / `#approx` / `#quantized` as a collection/map key (repair: `int` or `rat` key).
  - Exact equality on a rounded `inexact()` expression (`round(x * 100.0) == 3`), because upstream rounding can cross a halfway tie (repair: pre-rounding tolerance check).

---

## 4. Generalized `@approx` and Static Error-Bound Verification

`@approx(relErr: e)` and `@approx(absErr: e)` (with optional `prefer:` and `strategy:` hints that **never weaken** the stated error contract) permit target-specific fast numerical approximations on any pure numeric expression, reduction, or linear-algebra call.

<pre><code><i>// General non-matmul fast approximation (verified &lt;= 1e-4 relative error on [-10.0, 10.0]):</i>
sigmoidApprox(x: <b>f32</b>[-10.0..=10.0]) -&gt; <b>f32</b> = <b><i>@approx</i></b>(relErr: 1e-4) 1.0<b>f32</b>
  / (1.0<b>f32</b> + exp(-x));

<i>// Provably overflow-free auto-integerization to Q-format fixed-point:</i>
biquadStep(x: <b>f32</b>[-1.0..=1.0], a1: <b>f32</b>[-2.0..=2.0], s1: <b>f32</b>[-4.0..=4.0]) -&gt; <b>f32</b> = <b><i>@approx</i></b>(
  absErr: 1e-4,
  prefer: <b>#fixed</b>,
) x - a1 * s1;</code></pre>

### 4.1 Normative Error Contract

1. **Constant positive budget $\ge$ format unit roundoff:** `e` must be a compile-time constant at least the unit roundoff $u$ of the carrier (`2^-24` for `f32`, `2^-53` for `f64`); smaller budgets are rejected at the call site.
2. **Pointwise guarantee:** For every finite input in the expression's static domain (including subnormals), the computed value $v$ satisfies $|v - y| \le e \cdot |y|$ (for `relErr`) or $|v - y| \le e$ (for `absErr`) relative to the exact real value $y$, and matches the strict IEEE result at zeros, infinities, and NaN.
3. **Cross-target variance:** Because different targets choose different compliant sequences (or fall back to correctly rounded execution when no cheaper sequence satisfies `e`), `@approx` is the **sole** numeric form permitted to differ across targets within its proved bound. Results carry `#approx(relErr, absErr)` so they cannot leak into `precision(#ieee)` code.

### 4.2 Non-Matmul Lowering Families

| Operation Family | Lowering Method | Error Range | Primary Targets |
|---|---|---|---|
| `1/x`, `a/b`, `rsqrt`, `sqrt`, `norm` | Hardware estimate (`RSQRTPS`/`VRSQRT14PS`/`FRSQRTE`/PTX `rsqrt.approx`/`rcp.approx`) + $0, 1,$ or $2$ Newton–Raphson / Goldschmidt iterations | $2^{-11} \to 2^{-22} \to 2^{-44}$ | x86 AVX2/AVX-512, ARM NEON/SVE, GPUs |
| `exp`, `exp2`, `log`, `log2`, `sin`, `cos`, `tan`, `atan2`, `pow` | Range reduction (elided when `zed-domains` proves bounded range e.g. $`[-\pi, \pi]`$) + Remez minimax polynomial (Estrin/Horner FMA, deg 1–7) | $10^{-3}$ down to $`\lt 1\text{ ULP}`$ | All SIMD CPUs, Wasm, GPUs |
| Coarse `exp`, `log` | Schraudolph bit-level exponent shift/add (+ optional 16-entry mantissa LUT) | $\sim 3\text{--}4$% (or $\sim 0.3$% with LUT) | CPUs, WebGPU, `#mcu` (coarse budgets only) |
| `#mcu` / `#hdl` transcendentals | Shift-add CORDIC (zero multipliers) or fixed-point `Qm.n` PWL / quadratic LUT | Exact $2^{-n}$ controlled by table + iterations | FPU-less `#mcu`, `#hdl` |
| ML activations (`tanh`, `sigmoid`, `gelu`, `silu`, `erf`, `softmax`, `layernorm`, `rmsnorm`) | Fused rational/PWL (`I-BERT`/`Softermax`, online Flash `softmax`) or **256-entry SIMD LUT** (`PSHUFB`/`VPERMB`/`TBL`, GPU shared memory) for 8-bit inputs | $10^{-4}\text{--}10^{-2}$ (0 grid drift on 8-bit LUT) | AVX-512, NEON/SVE, GPUs, NPUs |
| Constant/bounded integer `div`/`mod` | Barrett / Granlund–Montgomery `mulHi` + shift | **0 error (exact)** | All CPUs, GPUs, MCUs |
| Quantized / low-bit reductions | Wide integer/float accumulation (`i8->i32`, `fp8/bf16->f32`) or **seeded stochastic rounding** (`#stochastic(seed:)`) | Unbiased expectation (eliminates stagnation) | Blackwell/CDNA4 (`cvt.rs`), SIMD CPUs |

### 4.3 Static Symbolic Taylor Error Verification (`zed-verify`)

Rather than trusting unverified algebraic shortcuts, Zed verifies compound `@approx` budgets statically using first-order symbolic Taylor error analysis (`FPTaylor`/`Daisy` methodology) inside `zed-verify` ([Contracts and Proofs §5](./06-contracts-and-proofs.md#5-sealed-proof-kernel-zed-verify)):

1. Model each rounded/approximate step as $`\tilde{\circ}(x, y) = (x \circ y)(1 + \delta_i) + \eta_i`$ with $`|\delta_i| \le \varepsilon_{\text{rel},i}`$ and $`|\eta_i| \le \varepsilon_{\text{abs},i}`$.
2. Differentiate symbolically using `jvp`/`vjp` (§9.3) to obtain first-order noise sensitivities:

   ```math
   |\tilde{f}(\mathbf{x}) - f(\mathbf{x})| \;\le\; \sum_i \left|\frac{\partial f}{\partial \delta_i}(\mathbf{x})\right| \varepsilon_{\text{rel},i} \;+\; \sum_j \left|\frac{\partial f}{\partial \eta_j}(\mathbf{x})\right| \varepsilon_{\text{abs},j} \;+\; R_2(\mathbf{x})
   ```
3. Bound all partial derivatives and second-order remainder $`R_2(\mathbf{x})`$ over the input domain using `zed-domains` (strictly polynomial $O(n \log n)$ fast path over bounded intervals/UTVPI constraints).
4. **Deterministic refusal:** If the proved bound exceeds the user's budget, or if inputs are unbounded or cross a derivative singularity, compilation refuses deterministically with either a concrete worst-case witness point or a structural refusal offering narrowed input domains, a wider error budget, or an explicit `Proof` certificate.

---

## 5. Fixed-Point Arithmetic (`Fixed(intBits:, fracBits:)`) and Auto-Integerization

`Fixed(intBits: m, fracBits: n)` (signed `Qm.n`, scale $2^{-n}$, range $[-2^{m-1}, 2^{m-1} - 2^{-n}]$; or unsigned `UFixed`) is a first-class **exact deterministic numeric carrier**:

<pre><code><b>type</b> AudioSample = Fixed(intBits: 1, fracBits: 15);  <i>// Q1.15 in i16: [-1.0, 1.0 - 2^-15]</i>

<b>type</b> Accum32 = Fixed(intBits: 9, fracBits: 23);  <i>// Q9.23 in i32</i></code></pre>

- **Exact bit-identical semantics:** Every operation is defined on scaled integers with widening intermediate products (`Qm1.n1 * Qm2.n2 -> Q(m1+m2).(n1+n2)`), exact alignment shifts, and unbiased ties-to-even shift rounding `(acc + (1 << (s - 1)) + ((acc >> s) & 1)) >> s`. `Fixed` executes identically in `zed-kernel`, native CPU SIMD, Wasm, GPU, and FPU-less `#mcu`/`#hdl` targets with zero FPU instructions.
- **Static zero-overflow verification:** `zed-domains` derives exact worst-case integer bits $`m_i`$ for every intermediate node. Overflowing a declared fixed-point container is rejected at compile time with a concrete overflow witness.
- **Auto-integerization (`@approx(absErr: e, prefer: #fixed)`):** Given statically bounded float inputs (`zed-domains`) and an explicit absolute error budget, the compiler synthesizes minimum widening integer accumulators (`i16`/`i32`/`i64`), proves zero overflow and worst-case error $\le e$ via `zed-verify`, and lowers directly to pure integer ALU/SIMD instructions.

---

## 6. Explicit Quantization Storage and Compute Descriptors (`Quant`)

For workloads that store and compute directly on quantized tensors (ML weights, KV caches, vector search, codecs, TinyML), `Quant(elem:, scale:)` defines **exact packed memory layout, block scale format, and dequantization semantics** composable with `[T; d...]` and `layout(...)`:

<pre><code><b>type</b> WeightInt8 = Quant(elem: <b>#i8</b>, scale: <b>#perChannel</b>(axis: 0, scaleType: <b>f32</b>));

<b>type</b> WeightInt4 = Quant(
  elem: <b>#i4</b>,
  scale: <b>#group</b>(size: 128, scaleType: <b>f16</b>, zeroPoint: <b>#symmetric</b>),
);

<b>type</b> WeightBitNet = Quant(elem: <b>#t1_58</b>, scale: <b>#perTensor</b>(scaleType: <b>f32</b>));

<b>type</b> WeightBinary = Quant(elem: <b>#i1</b>, scale: <b>#perChannel</b>(axis: 0, scaleType: <b>f16</b>));

<b>type</b> BlockMxFp4 = Quant(elem: <b>#fp4_e2m1</b>, scale: <b>#mx</b>(block: 32, scaleType: <b>#e8m0</b>));

<b>type</b> BlockMxFp6 = Quant(elem: <b>#fp6_e2m3</b>, scale: <b>#mx</b>(block: 32, scaleType: <b>#e8m0</b>));

<b>type</b> BlockMxFp8 = Quant(elem: <b>#fp8_e4m3</b>, scale: <b>#mx</b>(block: 32, scaleType: <b>#e8m0</b>));

<b>type</b> BlockNvFp4 = Quant(
  elem: <b>#fp4_e2m1</b>,
  scale: <b>#nvfp4</b>(block: 16, scaleType: <b>#fp8_e4m3</b>, outer: <b>f32</b>),
);

quantizeWeights(w: [<b>f32</b>; m, n], seed: <b>u64</b>) -&gt; [BlockNvFp4; m, n] = w.quantize(
  to: BlockNvFp4,
  rounding: <b>#stochastic</b>(seed:),
);</code></pre>

### 6.1 Fixed-Width, Sub-Byte, and Ternary Integer Family (`IntWidth`)

Zed unifies the complete fixed-width and sub-byte integer spectrum (`crates/zed-num/src/packed_int.rs`, `IntWidth`) directly with its `int[lo..=hi]` refinement lattice: two's-complement signed `i1..=i128` (`int[-2^{N-1}..=2^{N-1}-1]`), unsigned `u1..=u128` (`int[0..=2^N-1]`), and BitNet balanced ternary `t1_58` (`int[-1..=1]`). Exact packed-bit codecs (`pack_i1_bipolar`, `pack_t1_58_2bit`/`pack_t1_58_base3`, `pack_i4_slice`, `pack_sub_byte_signed`/`unsigned`, `xnor_popcount_dot_i1`, `dot_t1_58_2bit`) and lowering metadata (`IntSimdKind`, `TensorCoreMma`, `IntLoweringMode` in `crates/zed-codegen/src/low_float_emit.rs`) select hardware kernels or bit-exact software fallbacks per target:

| Format | Alphabet | Bits/Elem | Memory vs `f32` | Primary Hardware Kernels (`IntSimdKind` / `TensorCoreMma`) |
|---|---|---:|---:|---|
| `i1` / `u1` (`#i1` bipolar, Binary) | `i1`: $\lbrace -1, 0 \rbrace$ (`#i1` bipolar codec: $`\lbrace -1, +1 \rbrace`$) / `u1`: $\lbrace 0, 1 \rbrace$ | 1.0 | 32× | `XnorPopcnt` / `Bmma1Bit`: `XOR`/`XNOR` + `POPCNT` (`bmma`, AVX-512 `VPOPCNTD`) |
| `t1_58` (`#t1_58`, BitNet ternary) | $\lbrace -1, 0, +1 \rbrace$ | $`\log_2 3 \approx 1.585`$ (packed 1.6 or 2.0) | 16–20× | `TernaryLut`: multiplier-free add/sub or SIMD LUT (`PSHUFB`/`VPERMB`/`TBL`, `T-MAC`) |
| `i2..i7` / `u2..u7` (Sub-byte, e.g. `i2`, `i4`/`u4`, `i7`/`u7`) | $[-2^{N-1}, 2^{N-1}-1]$ or $[0, 2^N-1]$ | $2.0$–$7.0$ (+ scale) | ~5–16× | `NibbleLut` / `ImmaInt4`: `W4A16` register dequant (Marlin/CUTLASS), `PSHUFB`/`TBL`/`LUTI4`, `mma.sync .s4/.u4` |
| `i8` / `u8` (8-bit integer) | $[-128, 127]$ or $[0, 255]$ | 8.0 (+ scale) | 4× | `Int8Dot` / `ImmaInt8`: `dp4a`, `IMMA`/`wgmma`/`tcgen05`, `VPDPBUSD`, AMX-INT8, `SDOT`/`UDOT`, Wasm `i32x4.dot` |
| `i9..i64` / `u9..u64` (e.g. `i12`, `u24`) & `i65..i128` / `u65..u128` | Exact two's-complement range | 9–128 | 0.25–3.5× | `NativeScalar` (register-width scalar & SIMD lanes) / `WidePair128` (128-bit register pairs) |

### 6.2 Complete 15-Format Floating-Point and Microscaling Spectrum (`FloatFormat`)

To avoid ambiguous informal naming (`"bf8"`), Zed names every floating-point carrier explicitly by bit layout (`crates/zed-num/src/low_float/spec.rs`, `FloatFormat`, 15 authoritative formats; `bf8` is permitted solely as a documented surface alias for `f8e5m2`). Each format specifies exact `NanPolicy` (`IeeeExpAllOnes`, `AllOnesPayload`, `NegativeZero0x80`, `ScaleAllOnes0xFF`, `None`), `OverflowMode` (`NonSaturate` vs. OCP MX `Saturate`/`satfinite`), and Universal PE lowering mode (`FloatLoweringMode`: `NativeHardware`, `NarrowestHardwareWithRound`, or `SoftwareExactEmulation` in `crates/zed-codegen/src/low_float_emit.rs`):

| Canonical Format | Sign / Exp / Mant | Storage Bits | Bias | Normal Range / Max Finite | NaN / Inf Policy | Notes |
|---|---|---:|---:|---|---|---|
| `f128` (IEEE binary128) | 1 / 15 / 112 | 128 | 16383 | $\pm 1.19 \times 10^{4932}$ | IEEE Inf & qNaN | High-precision IEEE quad carrier |
| `f64` (IEEE binary64) | 1 / 11 / 52 | 64 | 1023 | $\pm 1.80 \times 10^{308}$ | IEEE Inf & qNaN | Unconditional default float (`zed-num`) |
| `f32` (IEEE binary32) | 1 / 8 / 23 | 32 | 127 | $\pm 3.40 \times 10^{38}$ | IEEE Inf & qNaN | Core single-precision carrier |
| `tf32` (`#tf32`, TensorFloat-32) | 1 / 8 / 10 | 32 (19 active) | 127 | Same as `f32` | IEEE Inf & qNaN (`0x3_fe00`) | Opt-in via `@approx(..., strategy: #tf32)`; never silently enabled on `f32` `matmul` |
| `f16` (IEEE binary16) | 1 / 5 / 10 | 16 | 15 | $\pm 6.55 \times 10^4$ | IEEE Inf & qNaN | Core IEEE carrier (`zed-num::CanonF16`) |
| `bf16` (bfloat16) | 1 / 8 / 7 | 16 | 127 | $\pm 3.39 \times 10^{38}$ | IEEE Inf & qNaN | Core carrier (`zed-num::CanonBf16`); AVX10.2 DAZ/FTZ guarded (§8.3) |
| `f8e4m3` (`#fp8_e4m3`, IEEE binary8) | 1 / 4 / 3 | 8 | 7 | $\pm 240$ | IEEE Inf & qNaN (`0x7c`) | IEEE binary8 E4M3 **with infinities**; distinct from `f8e4m3fn` |
| `f8e4m3fn` (OCP MX / Hopper-Blackwell) | 1 / 4 / 3 | 8 | 7 | $\pm 448$ | No Inf; `0x7f`/`0xff` = NaN | OCP MX v1.0 / NVIDIA E4M3FN (`AllOnesPayload`) |
| `f8e4m3fnuz` (AMD CDNA3) | 1 / 4 / 3 | 8 | 8 | $\pm 240$ | No Inf, no `-0.0`; `0x80` = NaN | AMD CDNA3 (`MI300`) unsigned-zero carrier; never silently aliased to `f8e4m3`/`f8e4m3fn` |
| `f8e5m2` (alias `bf8`, IEEE / OCP MX) | 1 / 5 / 2 | 8 | 15 | $\pm 57344$ | IEEE Inf & qNaN (`0x7e`) | IEEE / OCP MX v1.0 E5M2 (`MXFP8` with $k=32$, `e8m0`) |
| `f8e5m2fnuz` (AMD CDNA3) | 1 / 5 / 2 | 8 | 16 | $\pm 57344$ | No Inf, no `-0.0`; `0x80` = NaN | AMD CDNA3 (`MI300`) unsigned-zero carrier; never silently aliased to `f8e5m2` |
| `f6e2m3` (`MXFP6`) | 1 / 2 / 3 | 6 | 1 | $\pm 7.5$ ($`\times 2^{\pm 127}`$ w/ `e8m0`) | No Inf, no NaN (`None`) | OCP MX v1.0 FP6 ($`k=32`$, `e8m0`, 6.25 eff. bits); packed via `pack_fp6_slice` |
| `f6e3m2` (`MXFP6`) | 1 / 3 / 2 | 6 | 3 | $\pm 28$ ($`\times 2^{\pm 127}`$ w/ `e8m0`) | No Inf, no NaN (`None`) | OCP MX v1.0 FP6 ($`k=32`$, `e8m0`, 6.25 eff. bits); wider exponent than `f6e2m3` |
| `f4e2m1` (`MXFP4` / `NVFP4`) | 1 / 2 / 1 | 4 | 1 | $\pm 6$ (scaled w/ `e8m0` or `f8e4m3fn`+`f32`) | No Inf, no NaN (`None`) | OCP MX v1.0 ($`k=32`$, 4.25 bits) & Blackwell `NVFP4` ($`k=16`$, 4.50 bits); packed via `pack_fp4_slice` |
| `e8m0` (OCP MX block scale) | 0 / 8 / 0 | 8 | 127 | $2^{-127}$ to $2^{127}$ | No Inf; `0xff` = NaN (`ScaleAllOnes0xFF`) | Pure-exponent unsigned shared block-scale carrier for `MXFP4`/`MXFP6`/`MXFP8` |

**Static `storageOnly` carrier guard (normative):** Every quantized carrier in `Quant(...)` is classified statically as either **compute-capable** or **`storageOnly`**. Sub-byte and scale-only carriers (`f4e2m1`, `f6e2m3`, `f6e3m2`, `e8m0`, `i1`, `t1_58`, `i2`..`i7`, `u1`..`u7`) carry `storageOnly = true`: direct scalar/elementwise arithmetic (`+`, `-`, `*`, `/`) on `storageOnly` values is a static compile-time rejection offering explicit dequantization (`f32(x)`, `f16(x)`) or fused quantized `matmul`/dot lowering as repairs — preventing accidental slow scalar emulation or silent precision loss.

**Non-core exotic & legacy formats:** Posits (Unum III), Logarithmic Number Systems (LNS), and non-portable x87 80-bit extended (`f80`, superseded by IEEE `f128` for portable high precision) remain outside the 15 canonical portable `FloatFormat` carriers (available only as library / `#hdl` or legacy FFI types).

**Software emulation fallback and cross-target bit-identity (normative):** When a target lacks native hardware instructions for any of the 15 `FloatFormat` carriers (`f128`, `f16`, `bf16`, `tf32`, `fp8`, `fp6`, `fp4`, `e8m0`) or sub-byte integer widths (`i1..i7`, `u1..u7`, `t1_58`), Universal PE (`TargetSpec`) automatically lowers via `NarrowestHardwareWithRound` or `SoftwareExactEmulation` (`crates/zed-codegen/src/low_float_emit.rs`) with exact IEEE / OCP-MX rounding and mixed-precision accumulator promotion (`f32`/`bf16`), guaranteeing bit-identical results across CPU, Wasm, and GPU targets.

**Deterministic stochastic rounding (normative):** Every stochastic rounding operation (`rounding: #stochastic(seed:)`) **must** accept an explicit deterministic seed (combined deterministically with element keypath coordinates) so bit-exact replay and multicore/GPU determinism remain invariant across runs. Hardware `cvt.rs` instructions (Blackwell/CDNA4) are emitted only when their seeded PRNG contract matches Zed's deterministic stream definition.

---

## 7. Opt-In GPU `fp64` Emulation: Ozaki II (`arXiv:2609.37693`)

On AI-focused GPUs where native `fp64` throughput is severely cut or absent (NVIDIA Blackwell B300 / RTX PRO 6000, AMD CDNA4/RDNA4, Apple Metal, WebGPU), Zed supports opt-in high-precision `fp64` matrix multiplication via **Generalized Ozaki Scheme II** (Chinese Remainder Theorem over low-precision integer/float matrix units, Mazumder–Calotoiu–Hoefler, `arXiv:2609.37693`):

<pre><code><i>// Standard opt-in Ozaki II fp64 emulation:</i>
fastDgemm(a: [<b>f64</b>; m, k], b: [<b>f64</b>; k, n]) -&gt; [<b>f64</b>; m, n] = <b><i>@approx</i></b>(
  relErr: 1e-12,
  strategy: <b>#ozaki2</b>,
) a.matmul(b);

<i>// Bitwise-exact fl(AB) when zed-domains proves row/column dynamic range &lt;= 2^d:</i>
exactDgemm(
  a: [<b>f64</b>[1.0..=65536.0]; m, k],
  b: [<b>f64</b>[1.0..=65536.0]; k, n],
) -&gt; [<b>f64</b>; m, n] = <b><i>@exactEmulate</i></b>(<b>#ozaki2</b>) a.matmul(b);</code></pre>

### 7.1 Algorithm and Optimal GEMM Counts ($`Q`$)

1. Scale rows of $A$ by powers of two $`\mu_i`$ and columns of $B$ by $`\nu_j`$ so entries fit below $2^{53}$ (or $2^{53+d}$ for bounded-span exact mode), truncating to integer matrices $A', B'$ with $`|(A'B')_{ij}| \lt K \cdot 2^{106}`$.
2. Select pairwise-coprime moduli $\mathcal{M}$ with $`\prod_{m \in \mathcal{M}} m \gt 2 K B_A B_B`$ ($`\gt K \cdot 2^{107}`$ for standard `fp64`).
3. Encode residues modulo $m$ into $\ell$-limb bilinear forms over the target hardware alphabet $S$ (schoolbook, Toom–Cook rank 3/5, subset rank 6, or offline-searched checked-in tables) under reduce-then-combine epilogue order up to exactness cap $`K_{\max} = \min(\lfloor \kappa_{\mathrm{rec}} \rfloor, \lfloor \kappa_{\mathrm{acc}} \rfloor)`$. Every checked-in $\ell$-limb bilinear form table MUST carry a `BilinearCert` ([Contracts and Proofs §5](./06-contracts-and-proofs.md#5-sealed-proof-kernel-zed-verify)) independently verified by `zed-verify` before GPU kernel emission.

| Alphabet ($`S`$) | Hardware Accumulator | $Q$ ($`K=2^{12}`$) | $Q$ ($`K=2^{14}`$) | $Q$ ($`K=2^{16}`$) | $Q$ ($`K=2^{18}`$) | Key Property |
|---|---|---:|---:|---:|---:|---|
| **INT8** | INT32 ($`\Lambda = 2^{31}-1`$) | 16 | **16** *(certified min)* | **16** *(certified min)* | 18 | Moduli $\le 239$ give $`K_{\max} = 151{,}647`$; universal exact INT32 accumulator |
| **FP8 E4M3 & FP6 E2M3** | FP32 ($`\Lambda = 2^{24}`$) | 29 | **30** | 35 | 49 | `E4M3` and `E2M3` are identical for all $`K \gt 3236`$ (same 49 integer values in radius 32) |
| **INT4** | INT32 | 49 | 50 | 51 | 52 | Slower than INT8 on Blackwell (`tcgen05` lacks native INT4 MMA) |
| **FP4 E2M1** (unit block scales) | FP32 ($`\Lambda = 2^{24}`$) | 58 | **59** *(certified min)* | 61 | 62 | Up to **83×** native `fp64` speedup on NVIDIA B300 (`sm_103`) at large square $n$ |

### 7.2 Four Mandatory Soundness Rules for Ozaki II in Zed

1. **Skewed-row truncation guard:** Standard 53-bit row scaling loses low-order bits when a row's maximum magnitude $`a_i^{\max}`$ exceeds $(K-2)/2$ times its mean magnitude, which can exceed native `fp64`'s $Ku|A||B|$ error bound. Therefore:
   - Standard Ozaki II is strictly opt-in under `@approx(..., strategy: #ozaki2)` and produces `#approx`.
   - `@exactEmulate(#ozaki2)` requires `zed-domains` to prove row/column dynamic range $\le 2^d$, widening retention to $53 + d$ bits and the CRT modulus product by $2d$ bits (e.g., `E2M1` at $K=2^{14}$ rises from $Q=59$ at $d=0$ to $Q=78$ at $d=16$ and $Q=134$ at $`d=64`$) to guarantee **bitwise-exact `fl(AB)`** (`precision(#ieee)`).
2. **Verified hardware accumulator capability table:** Exact FP4/FP6/FP8 Ozaki II requires full 24-bit integer-exact FP32 accumulation ($`\Lambda = 2^{24}`$). NVIDIA Hopper (`sm_90` `wgmma`) and Ada FP8 units accumulate with only **13–14 fractional bits**, violating CRT exactness. Zed's GPU verifier maintains a verified per-architecture accumulator manifest + calibration check: on unverified or reduced-accumulator SKUs, FP4/FP6/FP8 Ozaki II is **statically blocked**, falling back to verified `INT8` Ozaki II (exact `INT32` accumulation) or native `fp64`.
3. **Small and tall-skinny crossover:** Reduce ($`\Theta(|\mathcal{M}|(MK+KN))`$) and Reconstruct ($`\Theta(|\mathcal{M}|MN)`$) scale quadratically while GEMMs scale cubically; the planner restricts Ozaki II to dimensions exceeding target-calibrated crossover thresholds, using native `fp64` or adaptive mantissa slicing (Ozaki I) for small/tall-skinny shapes.
4. **Iterative refinement for linear solves:** For `solve(a, b)`, opt-in mixed-precision iterative refinement (`fp16`/`bf16`/`fp8` factorization + `fp64` residual correction) is admitted only when backward-stability conditions hold, with `fp64` fallback on ill-conditioned systems.

---

## 8. Normed Division Algebras, Machine Operations, and Tensors

### 8.1 The Four Normed Division Algebras

Over any real numeric carrier `T` (integer domain, `rat`, or float), the prelude defines the four Hurwitz normed division algebras: `T` ($`\mathbb{R}`$), `complex(T)` ($`\mathbb{C}`$), `quat(T)` ($`\mathbb{H}`$), and `oct(T)` ($`\mathbb{O}`$), constructed by Cayley–Dickson doubling:

```math
(a, b) \cdot (c, d) = (a \cdot c - \overline{d} \cdot b,\; d \cdot a + b \cdot \overline{c}), \qquad \overline{(a, b)} = (\overline{a},\; -b)
```
Values are constructed via type application (`complex(1.0, 2.0)`, `quat(0.0, u)` where `u: int[0..<3] -> T`, `oct(0.0, v)` where `v: int[0..<7] -> T`). Mixed operations over the **same** carrier `T` embed upward (`complex(T) * quat(T) -> quat(T)`, `2.0f64 * z -> complex(f64)`); mismatched carriers (`complex(f32) * f64`) are type errors.

| Algebra | `+` Laws | `*` Laws | Extra Laws | `/` Defined? |
|---|---|---|---|---|
| `T` ($`\mathbb{R}`$) | Commutative, associative | Commutative, associative | Field (`rat`/float) | Yes (`rat`/float) |
| `complex(T)` ($`\mathbb{C}`$) | Commutative, associative | Commutative, associative | Field (`rat`/float) | Yes (`rat`/float) |
| `quat(T)` ($`\mathbb{H}`$) | Commutative, associative | Associative (non-commutative) | Skew field (`rat`/float); `>< (*)` reads level `order` | No — write `a * inv(b)` or `inv(b) * a` |
| `oct(T)` ($`\mathbb{O}`$) | Commutative, associative | Neither commutative nor associative | Alternative, power-associative (`x^n`), inverse property; use `foldl`/`foldr` | No — write `a * inv(b)` or `inv(b) * a` |

*(Over float carriers, algebraic laws hold up to IEEE rounding and do not license reassociation without opt-in.)*

**Standard operations:**
- `conj(x)`, `normSq(x)` (exact on `int`/`rat`), `abs(x)` (float), `inv(x) = conj(x) / normSq(x)` (`rat`/float); `conj(x*y) == conj(y)*conj(x)` and `normSq(x*y) == normSq(x)*normSq(y)` hold in all four algebras.
- Real-valued elementary functions (`sqrt`, `exp`, `log`, `pow`, trig) never silently return `complex`; out-of-domain real inputs produce NaN (or `#NaN` on `@checked` floats). Principal-branch complex versions use C99 names: `csqrt`, `cexp`, `clog`, `cpow` (always returning `complex(T)`).
- Exact integer operations: `isqrt(n: int[0..])`, `iroot(k: int[1..], n: int[0..])`, `ilog2(n: int[1..])`, `ilog(b: int[2..], n: int[1..])` (flooring exact results; out-of-domain arguments are static type errors).
- Correctly rounded cancellation/overflow-safe primitives: `log1p(x)`, `expm1(x)`, `hypot(x, y)`.
- **Units on division algebras:** A unit grades the whole algebra value (`complex(f64) with units("V")`); real and imaginary parts cannot carry differing units because $(re^2 - im^2)$ requires $u^2 = w^2 \implies u = w$ in $\mathbb{Q}^n$. `conj`/`re`/`im`/`abs` preserve units, `normSq` squares them, `inv` inverts them.

### 8.2 Kernel Machine Operations (`f64`, `f32`, and `int`)

Every kernel primitive has exact forward interval transfer in `zed-domains`. Unannotated calls are always exact or correctly rounded; approximate hardware instructions are emitted solely under `@approx(...)`.

| Operation | Zed Surface | Semantics & Hardware Lowering (x86-64 / PTX) |
|---|---|---|
| Sqrt, div, FMA | `sqrt(x)`, `a / b`, `fma(a, b, c)` | Correctly rounded (`SQRTSD`, `DIVSD`, `VFMADD*`; PTX `sqrt.rn`, `div.rn`, `fma.rn`) |
| Reciprocal & `rsqrt` | `1 / x`, `rsqrt(x)` (`@approx` for fast) | IEEE `rSqrt` (`rsqrt(±0.0) = ±inf`, `rsqrt(+inf) = 0.0`, `<0 -> NaN`). `@approx`: `RSQRTPS` ($`1.5\cdot 2^{-12}`$), `VRSQRT14PS` ($`2^{-14}`$), `RCPPS`/`VRCP14PS`, PTX `rsqrt.approx`/`rcp.approx` + verified Newton steps |
| Min / Max | `min`, `max` (NaN-propagating); `minNum`, `maxNum` | IEEE 754-2019 `minimumNumber`/`maximumNumber` (`-0.0 < +0.0`, non-NaN wins; `VMINMAXPS` on AVX10.2, `MINPS`+fixup earlier) |
| Sign & decomposition | `copySign(x, y)`, `logB(x)`, `significand(x)`, `scaleB(x, n)` | Exact IEEE ops (`significand` in $`[1, 2)`$); `ANDPS`/`ORPS`/`XORPS`, `VGETEXPPS`, `VGETMANTPS`, `VSCALEFPS` |
| Round to integral float | `roundIntegral(x, mode)` | Constant `mode` in `#nearestEven \| #nearestAway \| #down \| #up \| #toZero` (`-0.0` preserved; `ROUNDPS`/`VRNDSCALEPS`, PTX `cvt.r{n,z,m,p}i`) |
| Integer bit & arithmetic ops | `bitAnd`, `bitOr`, `bitXor`, `bitNot`, `shl`, `shr`, `popcount`, `clz`, `ctz`, `rotl`, `rotr`, `bswap`, `bitreverse` (`zed/prelude/core.zed` `@intrinsic("bit.*")`); extended `mulHi(a, b, width: w)`, `pdep`, `pext`, `funnelShl`, `funnelShr` | Exact on bounded `int` domains; lowers to `POPCNT`, `LZCNT`/`TZCNT`, `ROL`/`ROR`, `BSWAP`, `MULX`/`PMULHUW`, `PDEP`/`PEXT`, `SHLD`/`SHRD` (with pure-Zed fallback where absent) |
| Domain-recognized integer idioms | `clamp(a+b, lo, hi)`, `(a+b) div 2`, `abs(a-b) >< (+)`, 4-byte `i8`/`u8` dot into `i32` | Recognized from exact `int` domains → `PADDSB`/`add.sat`, `PAVGB`, `PSADBW`, `VPDPBUSD`/`dp4a` |
| Division strength reduction & `FastDiv` | `a div d`, `a mod d` (`d: int[1..]`) | Constant `d` lowers to compile-time multiply-shift; loop-invariant positive runtime `d` hoists a precomputed `FastDiv` `(magic, shift)` descriptor outside the loop with exact quotient/remainder identity proof (`O(1)` multiply-shift per iteration instead of hardware `idiv`) |

### 8.3 `f16` and `bf16` Bit-Identity and DAZ/FTZ Guard

Every `f16` and `bf16` operation must produce exact IEEE bit-identity **including subnormals**:
- **DAZ/FTZ guard (normative):** Hardware instructions that flush subnormals (x86 AVX10.2 `VADDBF16`/`VSUBBF16`/`VMULBF16`/`VDIVBF16`/`VSQRTBF16`/`VFMADD*BF16`/`VCVTNEPS2BF16`, PTX `.ftz` forms) may be emitted **only** when `zed-domains` statically proves no operand or result can be subnormal.
- **Universal exact fallback:** Widen operands losslessly to `f32`, compute in `f32`, and round **once** to `f16`/`bf16` (exact single rounding for `+`, `-`, `*`, `/`, `sqrt`; `fma` computes exact $a \cdot b + c$ rounded once to avoid double rounding). Exact ties-to-even `f32`→`bf16` rounding adds `0x7FFF + ((bits >> 16) & 1)` to non-NaN `f32` bits and keeps the top 16 bits, canonicalizing NaN first. Unspecified hardware NaNs (e.g., PTX half-precision) are canonicalized.

### 8.4 Tensors, Shapes, Level Units, and `layout`

**The Tensor Rule (normative):** A vector is a 1-level tensor (`int[0..<n] -> T`), a matrix is a 2-level tensor (`r -> c -> T`), and every linear-algebra operation defined on vectors or matrices generalizes uniformly to arbitrary $k$-level tensors `[T; d1, ..., dk]` (sugar for `int[0..<d1] -> ... -> int[0..<dk] -> T`, where each `di` is an `int[0..]` expression, `_`, or a size variable; `name: d` attaches a level name).

<pre><code><b>type</b> Rgb   = [<b>f32</b>; 3];
<b>type</b> Batch = [<b>f32</b>; n: _, h: 224, w: 224, c: 3] <b>with</b> layout(n, h, w, c);

matmul(a: (r1 -&gt; ... -&gt; rp -&gt; c -&gt; T), b: (c -&gt; k1 -&gt; ... -&gt; kq -&gt; T))
  -&gt; (r1 -&gt; ... -&gt; rp -&gt; k1 -&gt; ... -&gt; kq -&gt; T);
<i>// Conjugates first arg; Frobenius inner product for k &gt;= 2.</i>
dot(u: [T; d1, ..., dk], v: [T; d1, ..., dk]) -&gt; T;
norm(u: [T; d1, ..., dk]) -&gt; T;                                  <i>// sqrt(re(dot(u, u)))</i>
cross(u: [T; 3], v: [T; 3]) -&gt; [T; 3];               <i>// (quat(0, u) * quat(0, v)).im</i>
cross(u: [T; 7], v: [T; 7]) -&gt; [T; 7];               <i>// (oct(0, u) * oct(0, v)).im</i></code></pre>

- **Exact dimension matching:** Exact morphism domains are invariant under subtyping, so `matmul` dimension mismatches are static type errors (never silent inner joins). Affine sizes (`n + m`) are decided by `zed-domains`; nonlinear sizes (`n * m`) generate proof obligations.
- **Entrywise vs product operators:** `+`, `-`, unary `-` are entrywise on matching domains; `s * v`, `v * s`, and `v / s` scale by a scalar (`s * v != v * s` on `quat`/`oct`). Binary `*` between two tensors is a type error (write `(u, v) into (i -> u[i] * v[i])` for Hadamard product, `matmul`, `dot`, or `cross`).
- **`cross`, `solve`, `inv`:** By Hurwitz's theorem, `cross` exists strictly in dimensions 3 and 7. `solve(a, b)` and `inv(a)` exist over `rat`, floats, `complex`, and `quat` (never `oct`), generalize to $2m$-level tensors pairing output-group tuples against input-group tuples, and return `#singular` on singular operators.
- **Units on tensor levels:** A compile-time-finite level may attach per-key units (`(i: int[0..<2] with units(["m", "m/s"])) -> f64`); each entry's unit is the product of its leaf unit and all its level-key units. `matmul` requires every contracted index $j$ to yield an identical product unit. When a multi-axis tensor's entry units do not factor as $U(r)\cdot V(c)$, combine the axes into a single tuple-keyed level `(p: (Body, Qty) with units(["m", "m/s", "kg", "kg m/s"])) -> f64`. The inverse of a matrix with units $R(r)\cdot C(c)$ has type `c -> r -> T` and units $C(c)^{-1}\cdot R(r)^{-1}$.
- **Hierarchical `layout(...)` `#hint` facet and GF(2) swizzle algebra:** Flat axis permutations (`layout(r, c)` row-major, `layout(c, r)` column-major, `layout(n, h, w, c)` NHWC, `layout(n, c, h, w)` NCHW) generalize cleanly to **hierarchical mixed static/dynamic `(Shape, Stride)` layout descriptors** optionally composed with bank-conflict-free GF(2) bit-swizzles (`swizzle(bits, base, shift)`):
  - **Algebraic layout combinators:** `coalesce` (flattening contiguous modes), `compose` (layout composition), `zippedDivide` (separating tile and residual modes), `blockedProduct` (hierarchical blocking), `tile` (partitioning into sub-tiles), `distribute` (mapping tile coordinates across parallel lanes/workgroups), and static predicate `isAffine` (`false` whenever a non-diagonal XOR swizzle is present).
  - **Witness-certified bijectivity and strict semantic invariance:** Every non-trivial layout transformation is verified via Witness Catalog Entries 2, 7, 8, or 10 ([Collections and Remapping §3.2](../03-core-calculus-and-semantics/03-collections-and-remapping.md#fixed-spec-versioned-injectivity-witness-catalog)). Because `layout(...)` is strictly a `#hint` facet, physical tiling, striding, or swizzling **never alters logical keypaths, indexing, `==`, or wire serialization**; remapping/transposing axes (`a as (r -> c -> x) into (c -> r -> x)`) updates layout metadata with zero data copy, and FFI/port declarations enforce explicit wire layouts regardless of `layout(...)`.
- **Certified fast bilinear lowering:** Checked-in finite bilinear reduction schemes carrying `BilinearCert` witnesses (Gauss 3-multiply `complex`, de Groote 8-multiply `quat`, Karatsuba/Toom–Cook below NTT crossover, and Strassen–Winograd $2 \times 2$ recursion above checked-in `@equivalent` crossovers) fire automatically **only** on exact rings (`int`, `rat`, modular integers) where addition and multiplication are exact. On IEEE float carriers (`f64`/`f32`/`f16`/`bf16`), fast bilinear rewrites are strictly forbidden by default (preserving bit-exact IEEE semantics) and admitted **only** under explicit `@approx(...)` with both a `BilinearCert` and a verified `FPTaylor` error-bound proof. Border-rank ($`\varepsilon \to 0`$) degenerations and online tensor-rank search are never admitted.

---

## 9. Symbolic Algebra and Automatic Differentiation over `::zir`

A symbolic formula is the hash-consed ZIR graph of a lambda (`((x: rat) -> (x + 1r)^2)::zir`), whose parameters are its symbolic variables and whose captured locals are free variables. Calls to declared functions remain references inspectable via `::zir`, so symbolic passes traverse helper definitions transparently. `(() -> f(3))::residual` reads the partially evaluated graph (subject to the `#hint` staging ceiling — runtime values may depend on `::zir`, never on `::residual`). All CAS and AD functions are ordinary Zed functions over `Zir`; `compile` turns resulting graphs back into executable functions.

<pre><code>p = ((x: <b>rat</b>) -&gt; (x + 1r)^2)::zir;

e = expand(p);  <i>// (x: rat) -&gt; x^2 + 2r * x + 1r</i>

d = derivative(p);  <i>// (x: rat) -&gt; 2r * x + 2r</i>

i = integral(p);  <i>// (x: rat, c: rat) -&gt; x^3 / 3r + x^2 + x + c</i></code></pre>

### 9.1 Four Normative Soundness Rules for Symbolic Algebra

1. **Proof-checked rewrites:** Every rewrite step cites a proved law, algebraic catalog rule, or `@decides` normalizer checked by `zed-verify` (`expand` reifies into `CommRing`, normalizes, and emits a proof-carrying graph; `derivative` proves each sum/product/chain/power step).
2. **Binder domains are assumptions:** `((x: int, y: int[1..]) -> (x * y) div y)::zir` simplifies to `x`; with `y: int` it refuses because `y == 0` is in scope.
3. **Real algebra on floats requires explicit opt-in:** Real-number axioms do not hold for IEEE floats. Rewriting a float graph by real laws requires passing `laws: #reals` (`simplify(p, laws: #reals)`), recording the semantic change on the result type.
4. **Positional canonical addressing:** Binder names are hints; symbolic operations address parameters by position (defaulting to parameter 0) and print polynomial normal forms in graded lexicographic order by binder position.

### 9.2 Symbolic Integration and Boolean / Bit-Word Formulas

- **`integral(p)`:** Accepts a single-parameter lambda `x: T` (multi-parameter lambdas are rejected; other symbols enter as captured locals) and returns `(x: T, c: U) -> F(x) + c` (constant hint `c`, or `c'` if `c` is taken; `U` carries `p`'s units times `x`'s units), carrying a `zed-verify` proof that `derivative(F)` normalizes to `p` and shares `p`'s domain of definition. Over float carriers, `F` is the exact real antiderivative evaluated in the carrier (rule 3 does not apply). When no closed-form antiderivative is found, returns `#noClosedForm(why: r)` (a compile error on static `::zir` graphs) with one of three reasons:
  - `#notInCarrier` (antiderivative leaves `T`, e.g., `x -> x^2 / 2` over `int`, `1/x -> log(x)` over `rat`);
  - `#notElementary` (Risch decision procedure proved no elementary antiderivative, e.g., `exp(x^2)`, carrying its proof);
  - `#outsideFragment(at: t)` (subtree `t` lies outside the implemented polynomial / rational / exp-log Risch fragment, e.g., algebraic `sqrt` or trig).
- **Boolean and bit-word formulas:** `nnf(p)` (linear-time De Morgan), `anf(p)` (`BoolRing` `@decides` normal form), `dnf(p)`, `cnf(p)`, `minimize(p)` (Espresso expand/reduce/irredundant), `collect(p)` (greedy common-literal factoring; distinct from irreducible polynomial `factor(p)`), `sat(p)`, `valid(p)`, `equivalent(p, q)` (with counterexample bindings), `modelCount(p)`, and `models(p)`. All extend identically to fixed-width bit words (`bitAnd`/`bitOr`/`bitXor`/`bitNot`).
  - *Soundness:* Binder domains act as care sets; rewrites never swap operands that can yield failure atoms (`a && b` short-circuits, so commutativity requires failure-free operands; De Morgan preserves order and always applies).
  - *Anti-blowup structural refusal:* If `dnf`/`cnf`/`anf` predicts an output exceeding the deterministic cost-model bound `W`, the call is **refused structurally** with that prediction rather than running until OOM/timeout.

### 9.3 Automatic Differentiation (`jvp`, `vjp`, `gradient`, `hvp`)

Four kernel-supported transformations differentiate arbitrary pure `::zir` functions `f: X -> Y` (including arrays, structs, tuples, helper calls, recursion, and `gen` loops) over differentiable leaf carriers `f32`, `f64`, `rat`, and `complex` (non-differentiable values like indices/counts pass through undifferentiated; unsupported carriers or port reads are rejected at compile time):

| Function | Signature of Returned Graph | Mode & Semantics |
|---|---|---|
| `jvp(p)` | `(x: X, v: X) -> (Y, Y)` | Forward mode: returns `(f(x), df(x)·v)`; pairs `gen` loop state with its tangent |
| `vjp(p)` | `(x: X, u: Y) -> (Y, X)` | Reverse mode: `jvp` → unzip (partial evaluation separating primal saved values from linear part) → transpose linear part; reverses `gen` loops using linear tape when memory fits plan `@limits`, else **binomial checkpointing (Revolve)** reported in `f::cost` |
| `gradient(p)` | `(x: X) -> X` (scalar `Y`) | `vjp` specialized at unit cotangent `u = 1` |
| `hvp(p)` | `(x: X, v: X) -> X` (scalar `Y`) | `jvp(gradient(p))` (forward-over-reverse Hessian–vector product in $O(\text{work}(f))$ time without forming the Hessian) |

<pre><code>loss = ((w: [<b>f64</b>]) -&gt; w.map(x -&gt; x * x) &gt;&lt; (+))::zir;

g = gradient(loss);  <i>// (w: [f64]) -&gt; w.map(x -&gt; x + x)</i>

h = hvp(loss);  <i>// (w: [f64], v: [f64]) -&gt; v.map(y -&gt; y + y)</i></code></pre>

**Non-differentiable kinks and ties (normative):** Comparisons and piecewise operations (`abs`, `min`, `max`, `floor`, integer casts) differentiate along the taken branch on every open neighborhood where that branch is invariant. Exactly at a kink or tie of differentiated values, the derivative returns `#notDifferentiable(at: site)` rather than silently picking an arbitrary one-sided subgradient.

**Pure-Zed flagship ML reference libraries (`zed/lib/ml/`):** End-to-end pure, deterministic (`PortCaps = []`) reference libraries exercise Zed's tensor, quantization, autograd, and functional-transform semantics in `zed/lib/ml/llama/` (GGUF parsing, quantized weights, transformer inference, sampling), `zed/lib/ml/torch/` (tensors, reverse-mode autograd, neural layers, optimizers; `cprefix = "zedtorch"`), and `zed/lib/ml/jax/` (`vmap`, `scan`, `grad`, `value_and_grad`, RK4 ODE integrators, batched linear algebra; `cprefix = "zedjax"`).

### 9.4 Unified Functorial Dimensional-Unit Propagation

Because physical units form a multiplicative abelian group over the SI base dimensions — with affine point scales such as `degC` stripping to their linear difference scale $\Delta(\mathrm{degC}) = \mathrm{K}$ under differentiation (and in the axis unit $`\Delta(U_0)`$ of `integral`), `integral` of a point-unit output $`U_y`$ failing closed (`E_AD_UNIT_MISMATCH`, offering `.to(...)`) because the sum $`\sum y_i \, \Delta t_i`$ is a product involving a point unit ([Facets, Units, and Security §4.10](./04-facets-units-and-security-part2.md#410-affine-point-units) rule 3), and logarithmic scales such as `log10(W)` failing closed (`E_AD_UNIT_MISMATCH`) — every algebraic and calculus operator propagates units functorially from primal parameter units $`(U_0, \dots, U_{m-1})`$ and primal output unit $`U_y`$:

| Operator | Derived Signature & Unit Law | Physical Example |
|---|---|---|
| `simplify`, `expand`, `collect` | $`(U_0, \dots) \to U_y`$ (unit-preserving) | `(x + 0 m) * 1` preserves `m` |
| `derivative` / `diff` (axis $`k`$) | $`(U_0, \dots) \to \Delta(U_y) \cdot \Delta(U_k)^{-1}`$ | $d(\text{m})/d(\text{s}) \mapsto \text{m/s}$; 2nd deriv $\mapsto \text{m/s}^2$; $d(\text{degC})/d(\text{s}) \mapsto \text{K/s}$ |
| `integral` | $`(U_0,\, c:\,\Delta(U_y) \cdot \Delta(U_0)) \to \Delta(U_y) \cdot \Delta(U_0)`$ | $\int (\text{m/s})\,d\text{s} \mapsto \text{m}$ (constrains $`c : \text{m}`$) |
| `gradient` / `grad` | $`(U_0, \dots) \to (\Delta(U_y) \cdot \Delta(U_0)^{-1}, \dots, \Delta(U_y) \cdot \Delta(U_{m-1})^{-1})`$ | $\nabla E(x:\text{m}, t:\text{s}) \mapsto (\text{N}, \text{W})$ (heterogeneous per-axis tuple) |
| `jvp` | $`(U_0, \dots, \Delta(U_0), \dots) \to (U_y, \Delta(U_y))`$ | Primal in $\text{m}$, tangent $df(x)\cdot v$ in $\text{m}$ |
| `vjp` | $`(U_0, \dots, u: U_u) \to (U_y, U_u \cdot \Delta(U_y) \cdot \Delta(U_0)^{-1}, \dots)`$ | Chain-rule cancellation $`(U_L/U_y)\cdot(U_y/U_i) = U_L/U_i`$ |
| `hvp` | $`(U_0, \dots, \Delta(U_0), \dots) \to (\Delta(U_y) \cdot \Delta(U_0)^{-1}, \dots)`$ | Same heterogeneous per-axis unit tuple as `gradient` |

Derived callables preserve lossless input rescaling (e.g., calling `vel(3000.0 with units("ms"))` rescales `ms` to `s` before evaluation), runtime `::units` queries, `.to(...)` conversions, and higher-order chains (`pos -> derivative -> vel -> derivative -> acc`, `integral(vel) -> pos`).

---

## 10. Hardware Target Matrix and Conceptual Stratum Mapping

| Target Family | Native Low-Precision / Quantized Hardware | Critical Hardware Constraints | Priority Zed Lowerings |
|---|---|---|---|
| **NVIDIA Hopper (`sm_90`)** | `fp8`, `fp16`, `bf16`, `TF32`, `INT8`, `fp64` TC | `wgmma` FP8 accumulates only 13–14 frac bits (**blocks FP8 Ozaki II**) | `INT8` Ozaki II ($`Q=16`$), `W8A8`/`W4A16`, PTX `.approx` |
| **NVIDIA Blackwell (`sm_100`/`103`/`120`)** | `NVFP4`, `MXFP4`/`6`/`8`, `fp8`/`16`/`bf16`, `INT8`, `cvt.rs` SR | No native `tcgen05` INT4 MMA; verify $\Lambda=2^{24}$ per SKU | `E2M1`/`E4M3`/`E2M3` Ozaki II (up to 83× on B300), `NVFP4`/`MXFP*`, seeded `cvt.rs` |
| **AMD CDNA3/CDNA4/RDNA4** | CDNA4 adds `MXFP4`/`6`/`8` + SR; CDNA3 has strong `fp64` | MI355X INT4 runs at INT8 rate | `MXFP4`/`6`/`8` on CDNA4; Ozaki II on CDNA4/RDNA4 |
| **x86-64 (AVX2/AVX-512/AVX10.2/AMX)** | `VPDPBUSD`, `VDPBF16PS`, `VADDPH`, AMX, `PSHUFB`/`VPERMB` | AVX10.2 `bf16` is DAZ/FTZ (requires `zed-domains` non-subnormal proof) | `i8` VNNI/AMX, `PSHUFB`/`VPERMB` LUTs (`t1_58`/`i4`/`i8`), Estrin–Horner SIMD poly, `Fixed` SIMD |
| **ARM64 (NEON/SVE/SME2) & Apple Silicon** | `SDOT`/`SMMLA`/`BFMMLA`, `TBL`/`LUTI2`/`LUTI4`, Metal `fp16`/`bf16`/`i8` | **Apple Metal GPU has zero native `fp64`** | `SDOT`/`SME` `i8`, `TBL`/`LUTI4` (`t1_58`/`i4`), `Fixed` DSP; Ozaki II `INT8` for Metal `fp64` |
| **WebGPU & Wasm SIMD128** | Wasm `i32x4.dot`/`i8x16.swizzle`; WebGPU `f32`/`f16`/`i32` | **WebGPU has zero `f64`** | Wasm `swizzle` LUTs (`i4`/`t1_58`), browser `Fixed` & `f16` |
| **Microcontrollers & FPGAs (`#mcu`, `#hdl`)** | Integer ALU/DSP (`SMLAD`/`QADD`), rarely `f64` FPU | Soft-float `f64` exceeds cycle/flash budgets; silent fixed overflow unsafe | `zed-domains`-verified `Fixed(m, n)` auto-integerization, CORDIC, PWL LUTs |

| Conceptual Stratum | Numerical Capabilities Delivered | Primary Workspace Crates |
|---|---|---|
| **Core Numerics & Arithmetic** | Exact `Int`, `Rat`, `CanonF64`/`F32`/`F16`/`Bf16`, IEEE ties-to-even rounding, `places:`, `allocate` | `zed-num`, `zed-domains`, `zed-kernel` |
| **Opt-In Precision, Algebras & AD** | Precision lattice (`inexact` / `#exact`..`#quantized`), generalized `@approx`, `Fixed(m, n)`, `Quant(...)`, seeded `#stochastic`, division algebras & tensors, symbolic CAS & `jvp`/`vjp`/`hvp`, `FPTaylor` verification in `zed-verify` | `zed-types`, `zed-check`, `zed-zir`, `zed-verify` |
| **CPU SIMD & Quantized Lowering** | CPU SIMD lowering for `i1`/`t1_58`/`i2`/`i4`/`i8` LUTs & dot products, `Fixed` SIMD, vectorized Remez minimax & activation LUTs | `zed-opt`, `zed-codegen` |
| **Multi-Target & Accelerator Lowering** | Wasm SIMD128 & FPU-less `#mcu`/`#hdl` CORDIC/`Fixed`; GPU/MLIR `MXFP*`/`NVFP4`, seeded `cvt.rs`, and capability-verified Ozaki II `fp64` emulation | `zed-codegen`, `zed-verify` |
