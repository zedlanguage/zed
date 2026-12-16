# Fuzzing & Concolic Testing in Zed

Zed approaches fuzzing, property testing, and constraint solving from the same foundational premise as the rest of the language: **pure, acyclic dataflow with explicit capabilities (`PortCaps = []`)**. Because fuzz harnesses, taint trackers, mutators, corpus schedulers, shrinkers, and even the SMT solver itself are ordinary pure Zed values with zero ambient randomness or hidden global state, every fuzz campaign is **100% deterministic and bit-for-bit reproducible** across `--interp`, `--opt off`, `--opt release`, stripped `< 1 MB` native AOT binaries, and `wasm32-wasip1`.

Zed provides **two complementary layers** with zero external solver dependencies (no Z3, no C++ FFI, no LibFuzzer runtime):

1. **Built-in Compiler Adversarial Testing (`zedc test`)** — zero-boilerplate property trials (`--trials` / `--seed`), boundary-value probing (`--distrust`), mutation testing (`--mutate`), bounded exhaustive multi-fault exploration (`--fault-all`), and 6 hostile-environment profiles (`--hostile`).
2. **Pure-Zed Concolic Fuzzing & SMT Libraries (`libzed.fuzz_smt` + `libzed.smt`)** — dynamic byte-taint format inference, generational algebraic/bitvector concolic branch negation, schema-coherent mutation with automatic CRC32/Adler-32/XOR-sum/length recomputation, AFL-style edge-coverage frontier scheduling, `ddmin` / schema-aware 1-minimal shrinking, and a clean-room pure-Zed CDCL SAT + `QF_BV` / `QF_LIA` / `QF_IDL` / `QF_ABV` SMT solver with independently checked LRAT and Farkas proofs.

- **Standard Library (`libzed.fuzz_smt` & `libzed.smt`):** [`ZedPL/libzed`](https://github.com/ZedPL/libzed)
- **Companion Wiki Guides:** [Home](Home) · [Zed Features](Zed-Features) · [Partial Evaluation](Partial-Evaluation) · [Bootstrapping](Bootstrapping)

---

## 1. Quick Start

### 1.1 Built-In Adversarial Testing with `zedc test`

Every `.zed` file with inline `test { ... }` blocks can be stress-tested directly from `zedc test` without adding any external harness:

```bash
# Run deterministic property trials with an explicit replay seed
zedc test --dot-assign --seed 42 --trials 500 path/to/module.zed

# Probe checked scalar functions with deterministic boundary values
zedc test --dot-assign --distrust path/to/module.zed

# Run boundary mutation testing with a deterministic mutant budget
zedc test --dot-assign --mutate --max-mutants 128 path/to/module.zed

# Explore bounded exhaustive multi-fault site combinations across ZIR
zedc test --dot-assign --fault-all --fault-budget 64 path/to/module.zed

# Run all 6 adversarial hostile-environment profiles
zedc test --dot-assign --hostile path/to/module.zed

# Combine correctness testing with hardware-PMU 1x -> 8x scaling checks
ZED_BENCH_REQUIRE_PMU=1 zedc test --dot-assign --bench --require-pmu path/to/module.zed
```

### 1.2 Running the Bundled `libzed.fuzz_smt` & `libzed.smt` Suites

Clone [`ZedPL/libzed`](https://github.com/ZedPL/libzed) and run the end-to-end fuzzer tests, pure-Zed SMT solver tests, 4-way differential parity driver, purity audit, and hardware-PMU scaling suite:

```bash
git clone https://github.com/ZedPL/libzed.git
cd libzed

# 1. Run end-to-end taint, concolic, schema-mutator, and ddmin tests (5/5 pass)
zedc test --dot-assign src/fuzz_smt/fuzz_test.zed

# 2. Run pure-Zed CDCL SAT + QF_BV/QF_LIA/QF_IDL/QF_ABV solver tests (13/13 pass)
zedc test --dot-assign src/smt/smt_sat_test.zed
zedc test --dot-assign src/smt/smt_theories_test.zed

# 3. Verify 0 external ports reachable (strictly pure PortCaps = [])
zedc ports src/fuzz_smt/fuzz_test.zed
zedc ports src/smt/core.zed

# 4. Verify 4-way differential parity (prints identical digest `3111`)
zedc run --interp --dot-assign src/fuzz_smt/parity_driver.zed
zedc run --opt release --dot-assign src/fuzz_smt/parity_driver.zed
zedc build --opt release --dot-assign -o /tmp/fuzz_parity src/fuzz_smt/parity_driver.zed
strip /tmp/fuzz_parity && /tmp/fuzz_parity

# 5. Enforce hardware-PMU 1x -> 8x scaling (O(n) taint/mutate/solve + O(1) 0 B bucket)
ZED_BENCH_REQUIRE_PMU=1 zedc bench --dot-assign --require-pmu src/fuzz_smt/bench_pmu.zed
```

---

## 2. Architecture of `libzed.fuzz_smt` & `libzed.smt`

Blind byte-flipping fuzzers stall at **0% penetration** on structured binary protocols: flipping a single payload byte breaks the header length or trailing IEEE CRC32 checksum, so the parser rejects the packet before ever reaching inner logic. `libzed.fuzz_smt` breaks through outer framing, length, offset, and checksum barriers in four composable pure-Zed stages — backed by `libzed.smt` for general SAT and SMT solving:

| Module (`ZedPL/libzed`) | Role | Core Types & Entry Points | Complexity / Certification |
| --- | --- | --- | --- |
| `src/fuzz_smt/taint_infer.zed` | Dynamic byte-taint tracking & format inference | `TaintSpan`, `TaintedVal`, `TraceEvent`, `InferredField`, `infer_fields_from_trace` | $`O(\lvert\text{events}\rvert)`$ deduplicated inference; `PortCaps = []` |
| `src/fuzz_smt/concolic.zed` | Symbolic path guards & generational branch flipping | `GuardOp`, `PathGuard`, `PathTrace`, `SolveResult`, `solve_single_guard`, `concolic_generational_candidates` | 1-step affine, bitmask, & shift inversion; fail-closed UNSAT |
| `src/fuzz_smt/mutator.zed` | Structure-aware mutation & checksum recomputation | `FormatSchema`, `SchemaField`, `MutOp`, `schema_from_inferred`, `recompute_schema_fields`, `mutate_coherent` | 2-pass coherent repair (header/length/offset then CRC32/Adler-32/XOR) |
| `src/fuzz_smt/corpus_shrink.zed` | Edge-coverage frontier corpus & 1-minimal shrinker | `CovMap`, `FuzzCorpus`, `cov_bucket`, `cov_edge_index`, `corpus_submit`, `shrink_ddmin`, `shrink_schema_aware` | $`O(1)`$ `0 B` bucket/edge hash; verified 1-minimal output |
| `src/smt/core.zed` (+ `cdcl/*`, `theories/*`) | Clean-room pure-Zed CDCL SAT & CDCL(T) SMT solver | `smt_solve_sat_certified`, `smt_solve_bv_certified`, `smt_solve_idl_certified`, `smt_solve_lra_certified`, `smt_solve_abv_certified` | Independently verified models, $`O(\lvert C\rvert)`$ LRAT & Farkas UNSAT proofs |

### Why Each Stage Matters

1. **Dynamic Byte-Taint Format Inference (`taint_infer`)**
   Wrap header reads with `taint_read_u8`, `taint_read_u16_le`, and `taint_read_u32_le`. Arithmetic and bitwise combinators (`taint_add`, `taint_sub`, `taint_mul`, `taint_bitand`, `taint_bitor`, `taint_bitxor`, `taint_shl`, `taint_shr`) automatically merge exact byte provenance spans `[start, start + len)`. Recording checks via `taint_cmp_eq`, `taint_record_slice`, `taint_record_index`, `taint_check_crc32`, `taint_check_adler32`, and `taint_check_xorsum` lets `infer_fields_from_trace` automatically classify `#fieldMagic`, `#fieldLength`, `#fieldOffset`, `#fieldCount`, `#fieldTag`, `#fieldCrc32`, `#fieldAdler32`, and `#fieldXorSum`.
2. **Generational Concolic Solving (`concolic`)**
   As a traced run traverses payload checks, it pushes each branch predicate as a `PathGuard` onto a `PathTrace` with its operator (`#opEq`, `#opNe`, `#opLt`, `#opLe`, `#opGt`, `#opGe`, `#opBitMaskEq`, `#opShiftEq`), byte offset, width (`1..=4`), affine parameters (`scale * x + addend <op> rhs`), bitmask/shift amount, and generation depth. `concolic_generational_candidates(buf, trace, min_gen)` negates uncovered guards at `generation >= min_gen` and directly synthesizes concrete mutated byte buffers in one step — returning `solved: false` fail-closed whenever a constraint is unsatisfiable (for example, `2 * x == 5` over integers).
3. **Two-Pass Coherent Mutation (`mutator`)**
   Convert inferred fields into a `FormatSchema` using `schema_from_inferred` (or construct a `FormatSchema` declaratively). All 6 mutation operators — `#mutBitflip`, `#mutBoundaryInt` (`[0, 1, 127, 128, 254, 255]`), `#mutInsertByte`, `#mutDeleteByte`, `#mutSplice`, and `#mutResizePayload` — run `recompute_schema_fields` in two passes:
   - **Pass 1:** restore magic headers, recompute length fields, and clamp relative offsets inside the payload.
   - **Pass 2:** recompute trailing or header IEEE CRC32, Adler-32, and XOR-sum checksums over the updated bytes.
4. **Coverage-Guided Frontier & 1-Minimal Shrinking (`corpus_shrink`)**
   `corpus_submit` tracks AFL-style saturating hit-count buckets (`0, 1, 2, 4, 8, 16, 32, 64, 128`) and admits candidates only when they trigger a novel edge bucket, while `corpus_next_seed` schedules seeds deterministically. Once a bug predicate returns `true`, `shrink_schema_aware` deletes payload bytes while keeping length and checksum fields valid (or `shrink_ddmin` performs generic delta debugging on unstructured byte streams) until every remaining byte is strictly required (**1-minimal**).

---

## 3. End-to-End Walkthrough: Cracking a Checksum-Gated Binary Parser

The complete pure-Zed example below (derived directly from `src/fuzz_smt/fuzz_test.zed` and `src/fuzz_smt/parity_driver.zed`) infers a `"ZPKT"` packet's magic, length, and IEEE CRC32 fields from a single valid seed, cracks an inner affine guard (`2 * payload[0] + 3 == 45`) via concolic negation, repairs the trailing CRC32 automatically, mutates the payload coherently, registers the new coverage frontier, and shrinks the crashing packet down to its exact 13-byte 1-minimal form:

<pre><code><b>import</b> src.codec.crc.{codec_get_u8, crc32_ieee_slice};
<b>import</b> src.core.hash.{prng_new};
<b>import</b> src.fuzz_smt.concolic.{
  PathGuard,
  concolic_generational_candidates,
  trace_new,
  trace_push,
  write_le_bytes,
};
<b>import</b> src.fuzz_smt.corpus_shrink.{
  corpus_new,
  corpus_submit,
  shrink_ddmin,
  shrink_schema_aware,
};
<b>import</b> src.fuzz_smt.mutator.{
  FormatSchema,
  SchemaField,
  mutate_coherent,
  recompute_schema_fields,
  schema_from_inferred,
};
<b>import</b> src.fuzz_smt.taint_infer.{
  infer_fields_from_trace,
  taint_check_crc32,
  taint_cmp_eq,
  taint_read_u16_le,
  taint_read_u32_le,
  taint_record_slice,
};

PKT_MAGIC_BYTES = [90, 80, 75, 84];   <i>// "ZPKT"</i>
PKT_MAGIC_LE = 1414221914;            <i>// 0x544B505A</i>
PKT_HDR_LEN = 8;
PKT_CRC_LEN = 4;

<b>local</b> nonneg(x: <b>int</b>) -&gt; <b>int</b>[0..] = <b>if</b> x &gt;= 0 { x } <b>else</b> { 0 };

<i>// Build a valid packet: 4B magic + 2B length + 2B meta + payload + 4B CRC32.</i>
make_packet(payload: [<b>int</b>]) -&gt; [<b>int</b>] {
  hdr = write_le_bytes([90, 80, 75, 84, 0, 0, 0, 1], 4, 2, payload.len);
  body = <b>loop</b> i {
    <b>initial</b> .out = hdr;
    <b>while</b> i &lt; payload.len;
    b = payload[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
    out' = out.push(b);
  }.out;
  crc = crc32_ieee_slice(body, 0, body.len);
  pad = body.push(0).push(0).push(0).push(0);
  write_le_bytes(pad, body.len, PKT_CRC_LEN, crc)
}

<i>// Target oracle: valid framing + checksum AND inner affine guard 2*b + 3 == 45.</i>
hits_bug(buf: [<b>int</b>]) -&gt; <b>bool</b> {
  <b>if</b> buf.len &lt; PKT_HDR_LEN + 1 + PKT_CRC_LEN { <b>false</b> } <b>else</b> {
    crc_off = nonneg(buf.len - PKT_CRC_LEN);
    magic_ok = taint_read_u32_le(buf, 0).val == PKT_MAGIC_LE;
    len_ok = taint_read_u16_le(buf, 4).val == crc_off - PKT_HDR_LEN;
    crc_ok = taint_read_u32_le(buf, crc_off).val == crc32_ieee_slice(buf, 0, crc_off);
    magic_ok &amp;&amp; len_ok &amp;&amp; crc_ok &amp;&amp; 2 * codec_get_u8(buf, PKT_HDR_LEN) + 3 == 45
  }
}

demo_fuzz_pipeline() -&gt; <b>bool</b> {
  <i>// 1. Infer magic, length, and CRC32 fields from one valid seed trace.</i>
  seed = make_packet([1, 2, 3, 4, 5, 6]);
  crc_off = nonneg(seed.len - PKT_CRC_LEN);
  (_, ev_m) = taint_cmp_eq(taint_read_u32_le(seed, 0), PKT_MAGIC_LE);
  ev_l = taint_record_slice(taint_read_u16_le(seed, 4), PKT_HDR_LEN, crc_off);
  (_, ev_c) = taint_check_crc32(seed, taint_read_u32_le(seed, crc_off), 0, crc_off);
  inferred = infer_fields_from_trace(seed, [ev_m, ev_l, ev_c]);
  base_schema = schema_from_inferred(inferred, PKT_HDR_LEN, PKT_CRC_LEN);
  fixed_fields = <b>loop</b> i {
    <b>initial</b> .fs: [SchemaField] = [];
    <b>while</b> i &lt; base_schema.fields.len;
    fs' = <b>match</b> base_schema.fields[i] {
      <b>#outOfBounds</b> -&gt; fs,
      f -&gt; <b>if</b> f.kind == <b>#sfMagic</b> {
        fs.push(f <b>with</b> { fixed_bytes = PKT_MAGIC_BYTES })
      } <b>else</b> { fs.push(f) },
    };
  }.fs;
  schema = base_schema <b>with</b> { fields = fixed_fields };

  <i>// 2. Flip the uncovered inner guard via concolic negation + CRC32 repair.</i>
  guard = PathGuard(
    branch_id: 1,
    offset: PKT_HDR_LEN,
    width: 1,
    op: <b>#opEq</b>,
    scale: 2,
    addend: 3,
    mask_or_shift: 0,
    rhs: 45,
    taken: <b>false</b>,
    generation: 0,
  );
  cands = concolic_generational_candidates(seed, trace_push(trace_new(), guard), 0);
  solved = <b>match</b> cands[0] {
    <b>#outOfBounds</b> -&gt; seed,
    sr -&gt; <b>if</b> sr.solved { recompute_schema_fields(sr.mutated_buf, schema) } <b>else</b> { seed },
  };

  <i>// 3. Coherently mutate payload size while keeping magic, length, and CRC32 valid.</i>
  (mutated, _) = mutate_coherent(seed, schema, <b>#mutResizePayload</b>, prng_new(42), seed);

  <i>// 4. Track edge coverage and shrink to a 13-byte 1-minimal reproducer.</i>
  (corp, added) = corpus_submit(corpus_new(256), solved, [11, 23, 37], 1);
  minimal = shrink_schema_aware(solved, schema, hits_bug);
  dd_min = shrink_ddmin([9, 7, 9, 42, 9], xs -&gt; xs.len &gt;= 2 &amp;&amp; codec_get_u8(xs, 0) == 7);

  hits_bug(solved)
    &amp;&amp; hits_bug(minimal)
    &amp;&amp; minimal.len == PKT_HDR_LEN + 1 + PKT_CRC_LEN
    &amp;&amp; mutated.len &gt; seed.len
    &amp;&amp; added
    &amp;&amp; corp.entries.len == 1
    &amp;&amp; dd_min.len == 2
} <b>test</b> { demo_fuzz_pipeline() -&gt; <b>true</b> }</code></pre>

In `src/fuzz_smt/fuzz_test.zed`, this exact pipeline runs against a 4-layer nested guard chain (`(b0 & 0x0F) == 0x0A`, `2 * b1 + 3 == 45`, `b2 >> 2 == 13`, `b3 == 0xEE`) protected by magic bytes, a `u16_le` length field, a bounded payload offset, and a trailing IEEE CRC32 checksum: **64 blind random mutations achieve 0% penetration**, whereas `libzed.fuzz_smt` solves all 4 nested guards deterministically in 4 concolic steps and shrinks the crashing packet to the exact 16-byte 1-minimal reproducer.

---

## 4. Pure-Zed SMT Solving (`libzed.smt` — Zero Z3 Dependency)

`libzed.fuzz_smt` does **not** link against Z3, CVC5, or any external C/C++ solver. Single-guard algebraic, bitmask, and shift predicates are inverted directly in `src/fuzz_smt/concolic.zed`, and when your harness needs full SAT or multi-constraint SMT solving, `ZedPL/libzed` ships **`libzed.smt`** (`src/smt/`) — a clean-room, 100% pure-Zed (`PortCaps = []`) CDCL SAT + CDCL(T) SMT solver library with **independent proof and model certification**:

- **CDCL SAT (`src/smt/cdcl/*`):** 2-watched literals, VSIDS priority heap, 1-UIP conflict clause learning, Luby restarts, deterministic fuel budgets (`#budgetExhausted` — never hangs!), and an independent $`O(|C|)`$ LRAT UNSAT proof checker (`verify_lrat_proof`) + model verifier (`verify_sat_model`).
- **Fixed-Width Bitvectors (`QF_BV`, `src/smt/theories/bv_*.zed`):** Word-level constant/interval/known-bits simplification + Tseitin bit-blasting (`smt_solve_bv_certified`), independently checking `#sat` models on the original bitvector AST and `#unsat` verdicts via LRAT proofs.
- **Linear Integer & Difference Logic (`QF_IDL` / `QF_LRA` / `QF_LIA`, `src/smt/theories/lia_*.zed`):** Bellman-Ford difference logic (`smt_solve_idl_certified`), exact rational Simplex (`smt_solve_lra_certified`), Branch-and-Bound integer solver (`lia_solve_int`), and independently verified Farkas UNSAT certificates (`verify_farkas_cert`).
- **Bitvector Arrays (`QF_ABV`, `src/smt/theories/abv.zed`):** Lazy McCarthy read-over-write lemma refinement (`smt_solve_abv_certified`).

Every certified entry point in `src/smt/core.zed` returns `#satVerified(...)`, `#unsatVerified(cert:)`, `#budgetExhausted`, or `#verificationFailed` — guaranteeing that even a hypothetical solver bug can never produce a silent wrong answer:

<pre><code><b>import</b> src.smt.cdcl.types.{lit_neg, lit_pos, sat_config_default};
<b>import</b> src.smt.core.{
  smt_solve_bv_certified,
  smt_solve_idl_certified,
  smt_solve_sat_certified,
};
<b>import</b> src.smt.theories.bv_terms.{bv_arena_new, bv_bin, bv_const, bv_var};
<b>import</b> src.smt.theories.lia_farkas.{DiffConstraint};

demo_smt_certified() -&gt; <b>bool</b> {
  cfg = sat_config_default();

  <i>// 1. Certified CDCL SAT: (x0 \/ x1) /\ (~x0) -&gt; verified model x0=false, x1=true</i>
  sat_ok = <b>match</b> smt_solve_sat_certified(2, [[lit_pos(0), lit_pos(1)], [lit_neg(0)]], cfg) {
    <b>#satVerified</b>(model:) -&gt; model.len == 2,
    _ -&gt; <b>false</b>,
  };

  <i>// 2. Certified QF_BV: find 8-bit x such that (x &amp; 15) == 10</i>
  (a1, x, _) = bv_var(bv_arena_new(), 8);
  (a2, mask) = bv_const(a1, 8, 15);
  (a3, want) = bv_const(a2, 8, 10);
  (a4, masked) = bv_bin(a3, <b>#bvAnd</b>, 8, x, mask);
  (a5, root) = bv_bin(a4, <b>#bvEq</b>, 1, masked, want);
  bv_ok = <b>match</b> smt_solve_bv_certified(a5, root, cfg) {
    <b>#satVerified</b>(model:) -&gt; {
      xv = model[0] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
      bitAnd(xv, 15) == 10
    },
    _ -&gt; <b>false</b>,
  };

  <i>// 3. Certified QF_IDL UNSAT with Farkas certificate: x0 - x1 &lt;= 5 /\ x1 - x0 &lt;= -6</i>
  diffs = [
    DiffConstraint(u: 0, v: 1, bound: 5),
    DiffConstraint(u: 1, v: 0, bound: -6),
  ];
  idl_unsat = <b>match</b> smt_solve_idl_certified(2, diffs) {
    <b>#unsatVerified</b>(cert:) -&gt; cert.weights.len == 2,
    _ -&gt; <b>false</b>,
  };

  sat_ok &amp;&amp; bv_ok &amp;&amp; idl_unsat
} <b>test</b> { demo_smt_certified() -&gt; <b>true</b> }</code></pre>

> **Note:** `zedc`'s static type checker itself intentionally stays $`O(n \log n)`$ polynomial (12 abstract domains + 9-rung proof ladder, zero online NP-complete SMT) so compilation never stalls on solver timeouts. `libzed.smt` and `libzed.fuzz_smt` live in the standard library as explicit, fuel-bounded verification and fuzzing tools you invoke on demand.

---

## 5. Practical Recipes for Fuzzing Your Own Parsers, Codecs & Compilers

### 5.1 Checklist for Writing a High-Signal Zed Fuzz Harness

1. **Keep the harness pure (`PortCaps = []`):** Seed `prng_new(seed)` explicitly so every failure is replayable from a single integer seed or byte array — verify with `zedc ports my_fuzz.zed`.
2. **Start from 1–3 valid seeds + inferred schema:** Run your traced parser once on a valid input, call `infer_fields_from_trace` + `schema_from_inferred`, and attach magic bytes to `#sfMagic` entries so `mutate_coherent` never wastes iterations on bad headers or checksums.
3. **Use differential & round-trip oracles:**
   - **Codec round-trip:** `decode(encode(x)) == x` and `encode(decode(bytes)) == bytes` for lossless `struct ... grammar` codecs.
   - **4-way compiler differential parity:** Execute the same generated program or workload across `zedc run --interp`, `zedc run --opt off`, `zedc run --opt release`, and a stripped `zedc build --opt release` binary — any divergence immediately pinpoints an optimizer or codegen defect.
   - **Bounds & resource guards:** Feed hostile truncated/oversized headers (e.g., crafted 32-byte binary headers claiming huge capacities) to verify fail-closed `#badHeader` / `false` returns with zero OOM or panic.
4. **Always shrink before filing a regression test:** Pass any failing buffer through `shrink_schema_aware(failing_buf, schema, is_bug)` (or `shrink_ddmin(failing_buf, is_bug)` for unstructured inputs) and commit the resulting 1-minimal byte array as an inline `test { ... }` block.
5. **Enforce algorithmic scaling on your parser under fuzzing:** Pair fuzz targets with `bench_*` functions and run `ZED_BENCH_REQUIRE_PMU=1 zedc bench --dot-assign --require-pmu` to catch accidental $`O(n^2)`$ parser slowdowns alongside crashes.

### 5.2 Real Defects Found by Dogfooding `libzed.fuzz_smt`

Running `libzed.fuzz_smt` directly against `zedc` and `libzed` itself has caught real high-severity bugs that hand-written unit tests missed — including a 32-byte crafted arena header OOM DoS in C-FFI graph import (now hardened with strict `cap <= buf.len` and upper-cap guards), a grammar printer choice-alternation mismatch, a secret-width shift check edge case under `@cryptosafe`, and backend edge-case arithmetic differential discrepancies (`i64::MIN div (-1)`, arithmetic right-shift vs. logical right-shift, and signed modulo edge cases). Each bug was shrunk to a minimal deterministic test case and added permanently to the regression suite.
