# Collections and Remapping (Part 2 (§3.8))

> **Previous:** [Part 1 (§3.1–§3.7)](./03-collections-and-remapping.md)

## 3.8 Layered Codecs (`via` and `then`)

**Normative.** Every port carries raw bytes (`p::bytes : Stream(u8)`, keyed by
byte offset in `B` from `0`), and every file, socket, process pipe, stored
collection, or string view transforms bytes into typed values through a
composable stack of **codec layers**.

### Three Codec Classes

Codec layers mirror push-pull invertibility on streams. Three loose decode
failure atoms have fixed prelude payload types:

- `#badEncoding(at: int, layer: Utf8String, why: Utf8String)`
- `#syntaxError(pos: int, expected: [Utf8String], open: [#open(rule: Utf8String, pos: int)])`
- `#parseError(pos: int, expected: [Utf8String], open: [#open(rule: Utf8String, pos: int)], msg: Utf8String)`

`at` and `pos` always count **byte offsets in `B` from the base byte stream**,
propagated across arbitrarily deep stacks so a failure in layer 4 reports the
exact byte offset in the underlying input.

<pre><code><b>type</b> LossyCodec(W, V) = {
  name: <b>Utf8String</b>,
  decode: Stream(W | <b>#badEncoding</b>(..) | <b>#syntaxError</b>(..) | <b>#parseError</b>(..)) -&gt; Stream(
    V | <b>#badEncoding</b>(..) | <b>#syntaxError</b>(..) | <b>#parseError</b>(..),
  ),
  encode: Stream(V) -&gt; Stream(W),
};

interface Codec(W, V) {
  name: <b>Utf8String</b>,
  decode: Stream(W | <b>#badEncoding</b>(..) | <b>#syntaxError</b>(..) | <b>#parseError</b>(..)) -&gt; Stream(
    V | <b>#badEncoding</b>(..) | <b>#syntaxError</b>(..) | <b>#parseError</b>(..),
  ),
  encode: Stream(V) -&gt; Stream(W),
  law roundTrip(vs: Stream(V)) = decode(encode(vs)) == vs,
}

interface CanonicalCodec(W, V) {
  <b>import</b> Codec(W, V),
  law canonical(ws: Stream(W), vs: Stream(V)) = (decode(ws) == vs).implies(
    encode(vs) == ws,
  ),
}</code></pre>

### Robustness Principle for Codecs (Liberal Accept, Strict Canonical Emit)

Every general-purpose Zed `Codec` follows the robustness principle (**be liberal in what you accept on `decode`, and strict and canonical in what you emit on `encode`**), so `decode(encode(v)) == v` holds universally while real-world inputs with benign format relaxations decode cleanly out of the box:

- **JSON / NDJSON (JSON5-resilient decode, strict RFC 8259 emit):** Default `json` / `decode_json` accepts all JSON5 relaxations—single-line `//` and block `/* ... */` comments, trailing commas in objects and arrays, unquoted ECMAScript identifier keys, single-quoted strings, escaped multi-line string continuations, `\xHH`/`\v`/`\0` escapes, hexadecimal integers (`0x...`, `+0x...`, `-0x...`), leading/trailing decimal points (`.5`, `5.`), explicit leading `+` signs, IEEE 754 `Infinity`/`-Infinity`/`NaN`, optional UTF-8 BOM (`U+FEFF`), and additional JSON5 whitespace (`U+00A0`, `U+2028`, `U+2029`, `\v`, `\f`)—while `encode_json` **always** emits strict, canonical RFC 8259 JSON (double-quoted keys and strings, RFC 8259 control escapes, zero comments, zero trailing commas, canonical decimal numbers). Contexts requiring wire-strict input validation (such as RPC/conformance checks) opt into `strict: true` or `CanonicalCodec`.
- **Delimited & Config Text Codecs (CSV, TSV, YAML, TOML, INI):** Accept `\r\n`, `\n`, and lone `\r` line endings, optional leading UTF-8 BOM, optional final newline, and relaxed spacing/comments where unambiguous; always emit canonical `\n`-delimited (or configured RFC 4180 `\r\n`), minimally and properly escaped output.
- **Binary Codecs (BSON, Protobuf, MessagePack, CBOR, Safe Pickle v0–5, NumPy `.npy`, Columnar):** Accept valid non-canonical wire variants permitted by each specification (e.g., non-packed Protobuf repeated scalars and unknown/out-of-order fields, overlong MessagePack/CBOR integer widths and indefinite-length containers, Pickle protocols `0`–`5`, `.npy` v1.0–v3.0 headers and C/Fortran order); always emit the shortest, deterministic canonical encoding (RFC 8949 Section 4.2 preferred CBOR, smallest MessagePack fixint/int, packed ascending Protobuf fields, canonical BSON 1.1, C-contiguous `.npy`).
- **Compression Wrapping & Container Codecs (`gzip`, `bzip2`, `xz`, `tar`, `.tar.gz`/`.tar.bz2`/`.tar.xz`, `zip`, `rar`):** Compression codecs compose cleanly with any inner codec via `.then(...)` (e.g., `gzip().then(tar())`, `bzip2().then(tsv())`, `xz().then(json())`). Decoders liberally accept concatenated multi-member streams, optional header metadata (`FEXTRA`/`FNAME`/`FCOMMENT`/`FHCRC`), GNU/ustar/PAX/V7 tar variants, ZIP data descriptors and ZIP64 fields, stored and compressed entries, and RAR4/RAR5 container headers; encoders always emit deterministic canonical compressed streams and normalized archives. All archive extractors enforce fail-closed anti-zip-bomb size/ratio limits, checksum verification (`#corruptChecksum`), and anti-path-traversal (`..`, absolute paths, NUL bytes -> `#unsafeArchivePath`).
- **Container-Agnostic Virtual Filesystem (VFS) with Zero-Copy Nested Slicing & Perceus Lifecycles:** Standard-library VFS mounts host directories, `.zip`, `.tar`, `.tar.gz`/`.tar.bz2`/`.tar.xz`, `.rar`, single-file compressed wrappers, and in-memory `Bytes` blobs behind one uniform, immutable, parallel-safe read-only `VfsSlice` abstraction:
  1. *Zero-Copy Nested Stored-Blob Slicing:* Uncompressed (stored) entries inside any container—including containers nested inside containers to arbitrary depth (`outer.zip!/inner.zip!/nested.tar!/data.csv`)—produce an $O(1)$ sub-slice `(backing, offset, len)` directly over the parent backing with zero copying and zero decompression.
  2. *Cost-Driven Transient Decompression & Optional Temp-File Spill:* Compressed entries read once stream sequentially in $O(1)$ memory (`AccessHint::SingleSequential`). When predicted reuse or random access makes materialization faster than repeated decompression (`AccessHint::RepeatedReads(k >= 2)`, `AccessHint::RandomAccess`, or `AccessHint::NestedContainer`), entries up to `mem_cache_threshold` transiently decompress into a bounded Perceus-RC in-memory `BytesSlice` cache, while larger reused entries optionally spill (under `TempDirCap`) to a capability-isolated temporary `SpillFileSlice` for random access or nested mounting.
  3. *Perceus Deterministic Resource & FD Lifecycles (No `try-with-resources` / Manual `close()`):* Every open OS file descriptor (`SharedFd`), memory-mapped region, transient cache buffer, and temporary spill file (`SpillFd`) is governed solely by Zed's exact Perceus reference counting. Nested child slices retain a reference to their parent backing so descriptors stay live exactly while reachable and are deterministically closed (and spill files unlinked) the exact moment their RC reaches `0` (`open_fds == 0`, `live_spill_files == 0`, `live_objects() == 0`).
  4. *Cumulative Nested Inflation Budgets:* A shared `NestedInflationAllowance` enforces total inflated bytes, max compression ratio, max nesting depth, and max open fds across arbitrarily nested container mounts, failing closed before memory or disk exhaustion.
- **Fail-Closed Safety Floor:** Liberal decoding **never** weakens memory/anti-OOM limits, nesting-depth caps, buffer bounds checks, UTF-8 validity, cryptographic/protocol authenticity checks, or zero-code-execution safety (e.g., Python Pickle decoders remain strictly data-only and never execute callable opcodes).

### Stack Composition (`then`) and Bidirectional Port Views (`via`)

- **`a.then(b)`:** Composes `a : Codec(A, B)` with `b : Codec(B, C)` into
  `Codec(A, C)` (`decode = ws -> b.decode(a.decode(ws))`,
  `encode = vs -> a.encode(b.encode(vs))`). The stack's class is the **meet**
  of its layers' classes (`CanonicalCodec > Codec > LossyCodec`), proved by
  three-step induction on `roundTrip` and `canonical`.
- **`s.via(c)`:** On an input stream or finite `[W]`, evaluates `c.decode(s)`;
  on an output port push target (`out = p::bytes.via(c); out <- vs;`), encodes
  pushed items through `c.encode`.
- **Count unit of decoded streams:** Keyed from `0` in the count unit of `V`:
  `B` for `u8`/`char8`, `char16` for `char16`, `codepoint` for `char32`, `u`
  for a type declared with `countedIn(u)`, and dimensionless item count `1`
  otherwise.
- **Multiple views of one port:** Reading `m.stdin` and `m.stdin::bytes` reads
  the same underlying byte stream (streams are values; reading consumes
  nothing). Pushing to `m.stdout` and `m.stdout::bytes` orders both pushes on
  one port without interleaving bytes mid-push.

### `Lines` and Standard Prelude/Library Layers

<pre><code><b>type</b> Line = (s: <b>Utf8String</b> <b>where</b> !s.contains("\n") &amp;&amp; !s.contains("\r"));

<b>type</b> RawLine = (s: <b>Utf8String</b> <b>where</b> !s.contains("\n"));

<b>type</b> Lines = Stream(<b>Utf8String</b>);

textLines = utf8Text().then(lines());</code></pre>

| Layer | Type | Class | Semantics |
|---|---|---|---|
| `utf8Text()` | `u8` ↔ `char32` | `CanonicalCodec` | Rejects overlong/surrogate/truncated bytes as `#badEncoding`, resynchronizing at next non-continuation byte |
| `utf8Text(invalid: #replace)` | `u8` ↔ `char32` | `Codec` | Replaces each maximal ill-formed subpart with U+FFFD (WHATWG rule) |
| `utf16Text(endian:)`, `utf32Text(endian:)` | `u8` ↔ `char32` | `CanonicalCodec` (`Codec` with `#replace`) | Endian-explicit UTF-16/UTF-32 codecs |
| `utf16Units()` | `char16` ↔ `char32` | `CanonicalCodec` | Surrogate pair codec backing `Utf16String` |
| `normalize(form)` (`#nfc`..`#nfkd`) | `char32` ↔ `char32` | `LossyCodec` | UAX #15 normalization backing `::nfc`..`::nfkd` |
| `lines()`, `lines(newline: #crlf)` | `char32` ↔ `Line` / `Utf8String` | `Codec(char32, Line) & LossyCodec(char32, Utf8String)` | Reads `\n`, `\r\n`, and lone `\r` incrementally without blocking after `\r`; writes `\n` (or `\r\n` if specified); empty input has 0 lines |
| `rawLines()` | `char32` ↔ `RawLine` / `Utf8String` | `Codec(char32, RawLine) & LossyCodec(char32, Utf8String)` | Splits on `\n` only, preserving `\r` |
| `records(T)` (struct grammar) | `u8` or `char32` ↔ `T` | `Codec` (`CanonicalCodec` when canonical) | Derived from struct grammar or foreign `Ptr`-free C struct (zero-padding on encode) |
| `json(T)`, `csv(T)`, `tsv(T)` | `char32` ↔ `T` | `Codec` | Liberal-accept / strict-emit: `json` accepts JSON5 relaxations and emits strict RFC 8259 JSON; `csv`/`tsv` accept `\r\n`/`\n`/`\r`/optional BOM and emit canonical escaped rows; uses `T::names` for headers/fields (missing level name is a compile error) |
| `each(c)` | `[W]` ↔ `V` | Class of `c` | Decodes each framed item whole |
| `delimited(b)`, `lengthPrefixed(width:, endian:)`, `fixedSize(n)` | `u8` ↔ `[u8]` | `CanonicalCodec` | Byte framing (`n`/`width` in `B`) |
| `escaped()` | `char32` ↔ `char32` | `CanonicalCodec` | Control-char escaping used by `log` port |
| `base64()`, `hex()`, `contentLength()` | `char32`/`u8` ↔ `u8`/`[u8]` | `CanonicalCodec` | Standard library canonical encodings and JSON-RPC framing |
| `deflate()`, `gzip()`, `bzip2()`, `xz()`, `zstd()`, `crc32Checked(...)`, `aesGcm(key:)` | `u8` ↔ `u8`/`[u8]` | `Codec` | Composable wrapping compression, integrity, and authenticated encryption codecs (liberal multi-member accept, canonical deterministic emit) |
| `tar()`, `zip()`, `rar()`, `tarGz()`, `archiveEntry(path:)` | `u8` ↔ `ArchiveEntry` / `[u8]` | `Codec` | Container codecs fetching/building files from uncompressed or compressed archives (`zip`, `tar`, `.tar.gz`/`.tar.bz2`/`.tar.xz`, `rar` v4/v5) with anti-zip-bomb & anti-traversal safety |

### Streaming Windows, Zero-Copy Cost, and Static Class Discharge

- **Streaming windows:** A layer's memory is bounded by its inferred dependence
  window (`utf8Text()`: at most 3 unfinished bytes; `lines()`: current line;
  `map`: 1 item). An input ending inside an incomplete item emits
  `#badEncoding(why: "the input ended inside ...")` as the final item.
- **Zero-copy reference-counted blocks:** Runtime reads land in
  reference-counted byte blocks; items wholly inside a block are returned as
  zero-copy views, while items straddling two reads copy once into a doubling
  buffer (`O(1)` amortized byte copies). Seekable or independently framed
  formats (`fixedSize`, `lines`, BGZF) decode frames in parallel as `map`.
- **Static codec class verification:** The checker certifies `Codec` /
  `CanonicalCodec` without running code via five routes: (1) struct grammar
  emission-disjointness by construction, (2) stack induction (`then`), (3)
  unit-checked prelude/library proofs, (4) pointwise ladder proof over `map`
  inverses, or (5) explicit user `proof` block.

---

## 3.9 Collection Spread Operators (`...`, Atom-Aware `...?`) and Literal `if`/`for` Elements

> **Status:** Normative specification for pure-Zed implementation (`docs/TODO.md` §9.3, immediately after Rust retirement and §9.2 Core Minimization, strictly before §9.6 full re-fuzzing).

**Normative.** Zed collection literals (`[...]`, `{ k -> v }`, `{ k <-> v }`, `{ e }`, and record literals `{ f: v }`) support **spread elements** (`...expr`), **atom-aware spread elements** (`...?expr`), and **collection-literal `if` / `for` elements**, generalizing Dart's collection-literal operators into Zed's set-theoretic atom lattice and Unified Memory Plan (UMP):

### 1. Unconditional Spread (`...expr`)

- **Arrays (`[...]`):** `[0, ...a, ...b, 5]` concatenates elements in exact left-to-right order.
  - **Zero-copy singleton spread (`[...xs]`):** Because Zed collections are immutable values managed by Perceus, `[...xs]` **SHALL** compile to an $`O(1)`$ reference-count retain (never an $`O(n)`$ shallow copy); when `xs` is uniquely owned (`RC == 1`) and dead after `[...xs]`, UMP elides it to a `0`-instruction move.
  - **In-place leading spread:** When `a` in `[...a, x, y]` is uniquely owned (`RC == 1`) and dead after the literal, UMP lowers the literal to amortized $`O(1)`$ in-place `ArrayPush` directly onto `a`.
- **Maps & BiMaps (`{ k -> v }` / `{ k <-> v }`):**
  `settings = { ...defaults, "theme" -> "light", ...overrides };` merges entries strictly left-to-right (**last-write-wins** on duplicate keys). For bijective maps (`K <-> V`), later colliding keys or values remove prior conflicting pairs cleanly so bijectivity is preserved. When the leading spread operand is `RC == 1` and dead, UMP reuses its backing storage in place.
- **Sets (`{ e }`):** `merged = { ...{"a", "b"}, ...{"b", "c"} };` computes exact set union (`{"a", "b", "c"}`) under UMP `Law M3`.
- **Records (`{ f: v }`):** `{ ...base, port: 8080 }` updates/extends record fields (lowering directly to `RecordWith` chains eligible for `theta_unpack_state` SROA).
- **Zero-allocation fusion:** Spreading a collection pipeline (`[0, ...xs.where(p), 5]`) fuses directly through `carrier_fuse` (`Law M5`) into a single builder loop with `0 B` intermediate materialization.

### 2. Collection-Literal `if` and `for` Elements

Inside `[...]` and `{...}` literals, an `if` element may omit `else` (emitting 0 elements when false), and `if`/`for` elements compose freely with `...` and `...?`:

```zed
include_extras = true;
items = [
  "base",
  if include_extras then ...["one", "two"],
  if debug then "trace" else "release",
  for x in xs where x > 0 then x * 2,
];
```

### 3. Atom-Aware Spread (`...?expr` — Generalizing Null-Aware Spread to Atoms)

Zed has no `null`; absence and exceptional outcomes are typed **atoms** in a union (`[T] | #none`, `[T] | #notFound`, `Map(K, V) | #empty`, etc.). `...?expr` generalizes Dart's null-aware spread cleanly and fail-closed over Zed's atom lattice:

- **Typing rule:** `expr` MUST have type `C | A` where `C` is a valid collection type for the enclosing literal and `A` is a union of atoms (non-atom union members are a static type error).
- **Bare (payload-less) atoms (`#none`, `#notFound`, `#empty`, `#missing`, or any user zero-payload atom):** Any bare atom arm is skipped cleanly (contributing `0` elements, matching `...expr else #a -> []` / `{}`):
  ```zed
  groups = { "a" -> [1, 2] };
  // `groups["b"]` has type `[int] | #notFound`; `...?` skips bare `#notFound` cleanly:
  combined = [0, ...?groups["a"], ...?groups["b"], 5];  // [0, 1, 2, 5]
  ```
- **Payload-bearing error atoms (`#ioErr(IoErr)`, `#permDenied(path:)`, etc.) FAIL CLOSED:** `...?expr` **SHALL NOT** silently discard payload-bearing error atoms (`E_SPREAD_PAYLOAD_ATOM` with repair suggestions: handle explicitly via `...expr else #ioErr(_) -> []` or propagate).
- **Redundant-`?` lint:** If `expr` statically contains no atom arms (`expr : C`), the checker emits a fixable lint suggesting plain `...expr`.

---

## Cross-References

- Kernel `reindex`, `discard`, `fold`, and Laws 1–10 / 24–28:
  [Chapter 1: Kernel Calculus](./01-kernel-calculus.md)
- IEEE 754-2019 conformance and failure bubbling:
  [Chapter 2: Values, Equality & Failure](./02-values-and-equality.md)
- `patch` and `splice` over keyed and rank levels:
  [Section 4.5](./04-generations-and-recursion.md#45-batch-mutation-patch-and-positional-edits-splice)
- Ports, byte streams, and stored collection formats:
  [Chapter 6: Ports, Capabilities & Units](./06-ports-capabilities-and-units.md)
