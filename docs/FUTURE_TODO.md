# Future Language, Tooling & Ecosystem Considerations (Backlog)

This backlog tracks high-value design ideas, verification hardening, runtime optimizations, and software porting targets identified for **post-current-milestone evaluation**. Nothing in this document is scheduled into the active v1 / self-hosting critical path (`docs/plan_dag.md`) unless explicitly promoted.

---

## 1. Future Compiler, Runtime & Verification Ideas (from Rain Comparative Analysis)

### High-Value Candidates
1. **Built-in parallel deterministic fault-injection simulator (`zedc sim` / VOPR style):**
   - Multi-seed randomized fault injection layered atop `RtPortHost` / `MockPortHost` with a durable-vs-pending torn-write WAL VFS double, event fault bitmasks, and 1-minimal delta-debugging trace shrinking to stress-test zero leaks (`live_objects() == 0 && open_resources() == 0`), failure-atom bubbling, and `#transactional` vs `#idempotent(key)` durability.
2. **Boundary-only IEEE-754 NaN canonicalization in `zed-codegen`:**
   - Move `canonicalize_f64_ssa` / `canonicalize_f32_ssa` off inner unboxed arithmetic (`fadd`/`fsub`/`fmul`/`fdiv`/`sqrt`/`fma`) strictly onto observation and boxing boundaries (`box_to_word`, `toBits`/`fromBits`, `signbit`/`copySign`, `totalOrder`/hash, `min`/`max`, binary codecs, `@foreign`/`--c-library` export; keeping `--debug-nan-origin` separate), backed by a Lean 4 equivalence theorem.
3. **Anti-cheating formal verification baseline gate & TLA+ runtime concurrency models:**
   - Extend `xtask` with automated `verify/lean/ZedVerify.lean` theorem-signature locking, definition SHA-256 locks, forbidden bypass scanning (`sorry`/`admit`/`axiom`/`unsafe`/`@[implemented_by]`/`partial`/`opaque`), and automated tamper self-tests; add TLA+ TLC models with negative ablation for `zed-rt`'s lock-free/concurrent protocols (`heartbeat_pool`, `cancel_group`, `heap_atomic`, `iter_drop`).
4. **Binary-level FFI static constructor ban (`.init_array` / `__mod_init_func`) & `-MMD` transitive header pinning:**
   - Inspect `.init_array`/`.preinit_array`/`.ctors`/`.fini_array`/`.dtors` (ELF) and `__mod_init_func`/`__mod_term_func` (Mach-O) in `zed-codegen/src/ffi_call/seal.rs` to block load-time capability escapes unless `isolate: true` or explicitly waived in `zed.manifest`.
5. **Global content-addressed LRU-capped build cache (`$ZED_CACHE_DIR`) + `.zedi` interface-hash cutoff:**
   - Precompile embedded prelude and cross-workspace `libzed` units behind a bounded LRU cache for instant warm compiles and `O(edited_units)` incremental rebuilds.
6. **Per-ring blind fresh-agent convergence trials:**
   - Periodically test a zero-context agent given only `design/ZED_AUTHORING_PROMPT.md` and `zedc` on real workloads to catch and fix diagnostic and specification friction early.
7. **Inline 14–15-byte small-string / small-bytes representation inside Zed's 16-byte `Word`:**
   - Pack short UTF-8 strings and byte slices directly into `Word` (`UnboxedScalar`) with zero heap allocation and zero Perceus RC traffic while preserving identical value semantics.
8. **Scoped/mockable `Signal` port doubles & `EINTR`-safe absolute monotonic deadlines:**
   - Add a `Signal` target to `port_mock` for deterministic `test with` signal testing, and enforce absolute `CLOCK_MONOTONIC` deadline recalculation across `EINTR` in network/policy wait loops.

### Medium / Situational Ideas Worth Watching
- PLDI 2025 Labeled Union-Find (`x = y + c`) $O(\alpha(n))$ fast-path inside `zed-domains` if profiling warrants it.
- Hard polyvariant specialization budget with graceful fallback and PMU before/after measurement in `CompileDag`.
- Executable Lean 4 differential oracle checking `ZedVerify.lean` computable certificate replayers against `crates/zed-verify`.
- Machine-readable `capability_escalation: bool` flag in `zedc diff --json` when `readsExternal`, `writesExternal`, `PortCaps`, `@foreign`, `grants`, `@assume`, or `#bug` widen.
- Audited generation-tagged thin C-ABI handle-table kits as reference `@foreign` wrapper templates.
- Cross-platform `openat(..., O_DIRECTORY | O_NOFOLLOW)` symlink error portability (`ENOTDIR` on Linux vs `ELOOP` on macOS) in `port_fs/unix_at.rs`.
- Robin Hood open-addressing hash tables with backward-shift deletion for Perceus-unique (`rc == 1`) transient maps in `libzed`.
- Split-assertion lint and structured JSON depth-cap diagnostics in `xtask`.

---

## 2. Software to Port to Zed

See [`docs/reference_software.md`](reference_software.md) for detailed architecture notes and Zed capabilities exercised by each porting target:

1. **FrankenTorch** — <https://frankentorch.com/> (memory-safe tensor library and deterministic autograd engine).
2. **FrankenNetworkX** — <https://franken-networkx.com/> (high-performance, behavior-compatible graph algorithms and network analysis library).
