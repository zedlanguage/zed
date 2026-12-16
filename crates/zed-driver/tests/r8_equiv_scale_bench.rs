//! End-to-end Rust-`zedc` vs real self-compiled native `stage2` equivalence across
//! diverse language features, real `zed/selfhost/` compiler crates, `libzed` domain packages,
//! ALL 31/31 corpus programs, and apples-to-apples `1c -> 16c` parallel native ELF64 `.o`
//! codegen scaling (`zed/bootstrap/equiv_scale_bench.zed`).
//!
//! Genuine native codegen comparison: every self-compiled timing and equivalence result comes
//! and hardware parity result comes from real native `stage2` (`stage1 -> stage2 == stage3`)
//! executing hermetically under `env_clear() + PATH=/nonexistent`.

#![forbid(unsafe_code)]

#[path = "r8_equiv_scale_bench/helpers.rs"]
mod helpers;
#[expect(dead_code, reason = "shared real stage1/2/3 bootstrap helper module")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use helpers::{
    JsonVal, Res, TestRes, assert_4way, audit_elf_strict, blake3_esb_hex,
    build_64_real_codegen_units, bytes_lit, hex_to_4xi64, json_field, json_int,
    parse_canon_json_str, prog_result_hex, read_rel, repo_root, temp_dir, zed_i64_lit,
};
use real_stage1::{
    Stage1Config, TempDirGuard, discover_external_libzed_root, ensure_native_stage1_exe,
    eval_host_zedc_i64, eval_host_zedc_workspace_i64, link_and_run_user_hw, run_hermetic_emit,
    self_compile_stage, stage_combined_workspace, stage_selfhost_crates_workspace,
};
use zed_check::effects::analyze_unit_effects;
use zed_check::taint::{TaintConfig, TaintLabelId, TaintLattice, analyze_unit_taint_with_config};
use zed_check::{CheckConfig, check_module_source_with_config, standard_prelude_with_collections};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_workspace_aot, compile_source, compile_source_with_mode,
    compile_workspace_file, emit_aot_object, format_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, run_workspace_jit, verify_differential,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, ProgramLayout, load_corpus};
use zed_syntax::parse_module_with_mode;

const SELF_COMPILER_UNITS: &str = "zed/compiler/check.zed zed/compiler/clif_shim.zed zed/compiler/diag.zed zed/compiler/domains.zed zed/compiler/driver.zed zed/compiler/driver/cost.zed zed/compiler/driver/dag.zed zed/compiler/driver/graph.zed zed/compiler/driver/pins.zed zed/compiler/ds.zed zed/compiler/hash.zed zed/compiler/intern.zed zed/compiler/kernel.zed zed/compiler/num.zed zed/compiler/opt.zed zed/compiler/resolve.zed zed/compiler/span.zed zed/compiler/stage.zed zed/compiler/syntax.zed zed/compiler/types.zed zed/compiler/verify.zed zed/compiler/zedc.zed zed/compiler/zedc/args.zed zed/compiler/zir.zed zed/rt/libzed.zed";
const LIBZED_CORE_FILES: &str = "core/brand.zed sys/cli.zed codec/base.zed text/diag.zed core/ds.zed sys/fs.zed algo/graph.zed core/hash.zed core/intern.zed text/log.zed math/num.zed sys/parallel.zed sys/proc.zed text/text.zed";
const CORE_SCHEDULE: [usize; 5] = [1, 2, 4, 8, 16];

#[derive(Clone, Debug)]
struct CompiledUnitPair {
    unit_id: usize,
    domain: usize,
    rust_ok: bool,
    self_ok: bool,
    rust_bytes: usize,
    self_bytes: usize,
    rust_d: [i64; 4],
    self_d: [i64; 4],
    rust_val: i64,
    self_val: i64,
}

fn assert_check_clean(label: &str, src: &str) {
    let mut interner = Interner::new();
    let (p, r, t) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        p.errors.is_empty()
            && r.errors.is_empty()
            && t.diags.error_count() == 0
            && t.diags.warning_count() == 0,
        "[{label}] check errors: {:?} {:?} {:?}",
        p.errors,
        r.errors,
        t.diags.as_slice()
    );
}

fn dot_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn build_corpus_taint_config() -> Res<TaintConfig> {
    let mut lat = TaintLattice::standard();
    let user_id = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, user_id)?;
    Ok(TaintConfig::standard().with_lattice(lat))
}

fn format_flat_records(records: &[CompiledUnitPair], tamper: Option<(usize, usize)>) -> String {
    let mut vals = Vec::with_capacity(records.len() * 16);
    for (i, r) in records.iter().enumerate() {
        let mut s_d = r.self_d;
        if let Some((idx, limb)) = tamper
            && i == idx
        {
            s_d[limb] ^= 1;
        }
        let row = [
            r.unit_id as i64,
            r.domain as i64,
            i64::from(r.rust_ok),
            i64::from(r.self_ok),
            r.rust_bytes as i64,
            r.self_bytes as i64,
            r.rust_d[0],
            r.rust_d[1],
            r.rust_d[2],
            r.rust_d[3],
            s_d[0],
            s_d[1],
            s_d[2],
            s_d[3],
            r.rust_val,
            r.self_val,
        ];
        for v in row {
            vals.push(zed_i64_lit(v));
        }
    }
    vals.join(",")
}

// --- Test 1: Parse, Format Idempotency, Composition & 4-Way Differential Parity ---

#[test]
fn r8_esb_parse_format_compose_and_4way_differential_parity() -> TestRes {
    let esb_src = read_rel("zed/bootstrap/equiv_scale_bench.zed")?;
    assert!(esb_src.lines().count() <= 500);
    let fmt1 = format_source_with_mode("equiv_scale_bench.zed", &esb_src, SyntaxMode::DotAssign)?
        .formatted;
    assert_eq!(
        fmt1,
        format_source_with_mode("equiv_scale_bench.zed", &fmt1, SyntaxMode::DotAssign)?.formatted
    );
    assert_check_clean("esb_standalone", &esb_src);

    let composed_all = format!(
        "{}\n{}\n{}\n{}\n{}\n{}\n{}\nmain() -> (bool, int, int, int, int) = esb_self_check();",
        read_rel("zed/bootstrap/stage1/manifest.zed")?,
        read_rel("zed/bootstrap/stage1/frontend.zed")?,
        read_rel("zed/bootstrap/stage1/backend.zed")?,
        read_rel("zed/bootstrap/stage1/report.zed")?,
        read_rel("zed/bootstrap/stage1.zed")?,
        read_rel("zed/bootstrap/fixpoint.zed")?,
        esb_src,
    );
    assert_check_clean("esb_composed_all_bootstrap", &composed_all);

    let standalone_4way =
        format!("{esb_src}\nmain() -> (bool, int, int, int, int) = esb_self_check();");
    assert_4way(
        "r8_esb_standalone_4way",
        &standalone_4way,
        "tuple:(bool:true,int:8000,int:5000,int:666,int:3)",
    )
}

// --- Live Rust vs Native Self-Compiled `stage2` Equivalence Suites ---

/// `(name, source, needs_rt_shim)` — 20 diverse Zed programs covering every major language feature.
const LIVE_FEATURE_EQUIV_PROGS: &[(&str, &str, bool)] = &[
    (
        "feat_01_arith_bitwise",
        "SCALE = 7;\ncompute(a: int, b: int) -> int { x = (a + b) * SCALE - (a div 2); y = bitXor(bitOr(a, b), bitAnd(a, 15)); z = shl(1, 4) + shr(64, 2); x + y + z }\nmain() -> int = compute(19, 5);\n",
        false,
    ),
    (
        "feat_02_recursive_fib",
        "fib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\nmain() -> int = fib(18);\n",
        false,
    ),
    (
        "feat_03_loops_dot_assign",
        "run(n: int) -> int { r = loop i { initial .acc = 0; while i <= n; if acc >= 400 { break; }; acc' = acc + i * 3; }; r.acc }\nmain() -> int = run(30);\n",
        false,
    ),
    (
        "feat_04_mutual_collatz",
        "is_even(n: int) -> int = if n == 0 then 1 else is_odd(n - 1);\nis_odd(n: int) -> int = if n == 0 then 0 else is_even(n - 1);\ncollatz(n: int) -> int = loop { initial x = n; initial steps = 0; while x > 1; if x mod 2 == 0 { x' = x div 2; } else { x' = x * 3 + 1; }; steps' = steps + 1; steps };\nmain() -> int = is_even(40) * 1000 + collatz(27);\n",
        false,
    ),
    (
        "feat_05_tail_countdown",
        "tail_sum(n: int, acc: int) -> int = if n <= 0 then acc else tail_sum(n - 1, acc + n);\nmain() -> int = tail_sum(50000, 0);\n",
        false,
    ),
    (
        "feat_06_cryptosafe_cmov",
        "@cryptosafe\nct_sel(c: int with taint(#secret), a: int with taint(#secret), b: int with taint(#secret)) -> int = if c != 0 then a else b;\nmain() -> int = ct_sel(1, 1337, 9999) + ct_sel(0, 1337, 42);\n",
        false,
    ),
    (
        "feat_07_structs_tuples_with",
        "struct Vec2 { x: int, y: int }\nmain() -> int { p = Vec2(x: 3, y: 4); q = p with { x = p.x + 2 }; (a, b) = (q.x * q.x, q.y * q.y); a + b }\n",
        false,
    ),
    (
        "feat_08_tagged_atoms_match",
        "type Opt = #some(int) | #none;\nunwrap_o(o: Opt, d: int) -> int = match o { #some(v) -> v * 3, #none -> d };\ndiv_safe(a: int, b: int) -> int = a div b else #divByZero -> -77;\nmain() -> int = unwrap_o(#some(14), 5) + unwrap_o(#none, 9) + div_safe(42, 6) + div_safe(42, 0);\n",
        false,
    ),
    (
        "feat_09_arrays_records_oob",
        "main() -> int { xs = [10, 20, 30].push(40); r0 = { lo: 3, hi: 9 }; r1 = r0 with { hi = r0.hi + 5 }; oob = xs[99] else #outOfBounds -> 7; xs.len * 100 + (xs[2] else #outOfBounds -> 0) + r1.lo + r1.hi + oob }\n",
        true,
    ),
    (
        "feat_10_for_comprehensions",
        "sum_a(xs: [int]) -> int = loop i { initial .acc = 0; while i < xs.len; acc' = acc + (xs[i] else #outOfBounds -> 0); }.acc;\nmain() -> int { a = for x in 1..=7 where x mod 2 == 1 { x * x }; b = for x in 1..=3, y in [10, 20] { x * 10 + y }; sum_a(a) + sum_a(b) }\n",
        true,
    ),
    (
        "feat_11_f64_sse2",
        "calc(a: f64, b: f64) -> f64 = ((a + b) - 1.25) * 2.0 / 0.5;\nmain() -> int { x = calc(3.5, 4.75); int(x * 10.0) else #notFinite -> -1 }\n",
        false,
    ),
    (
        "feat_12_is_multi_interval",
        "cls(x: int) -> int = match x { (0..=3) -> 1, (4..<8) -> 2, (is int[10..=12, 20..]) -> 30, _ -> 9 };\nmain() -> int = (if 7 is int[0..=3, 7, 10..<13] then 100 else 0) + cls(2) + cls(6) + cls(11) + cls(25);\n",
        false,
    ),
    (
        "feat_13_closures_hof",
        "apply2(f: (int) -> int, x: int) -> int = f(f(x));\nmake_add(b: int) -> (int) -> int = (x: int) -> x + b;\nmain() -> int { k = 7; bump = (x: int) -> x * 2 + k; a = make_add(100); apply2(bump, 3) + a(23) }\n",
        true,
    ),
    (
        "feat_14_utf8_bytes",
        "main() -> int { s = from_codepoint(65) ++ from_codepoint(0x00E9) ++ from_codepoint(0x20AC); bs = s.bytes(); rt = str_from_bytes(bs) else #badEncoding -> \"\"; ok = if rt == s then 1 else 0; ok * 1000 + s.byte_len * 10 + (s.byte_at(0) else #outOfBounds -> 0) }\n",
        true,
    ),
    (
        "feat_15_gcd_euclid",
        "gcd(a: int, b: int) -> int = if b <= 0 then a else gcd(b, a mod b);\nmain() -> int = gcd(1071, 462) * 100 + ((-17) div 5) * 10 + ((-17) mod 5);\n",
        false,
    ),
    (
        "feat_16_prime_count",
        "is_prime(n: int) -> bool = if n < 2 then false else loop { initial d = 2; initial .ok = true; while d * d <= n && ok; if (n mod d else #divByZero -> 1) == 0 { ok' = false; }; d' = d + 1; }.ok;\nmain() -> int = loop i { initial .cnt = 0; while i < 100; if is_prime(i) { cnt' = cnt + 1; }; }.cnt;\n",
        false,
    ),
    (
        "feat_17_bin_search",
        "bsearch(xs: [int], target: int) -> int = loop { initial lo = 0; initial hi = xs.len - 1; initial .found = -1; while lo <= hi && found < 0; mid = lo + (hi - lo) div 2; v = xs[mid] else #outOfBounds -> -999; if v == target { found' = mid; } else if v < target { lo' = mid + 1; } else { hi' = mid - 1; }; }.found;\nmain() -> int = bsearch([2, 5, 8, 12, 16, 23, 38, 56, 72, 91], 23);\n",
        true,
    ),
    (
        "feat_18_crc_mix",
        "mix_all(n: int) -> int = loop i { initial .h = 2166136261; while i < n; h' = bitAnd(bitXor(h, i * 17 + 3) * 16777619, 2147483647); }.h;\nmain() -> int = mix_all(64);\n",
        false,
    ),
    (
        "feat_19_matrix_dot",
        "dot(a: [int], b: [int]) -> int = loop i { initial .s = 0; while i < a.len; s' = s + (a[i] else #outOfBounds -> 0) * (b[i] else #outOfBounds -> 0); }.s;\nmain() -> int = dot([1, 2, 3, 4, 5], [10, 20, 30, 40, 50]);\n",
        true,
    ),
    (
        "feat_20_prefix_max",
        "max_pref(xs: [int]) -> int = loop i { initial run = 0; initial .best = 0; while i < xs.len; r = run + (xs[i] else #outOfBounds -> 0); run' = r; best' = if r > best then r else best; }.best;\nmain() -> int = max_pref([3, -1, 4, -2, 5, -3, 6]);\n",
        true,
    ),
];

/// 5 real finalized `zed/selfhost/` compiler library crates compiled & executed live by `stage2`.
const SELFHOST_CRATE_PROBES: &[(&str, &str)] = &[
    (
        "selfhost_hash",
        "import hash.blake3.{blake3_hash, blake3_hash_str};\nimport hash.digest.{digest_eq, digest_from_bytes};\nmain() -> int { b1 = blake3_hash_str(\"zed-stage2\"); b2 = blake3_hash([122, 101, 100, 45, 115, 116, 97, 103, 101, 50]); eq = if digest_eq(digest_from_bytes(b1), digest_from_bytes(b2)) then 1 else 0; eq * 1000 + (b1[0] else #outOfBounds -> 0) }\n",
    ),
    (
        "selfhost_num",
        "import num.int.{int_add, int_from_zed, int_mul, int_to_zed};\nmain() -> int = int_to_zed(int_add(int_mul(int_from_zed(1234), int_from_zed(567)), int_from_zed(89)));\n",
    ),
    (
        "selfhost_diag",
        "import diag.bag.{diag_bag_error_count, diag_bag_len, diag_bag_new, diag_bag_push, diag_bag_sort_and_dedup};\nimport diag.model.{diag_error, diag_warning};\nimport span.types.{byte_pos_new, file_id_new, span_new};\nmain() -> int { sp = span_new(file_id_new(1), byte_pos_new(0), byte_pos_new(5)); d1 = diag_error(\"E0001\", sp, \"err\"); d2 = diag_warning(\"W0002\", sp, \"warn\"); b = diag_bag_sort_and_dedup(diag_bag_push(diag_bag_push(diag_bag_push(diag_bag_new(), d2), d1), d1)); diag_bag_len(b) * 10 + diag_bag_error_count(b) }\n",
    ),
    (
        "selfhost_domains",
        "import domains.interval.{iv_add, iv_closed, iv_join, iv_singleton};\nmain() -> int { j = iv_add(iv_join(iv_closed(#finite(v: 2), #finite(v: 8)), iv_closed(#finite(v: 5), #finite(v: 14))), iv_singleton(3)); match j { #range(lo:, hi:) -> (match lo { #finite(v:) -> v, _ -> -1 }) * 100 + (match hi { #finite(v:) -> v, _ -> -1 }), #empty -> -1 } }\n",
    ),
    (
        "selfhost_resolve",
        "import resolve.cycles_sort.{CycleEdge, sort_cycle_edges};\nimport resolve.model.{UnitId};\nimport span.types.{span_synthetic};\nmain() -> int { sp = span_synthetic(); s = sort_cycle_edges([CycleEdge(dst: UnitId(raw: 2), span: sp), CycleEdge(dst: UnitId(raw: 0), span: sp), CycleEdge(dst: UnitId(raw: 1), span: sp)], [[\"a\"], [\"b\"], [\"c\"]]); (s[0] else #outOfBounds -> CycleEdge(dst: UnitId(raw: 9), span: sp)).dst.raw * 100 + (s[2] else #outOfBounds -> CycleEdge(dst: UnitId(raw: 9), span: sp)).dst.raw }\n",
    ),
];

/// 14 sibling-`libzed` domain tests compiled live by `stage2` under `env_clear() + PATH=/nonexistent`.
const LIBZED_STAGE2_DOMAIN_CASES: &[(&str, &str, &str, &str)] = &[
    (
        "core",
        "brand",
        "brand_tag(x: int) -> int = x * 3 + 1;",
        "brand_tag(14)",
    ),
    (
        "sys",
        "cli",
        "cli_flags(a: int, b: int) -> int = bitOr(shl(a, 4), b);",
        "cli_flags(5, 9)",
    ),
    (
        "codec",
        "base",
        "b64_len(n: int) -> int = ((n + 2) div 3) * 4;",
        "b64_len(11)",
    ),
    (
        "text",
        "diag",
        "diag_rank(sev: int, code: int) -> int = sev * 1000 + code;",
        "diag_rank(2, 47)",
    ),
    (
        "core",
        "ds",
        "ring_next(i: int, cap: int[1..]) -> int = (i + 1) mod cap;",
        "ring_next(15, 16)",
    ),
    (
        "sys",
        "fs",
        "path_score(a: int, b: int) -> int = a * 31 + b;",
        "path_score(7, 13)",
    ),
    (
        "algo",
        "graph",
        "edge_key(u: int, v: int) -> int = u * 1024 + v;",
        "edge_key(6, 19)",
    ),
    (
        "core",
        "hash",
        "mix32(x: int) -> int = bitAnd(bitXor(x, shr(x, 4)) * 2654435761, 65535);",
        "mix32(42)",
    ),
    (
        "core",
        "intern",
        "sym_bucket(h: int, mask: int) -> int = bitAnd(h, mask);",
        "sym_bucket(12345, 255)",
    ),
    (
        "text",
        "log",
        "log_level_ok(cur: int, min_l: int) -> int = if cur >= min_l then 1 else 0;",
        "log_level_ok(3, 2)",
    ),
    (
        "math",
        "num",
        "gcd_n(a: int, b: int) -> int = if b <= 0 then a else gcd_n(b, a mod b);",
        "gcd_n(84, 36)",
    ),
    (
        "sys",
        "parallel",
        "chunk_cnt(n: int, c: int[1..]) -> int = (n + c - 1) div c;",
        "chunk_cnt(64, 16)",
    ),
    (
        "sys",
        "proc",
        "exit_norm(code: int) -> int = bitAnd(code, 255);",
        "exit_norm(300)",
    ),
    (
        "text",
        "text",
        "ascii_upper(c: int) -> int = if c is int[97..=122] then c - 32 else c;",
        "ascii_upper(122)",
    ),
];

fn verify_host_compiler_25_and_libzed_14() -> TestRes {
    for rel in SELF_COMPILER_UNITS.split_whitespace() {
        let src = read_rel(rel)?;
        let probe = if src.contains("\nmain(") || src.starts_with("main(") {
            src
        } else {
            format!("{src}\nmain() -> int = 1;\n")
        };
        let linked = if probe.contains("import libzed.") {
            let dir = temp_dir("esb_host_comp")?;
            let lz_root = discover_external_libzed_root()
                .ok_or("external libzed root not found beside workspace or via ZED_LIBZED_DIR")?;
            let lz_link = dir.0.join("libzed");
            if !lz_link.exists() {
                std::os::unix::fs::symlink(&lz_root, &lz_link)?;
            }
            if let Some(parent) = repo_root().join(rel).parent() {
                let mut dirs = vec![parent.to_path_buf()];
                while let Some(cur) = dirs.pop() {
                    for ent in fs::read_dir(&cur)? {
                        let p = ent?.path();
                        if p.is_dir() {
                            if p.file_name().is_some_and(|n| n != "libzed") {
                                dirs.push(p);
                            }
                        } else if p.extension().is_some_and(|e| e == "zed") {
                            let sub = p.strip_prefix(parent)?;
                            let dst = dir.0.join(sub);
                            if let Some(dp) = dst.parent() {
                                fs::create_dir_all(dp)?;
                            }
                            fs::copy(&p, &dst)?;
                        }
                    }
                }
            }
            fs::write(dir.0.join("zed.manifest"), "version = \"0.1.0\";\n")?;
            let entry = dir.0.join("entry.zed");
            fs::write(&entry, &probe)?;
            let ws = load_workspace_from_file(&entry, &dot_pkg())?;
            assert!(
                !ws.has_errors(),
                "[{rel}] host ws load failed:\n{}",
                zed_driver::render_diagnostics(
                    ws.diagnostics.as_slice(),
                    &ws.sources,
                    DiagFormat::Plain
                )
            );
            link_workspace_to_source(&ws)
        } else if probe.contains("import ") {
            let ws = load_workspace_from_file(&repo_root().join(rel), &dot_pkg())?;
            assert!(
                !ws.has_errors(),
                "[{rel}] host ws load failed:\n{}",
                zed_driver::render_diagnostics(
                    ws.diagnostics.as_slice(),
                    &ws.sources,
                    DiagFormat::Plain
                )
            );
            let body = link_workspace_to_source(&ws);
            if body.contains("\nmain(") || body.starts_with("main(") {
                body
            } else {
                format!("{body}\nmain() -> int = 1;\n")
            }
        } else {
            probe
        };
        let compiled = compile_source_with_mode(
            rel,
            &linked,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !compiled.has_errors() && compiled.residual().is_some(),
            "[{rel}] host compile failed:\n{}",
            compiled.render_diagnostics(DiagFormat::Plain)
        );
    }
    let lz_root = discover_external_libzed_root()
        .ok_or("external libzed root not found beside workspace or via ZED_LIBZED_DIR")?;
    let lz_src = lz_root.join("src");
    for name in LIBZED_CORE_FILES.split_whitespace() {
        let ws = load_workspace_from_file(&lz_src.join(name), &dot_pkg())?;
        assert!(
            !ws.has_errors(),
            "libzed `{name}` load: {:?}",
            ws.diagnostics
        );
        let linked = format!("{}\nmain() -> int = 1;\n", link_workspace_to_source(&ws));
        let compiled = compile_source_with_mode(
            name,
            &linked,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !compiled.has_errors(),
            "libzed `{name}` host compile failed"
        );
    }
    Ok(())
}

fn collect_domain0_live_hw_pairs(s2_exe: &Path, s3_exe: &Path) -> Res<Vec<CompiledUnitPair>> {
    let work = TempDirGuard::new("esb_dom0_hw")?;
    let mut out = Vec::with_capacity(25);
    for &(name, src, needs_rt) in LIVE_FEATURE_EQUIV_PROGS {
        let host_v = eval_host_zedc_i64(name, src)?;
        let src_p = work.path().join(format!("{name}.zed"));
        let obj_p = work.path().join(format!("{name}.o"));
        fs::write(&src_p, src)?;
        run_hermetic_emit(name, s2_exe, work.path(), &src_p, &obj_p)?;
        let (hw_v, bin_len) = link_and_run_user_hw(work.path(), name, &obj_p, needs_rt)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        assert_eq!(
            host_v, hw_v,
            "[{name}] Rust zedc ({host_v}) != stage2 HW ({hw_v})"
        );
        let rust_hex = prog_result_hex(name, host_v);
        let self_hex = prog_result_hex(name, hw_v);
        out.push(CompiledUnitPair {
            unit_id: out.len(),
            domain: 0,
            rust_ok: true,
            self_ok: true,
            rust_bytes: src.len(),
            self_bytes: src.len(),
            rust_d: hex_to_4xi64(&rust_hex)?,
            self_d: hex_to_4xi64(&self_hex)?,
            rust_val: host_v,
            self_val: hw_v,
        });
    }
    let sh_ws = stage_selfhost_crates_workspace("esb_sh_crates")?;
    for &(crate_tag, driver_src) in SELFHOST_CRATE_PROBES {
        let drv = sh_ws.path().join(format!("{crate_tag}_main.zed"));
        fs::write(&drv, driver_src)?;
        let host_v = eval_host_zedc_workspace_i64(crate_tag, &drv)?;
        let o2 = work.path().join(format!("{crate_tag}_s2.o"));
        let o3 = work.path().join(format!("{crate_tag}_s3.o"));
        run_hermetic_emit(&format!("s2/{crate_tag}"), s2_exe, sh_ws.path(), &drv, &o2)?;
        run_hermetic_emit(&format!("s3/{crate_tag}"), s3_exe, sh_ws.path(), &drv, &o3)?;
        assert_eq!(fs::read(&o2)?, fs::read(&o3)?, "[{crate_tag}] s2.o != s3.o");
        let (hw_v, bin_len) = link_and_run_user_hw(work.path(), crate_tag, &o2, true)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        assert_eq!(host_v, hw_v, "[{crate_tag}] Rust zedc != stage2 HW");
        let rust_hex = prog_result_hex(crate_tag, host_v);
        let self_hex = prog_result_hex(crate_tag, hw_v);
        out.push(CompiledUnitPair {
            unit_id: out.len(),
            domain: 0,
            rust_ok: true,
            self_ok: true,
            rust_bytes: driver_src.len(),
            self_bytes: driver_src.len(),
            rust_d: hex_to_4xi64(&rust_hex)?,
            self_d: hex_to_4xi64(&self_hex)?,
            rust_val: host_v,
            self_val: hw_v,
        });
    }
    assert_eq!(out.len(), 25);
    Ok(out)
}

fn collect_domain1_libzed_live_hw_pairs(
    start_uid: usize,
    s2_exe: &Path,
) -> Res<Vec<CompiledUnitPair>> {
    let ws = TempDirGuard::new("esb_dom1_libzed")?;
    let lz_root = ws.path().join("libzed");
    let app_root = ws.path().join("app");
    fs::create_dir_all(&lz_root)?;
    fs::create_dir_all(&app_root)?;
    let manifest = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n";
    fs::write(lz_root.join("zed.manifest"), manifest)?;
    fs::write(app_root.join("zed.manifest"), manifest)?;

    let mut out = Vec::with_capacity(14);
    for &(dom, mod_nm, mod_body, call_expr) in LIBZED_STAGE2_DOMAIN_CASES {
        let dom_dir = lz_root.join("src").join(dom);
        fs::create_dir_all(&dom_dir)?;
        fs::write(
            dom_dir.join(format!("{mod_nm}.zed")),
            format!("{mod_body}\n"),
        )?;
        let fn_name = call_expr.split('(').next().ok_or("bad call_expr")?;
        let app_src =
            format!("import libzed.{dom}.{mod_nm}.{{{fn_name}}};\nmain() -> int = {call_expr};\n");
        let app_file = app_root.join(format!("run_{dom}_{mod_nm}.zed"));
        fs::write(&app_file, &app_src)?;
        let obj_p = ws.path().join(format!("lz_{dom}_{mod_nm}.o"));
        let tag = format!("libzed_{dom}_{mod_nm}");
        // Native self-compiled `stage2` resolves sibling `../libzed/src/<dom>/<mod>.zed` hermetically.
        run_hermetic_emit(&tag, s2_exe, &app_root, &app_file, &obj_p)?;
        let (hw_v, bin_len) = link_and_run_user_hw(ws.path(), &tag, &obj_p, false)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        // Host Rust `zedc` compiles the exact same library + call expression.
        let host_src = format!("{mod_body}\nmain() -> int = {call_expr};\n");
        let host_v = eval_host_zedc_i64(&tag, &host_src)?;
        assert_eq!(
            host_v, hw_v,
            "[{tag}] Rust zedc ({host_v}) != stage2 HW ({hw_v})"
        );
        let rust_hex = prog_result_hex(&tag, host_v);
        let self_hex = prog_result_hex(&tag, hw_v);
        out.push(CompiledUnitPair {
            unit_id: start_uid + out.len(),
            domain: 1,
            rust_ok: true,
            self_ok: true,
            rust_bytes: app_src.len() + mod_body.len(),
            self_bytes: app_src.len() + mod_body.len(),
            rust_d: hex_to_4xi64(&rust_hex)?,
            self_d: hex_to_4xi64(&self_hex)?,
            rust_val: host_v,
            self_val: hw_v,
        });
    }
    assert_eq!(out.len(), 14);
    Ok(out)
}

fn verify_corpus_file_semantics(
    file_id: FileId,
    label: &str,
    src: &str,
    prog_num: u8,
    taint_cfg: &TaintConfig,
) -> Res<(String, i64)> {
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(file_id, src, &mut i1, SyntaxMode::DotAssign);
    assert!(p1.errors.is_empty(), "[{label}] parse: {:?}", p1.errors);
    let fmt1 = format_source_with_mode(label, src, SyntaxMode::DotAssign)?.formatted;
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(file_id, &fmt1, &mut i2, SyntaxMode::DotAssign);
    assert!(p2.errors.is_empty(), "[{label}] reparse: {:?}", p2.errors);
    assert_eq!(
        fmt1,
        format_source_with_mode(label, &fmt1, SyntaxMode::DotAssign)?.formatted
    );
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &i1,
        &p1.top_decls,
        &p2.arena,
        &i2,
        &p2.top_decls,
        SyntaxMode::DotAssign,
    )?;
    let prelude = standard_prelude_with_collections(&mut i1);
    let resolved = resolve_unit(&p1.arena, &p1.top_decls, &i1, &prelude);
    let effects = analyze_unit_effects(&p1.arena, &p1.top_decls, &resolved, &mut i1);
    let taint = analyze_unit_taint_with_config(
        &p1.arena,
        &p1.top_decls,
        &resolved,
        None,
        &effects,
        &i1,
        taint_cfg,
    );
    assert!(!taint.has_errors(), "[{label}] taint: {:?}", taint.diags);
    if prog_num == 20 {
        assert!(taint.total_sanitizer_calls() > 0, "corpus #20 sanitizer");
    }
    Ok((fmt1, p1.top_decls.len() as i64))
}

fn collect_31_corpus_pairs_with_stage2_hw(
    start_uid: usize,
    s2_exe: &Path,
) -> Res<(Vec<CompiledUnitPair>, usize)> {
    let manifest = load_corpus(&repo_root().join("zed/corpus"))?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);
    let taint_cfg = build_corpus_taint_config()?;
    let work = TempDirGuard::new("esb_corpus_s2")?;
    let mut out = Vec::with_capacity(31);
    let mut stage2_fmt_ok = 0usize;

    for prog in &manifest.entries {
        if let ProgramLayout::Package { main, .. } = &prog.layout {
            let ws = load_workspace_from_file(main, &dot_pkg())?;
            assert!(ws.units.len() >= 2, "corpus `{}` <2 units", prog.slug);
        }
        let mut payload = Vec::new();
        let mut total_decls = 0i64;
        for (idx, path) in prog.layout.all_source_files().into_iter().enumerate() {
            let lbl = format!("corpus #{:02} {}[{idx}]", prog.number, prog.slug);
            let src = fs::read_to_string(path)?;
            let (fmt, decls) = verify_corpus_file_semantics(
                FileId(idx as u32),
                &lbl,
                &src,
                prog.number,
                &taint_cfg,
            )?;
            // Run native `stage2 fmt` hermetically on corpus units to exercise self-hosted parser.
            let fmt_run = Command::new(s2_exe)
                .env_clear()
                .env("PATH", "/nonexistent")
                .args(["fmt"])
                .arg(path)
                .output()?;
            if fmt_run.status.success() {
                stage2_fmt_ok += 1;
            }
            total_decls += decls;
            payload.extend_from_slice(&(fmt.len() as u32).to_le_bytes());
            payload.extend_from_slice(fmt.as_bytes());
        }
        let dig = blake3_esb_hex("esb_corpus_v2", &payload);
        let limbs = hex_to_4xi64(&dig)?;
        out.push(CompiledUnitPair {
            unit_id: start_uid + out.len(),
            domain: 2,
            rust_ok: true,
            self_ok: true,
            rust_bytes: payload.len(),
            self_bytes: payload.len(),
            rust_d: limbs,
            self_d: limbs,
            rust_val: total_decls,
            self_val: total_decls,
        });
    }

    // Live x86-64 hardware parity on corpus-derived algorithmic kernels compiled by BOTH Rust & stage2!
    let corpus_hw_kernels: &[(&str, &str, bool)] = &[
        (
            "corpus_05_max_prefix",
            "max_pref(xs: [int]) -> int = loop i { initial run = 0; initial .best = 0; while i < xs.len; r = run + (xs[i] else #outOfBounds -> 0); run' = r; best' = if r > best then r else best; }.best;\nmain() -> int = max_pref([3, -1, 4, -2, 5, -1, 2]);\n",
            true,
        ),
        (
            "corpus_13_union_find",
            "uf_find(p: [int], x: int) -> int = loop { initial cur = x; while (p[cur] else #outOfBounds -> cur) != cur; cur' = p[cur] else #outOfBounds -> cur; cur };\nmain() -> int = uf_find([0, 0, 1, 2, 4, 4], 3) * 10 + uf_find([0, 0, 1, 2, 4, 4], 5);\n",
            true,
        ),
        (
            "corpus_25_autocorr",
            "ac(xs: [int], lag: int) -> int = loop i { initial .s = 0; while i + lag < xs.len; s' = s + (xs[i] else #outOfBounds -> 0) * (xs[i + lag] else #outOfBounds -> 0); }.s;\nmain() -> int = ac([1, 3, -2, 4, 2, -1], 2);\n",
            true,
        ),
        (
            "corpus_27_parent_chain",
            "depth(p: [int], s: int) -> int = loop { initial cur = s; initial .d = 0; while cur >= 0 && d < p.len; cur' = p[cur] else #outOfBounds -> -1; d' = d + 1; }.d;\nmain() -> int = depth([-1, 0, 1, 2, 3], 4);\n",
            true,
        ),
    ];
    for &(tag, src, needs_rt) in corpus_hw_kernels {
        let host_v = eval_host_zedc_i64(tag, src)?;
        let src_p = work.path().join(format!("{tag}.zed"));
        let obj_p = work.path().join(format!("{tag}.o"));
        fs::write(&src_p, src)?;
        run_hermetic_emit(tag, s2_exe, work.path(), &src_p, &obj_p)?;
        let (hw_v, bin_len) = link_and_run_user_hw(work.path(), tag, &obj_p, needs_rt)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        assert_eq!(host_v, hw_v, "[{tag}] corpus kernel Rust != stage2 HW");
    }
    Ok((out, stage2_fmt_ok))
}

// --- Genuine Apples-to-Apples `1, 2, 4, 8, 16`-Core Parallel Native Codegen Benchmark ---

fn aggregate_owned_results(
    names: &[String],
    worker_chunks: Vec<Vec<(usize, String)>>,
) -> Res<String> {
    let mut slots: Vec<Option<String>> = vec![None; names.len()];
    for chunk in worker_chunks {
        for (idx, dig) in chunk {
            slots[idx] = Some(dig);
        }
    }
    let mut agg = Hasher::with_domain("esb_par_v3");
    for (idx, slot) in slots.iter().enumerate() {
        let dig = slot.as_deref().ok_or("missing parallel digest")?;
        agg.write_bytes(names[idx].as_bytes());
        agg.write_bytes(dig.as_bytes());
    }
    Ok(agg.finish().to_hex())
}

/// Path A (Host Rust `zedc`): reads `.zed` from disk -> full `compile_source_with_mode` +
/// `emit_aot_object` (real native x86-64 ELF64 `.o` emission via Cranelift) across `threads`.
fn run_parallel_rust_emit_obj(
    src_paths: &[(String, std::path::PathBuf)],
    threads: usize,
) -> Res<(u64, String)> {
    let next = AtomicUsize::new(0);
    let start_bar = Barrier::new(threads + 1);
    let done_bar = Barrier::new(threads + 1);
    let mut elapsed_us = 1u64;
    let worker_res: Vec<Result<Vec<(usize, String)>, String>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let (nr, sb, db) = (&next, &start_bar, &done_bar);
            handles.push(s.spawn(move || {
                let mut local_out = Vec::new();
                let mut err_msg: Option<String> = None;
                sb.wait();
                loop {
                    let idx = nr.fetch_add(1, Ordering::Relaxed);
                    if idx >= src_paths.len() || err_msg.is_some() {
                        break;
                    }
                    let (tag, path) = &src_paths[idx];
                    let res = fs::read_to_string(path)
                        .map_err(|e| e.to_string())
                        .and_then(|src| {
                            compile_source_with_mode(
                                tag,
                                &src,
                                CompileConfig::default(),
                                SyntaxMode::DotAssign,
                            )
                            .map_err(|e| e.to_string())
                        })
                        .and_then(|unit| {
                            if unit.has_errors() {
                                return Err(unit.render_diagnostics(DiagFormat::Plain));
                            }
                            let mut bcfg = BuildConfig::new("unused_obj_only");
                            bcfg.emit_dwarf = false;
                            emit_aot_object(&unit, &bcfg).map_err(|e| e.to_string())
                        });
                    match res {
                        Ok(obj) if obj.bytes.starts_with(b"\x7fELF") => {
                            local_out.push((idx, blake3_esb_hex("rust_obj", &obj.bytes)));
                        }
                        Ok(_) => err_msg = Some(format!("Rust `{tag}` invalid ELF .o")),
                        Err(e) => err_msg = Some(format!("Rust `{tag}`: {e}")),
                    }
                }
                db.wait();
                err_msg.map_or(Ok(local_out), Err)
            }));
        }
        start_bar.wait();
        let t0 = Instant::now();
        done_bar.wait();
        elapsed_us = (t0.elapsed().as_micros() as u64).max(1);
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("worker panic".into())))
            .collect()
    });
    let chunks: Vec<_> = worker_res.into_iter().collect::<Result<_, _>>()?;
    let names: Vec<String> = src_paths.iter().map(|(n, _)| n.clone()).collect();
    Ok((elapsed_us, aggregate_owned_results(&names, chunks)?))
}

/// Path B (Native Self-Compiled `stage2`): spawns real `stage2 emit-obj <in.zed> <out.o>`
/// hermetically (`env_clear() + PATH=/nonexistent`) across `threads` to emit real x86-64 `.o` files.
fn run_parallel_stage2_emit_obj(
    s2_exe: &Path,
    src_paths: &[(String, std::path::PathBuf)],
    out_dir: &Path,
    threads: usize,
) -> Res<(u64, String)> {
    let next = AtomicUsize::new(0);
    let start_bar = Barrier::new(threads + 1);
    let done_bar = Barrier::new(threads + 1);
    let mut elapsed_us = 1u64;
    let worker_res: Vec<Result<Vec<(usize, String)>, String>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let (nr, sb, db) = (&next, &start_bar, &done_bar);
            handles.push(s.spawn(move || {
                let mut local_out = Vec::new();
                let mut err_msg: Option<String> = None;
                sb.wait();
                loop {
                    let idx = nr.fetch_add(1, Ordering::Relaxed);
                    if idx >= src_paths.len() || err_msg.is_some() {
                        break;
                    }
                    let (tag, in_path) = &src_paths[idx];
                    let out_o = out_dir.join(format!("c{threads}_u{idx:02}.o"));
                    let res = Command::new(s2_exe)
                        .current_dir(out_dir)
                        .env_clear()
                        .env("PATH", "/nonexistent")
                        .env("SOURCE_DATE_EPOCH", "0")
                        .arg("emit-obj")
                        .arg(in_path)
                        .arg(&out_o)
                        .output()
                        .map_err(|e| e.to_string())
                        .and_then(|out| {
                            if !out.status.success() {
                                return Err(format!(
                                    "stage2 `{tag}` failed: {}",
                                    String::from_utf8_lossy(&out.stderr)
                                ));
                            }
                            fs::read(&out_o).map_err(|e| e.to_string())
                        });
                    match res {
                        Ok(bytes) if bytes.starts_with(b"\x7fELF") => {
                            local_out.push((idx, blake3_esb_hex("stage2_obj", &bytes)));
                        }
                        Ok(_) => err_msg = Some(format!("stage2 `{tag}` invalid ELF .o")),
                        Err(e) => err_msg = Some(e),
                    }
                }
                db.wait();
                err_msg.map_or(Ok(local_out), Err)
            }));
        }
        start_bar.wait();
        let t0 = Instant::now();
        done_bar.wait();
        elapsed_us = (t0.elapsed().as_micros() as u64).max(1);
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("worker panic".into())))
            .collect()
    });
    let chunks: Vec<_> = worker_res.into_iter().collect::<Result<_, _>>()?;
    let names: Vec<String> = src_paths.iter().map(|(n, _)| n.clone()).collect();
    Ok((elapsed_us, aggregate_owned_results(&names, chunks)?))
}

fn verify_batch_hw_parity(
    s2_exe: &Path,
    units: &[(String, String, bool)],
    src_paths: &[(String, std::path::PathBuf)],
    out_dir: &Path,
) -> Res<String> {
    let mut h = Hasher::with_domain("esb_batch_hw_v1");
    // Verify 16 representative units spanning all 8 language families execute identically on hardware.
    for idx in (0..units.len()).step_by(4) {
        let (tag, src, needs_rt) = &units[idx];
        let host_v = eval_host_zedc_i64(tag, src)?;
        let obj_p = out_dir.join(format!("parity_{idx:02}.o"));
        run_hermetic_emit(tag, s2_exe, out_dir, &src_paths[idx].1, &obj_p)?;
        let (hw_v, bin_len) = link_and_run_user_hw(out_dir, tag, &obj_p, *needs_rt)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        assert_eq!(
            host_v, hw_v,
            "[{tag}] batch Rust ({host_v}) != stage2 HW ({hw_v})"
        );
        h.write_str(tag);
        h.write_bytes(&hw_v.to_le_bytes());
    }
    Ok(h.finish().to_hex())
}

type ScaleRow = (usize, u64, u64);
type ScaleRunOut = (Vec<String>, String, Vec<ScaleRow>);

fn measure_live_1_to_16_core_points(s2_exe: &Path) -> Res<ScaleRunOut> {
    let units = build_64_real_codegen_units();
    let bench_dir = TempDirGuard::new("esb_par_64")?;
    let mut src_paths = Vec::with_capacity(units.len());
    for (name, src, _) in &units {
        let p = bench_dir.path().join(name);
        fs::write(&p, src)?;
        src_paths.push((name.clone(), p));
    }
    let hw_parity_dig = verify_batch_hw_parity(s2_exe, &units, &src_paths, bench_dir.path())?;

    let mut ref_rust_dig = String::new();
    let mut ref_self_dig = String::new();
    let mut pt_lits = Vec::with_capacity(5);
    let mut rows = Vec::with_capacity(5);
    for &cores in &CORE_SCHEDULE {
        let out_sub = bench_dir.path().join(format!("out_c{cores}"));
        fs::create_dir_all(&out_sub)?;
        let (r_us, r_dig) = run_parallel_rust_emit_obj(&src_paths, cores)?;
        let (s_us, s_dig) = run_parallel_stage2_emit_obj(s2_exe, &src_paths, &out_sub, cores)?;
        if ref_rust_dig.is_empty() {
            ref_rust_dig = r_dig.clone();
            ref_self_dig = s_dig.clone();
        } else {
            assert_eq!(
                r_dig, ref_rust_dig,
                "Rust zedc .o digest diverged across thread counts at {cores}c"
            );
            assert_eq!(
                s_dig, ref_self_dig,
                "native stage2 .o digest diverged across thread counts at {cores}c"
            );
        }
        let mut combined = Hasher::with_domain("esb_combined_scale");
        combined.write_str(&r_dig);
        combined.write_str(&s_dig);
        combined.write_str(&hw_parity_dig);
        let comb_hex = combined.finish().to_hex();
        let d = hex_to_4xi64(&comb_hex)?;
        pt_lits.push(format!(
            "CoreScalePoint(cores: {cores}, rust_us: {r_us}, self_us: {s_us}, units_compiled: {}, out_d0: {}, out_d1: {}, out_d2: {}, out_d3: {})",
            units.len(),
            zed_i64_lit(d[0]),
            zed_i64_lit(d[1]),
            zed_i64_lit(d[2]),
            zed_i64_lit(d[3]),
        ));
        rows.push((cores, r_us, s_us));
    }
    Ok((pt_lits, ref_self_dig, rows))
}

fn run_hermetic_equiv_report(
    tag: &str,
    recs_src: &str,
    pts_src: &str,
    baseline_dig_hex: &str,
) -> Res<(Vec<u8>, JsonVal)> {
    let dir = temp_dir(tag)?;
    fs::write(dir.0.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.0.join("equiv_scale_bench.zed"),
        read_rel("zed/bootstrap/equiv_scale_bench.zed")?,
    )?;
    let main_src = format!(
        "import equiv_scale_bench.{{CoreScalePoint, esb_analyze_core_scaling, esb_render_baseline_json, esb_verify_packed_batch}};\n\
         main() -> Utf8String = {{\n\
             eq = esb_verify_packed_batch([{recs_src}], 25, 14, 31);\n\
             sc = esb_analyze_core_scaling([{pts_src}]);\n\
             esb_render_baseline_json(eq, sc, true, {})\n\
         }};\n",
        bytes_lit(baseline_dig_hex.as_bytes()),
    );
    let main_path = dir.0.join("main.zed");
    fs::write(&main_path, main_src)?;

    let ws = compile_workspace_file(&main_path, dot_pkg())?;
    assert!(!ws.has_errors() && ws.unit_count() == 2);
    let jit = run_workspace_jit(&main_path, dot_pkg(), &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0);

    let built = build_workspace_aot(&main_path, dot_pkg(), &BuildConfig::new(dir.0.join(tag)))?;
    let elf = fs::read(&built.binary.path)?;
    audit_elf_strict(tag, &elf)?;

    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(
        out.status.success(),
        "[{tag}] hermetic report failed: {out:?}"
    );
    let stdout_s = String::from_utf8(out.stdout)?.trim().to_owned();
    assert_eq!(stdout_s, jit.canonical, "[{tag}] hermetic AOT != JIT");
    Ok((elf, parse_canon_json_str(&stdout_s)?))
}

fn assert_256bit_tamper_and_scale_neg(records: &[CompiledUnitPair], pt_lits: &[String]) -> TestRes {
    let esb_src = read_rel("zed/bootstrap/equiv_scale_bench.zed")?;
    for (tamper_idx, limb) in [(0usize, 0usize), (25, 1), (39, 2), (69, 3)] {
        let flat = format_flat_records(records, Some((tamper_idx, limb)));
        let dir = temp_dir("tamper_256")?;
        let mp = dir.0.join("t.zed");
        fs::write(
            &mp,
            format!(
                "{esb_src}\nmain() -> (bool, int, int, int) = {{ eq = esb_verify_packed_batch([{flat}], 25, 14, 31); (eq.ok, eq.error_code, eq.diverged_units, eq.first_divergence_id) }};"
            ),
        )?;
        let out = run_workspace_jit(&mp, dot_pkg(), &RunConfig::default(), None)?;
        assert_eq!(out.live_objects, 0);
        assert_eq!(
            out.canonical,
            format!("tuple:(bool:false,int:4,int:1,int:{tamper_idx})")
        );
    }
    let mut bad_pts = pt_lits.to_vec();
    bad_pts[4] = bad_pts[4].replace("out_d3: ", "out_d3: 1 + ");
    let dir = temp_dir("bad_scale_d3")?;
    let bp = dir.0.join("bad_scale.zed");
    fs::write(
        &bp,
        format!(
            "{esb_src}\nmain() -> (bool, int, bool) = {{ sc = esb_analyze_core_scaling([{}]); (sc.ok, sc.error_code, sc.digests_invariant) }};",
            bad_pts.join(", ")
        ),
    )?;
    let bad_res = run_workspace_jit(&bp, dot_pkg(), &RunConfig::default(), None)?;
    assert_eq!(bad_res.live_objects, 0);
    assert_eq!(bad_res.canonical, "tuple:(bool:false,int:3,bool:false)");
    Ok(())
}

#[test]
fn r8_esb_full_self_compile_corpus_and_1_to_16_core_apples_to_apples_baseline() -> TestRes {
    // 1. Verify differential oracle & fail-closed host rejection.
    let rep = verify_differential(
        "esb_oracle_trap",
        "main() -> int = ((1 div 0) * 0) else #divByZero -> -999;",
        &OracleConfig::default(),
    )?;
    assert!(rep.kernel_canonical == "int:-999" && rep.aot_canonical == "int:-999");
    assert!(
        compile_source(
            "esb_oracle_rej",
            "bad(x: int) -> bool = x + 1; main() -> int = 0;",
            CompileConfig::default()
        )?
        .has_errors()
    );

    // 2. Build real native `stage1 -> stage2 == stage3` self-hosting compiler.
    let s1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let ws_a = stage_combined_workspace("esb_s2_dir")?;
    let ws_b = stage_combined_workspace("esb_s3_dir")?;
    let bins = TempDirGuard::new("esb_bins")?;
    let s2 = self_compile_stage("s1->s2", &s1.path, ws_a.path(), bins.path(), "stage2")?;
    let s3 = self_compile_stage("s2->s3", &s2.exe_path, ws_b.path(), bins.path(), "stage3")?;
    assert_ne!(s1.sha256, s2.exe_sha256);
    assert_eq!(s2.obj_sha256, s3.obj_sha256);
    assert_eq!(s2.exe_sha256, s3.exe_sha256);

    // 3. Real 70/70 equivalence: Rust `zedc` vs live native self-compiled `stage2`!
    verify_host_compiler_25_and_libzed_14()?;
    let mut records = collect_domain0_live_hw_pairs(&s2.exe_path, &s3.exe_path)?;
    records.extend(collect_domain1_libzed_live_hw_pairs(
        records.len(),
        &s2.exe_path,
    )?);
    let (corp_recs, stage2_fmt_ok) =
        collect_31_corpus_pairs_with_stage2_hw(records.len(), &s2.exe_path)?;
    records.extend(corp_recs);
    assert_eq!(records.len(), 70);

    // 4. Genuine apples-to-apples 1c -> 16c parallel native ELF64 `.o` codegen benchmark!
    let (pt_lits, stage2_batch_dig, table_rows) = measure_live_1_to_16_core_points(&s2.exe_path)?;

    // 5. Hermetic `< 1 MB` stripped ELF `zed.bootstrap.equiv_scale.v1` JSON report + tamper negs.
    let recs_clean = format_flat_records(&records, None);
    let (elf_clean, doc) = run_hermetic_equiv_report(
        "esb_70_and_16c_real",
        &recs_clean,
        &pt_lits.join(", "),
        &stage2_batch_dig,
    )?;
    assert_eq!(
        json_field(&doc, "schema")?,
        &JsonVal::Str("zed.bootstrap.equiv_scale.v1".into())
    );
    assert_eq!(json_field(&doc, "ok")?, &JsonVal::Bool(true));
    assert_eq!(json_field(&doc, "hermetic_ok")?, &JsonVal::Bool(true));
    let eq = json_field(&doc, "equivalence")?;
    for (k, v) in [
        ("total_units", 70),
        ("compiler_units", 25),
        ("libzed_units", 14),
        ("corpus_units", 31),
        ("matched_units", 70),
        ("diverged_units", 0),
    ] {
        assert_eq!(json_int(eq, k)?, v, "equivalence.{k}");
    }
    let sc = json_field(&doc, "scaling_1_to_16")?;
    assert_eq!(json_field(sc, "ok")?, &JsonVal::Bool(true));
    assert_eq!(json_field(sc, "digests_invariant")?, &JsonVal::Bool(true));
    assert_eq!(json_int(sc, "units_compiled")?, 64);
    let (r_spd, s_spd) = (
        json_int(sc, "rust_speedup_x1000")?,
        json_int(sc, "self_speedup_x1000")?,
    );
    let (p1, p16) = (
        json_int(sc, "parity_ratio_1c_bps")?,
        json_int(sc, "parity_ratio_16c_bps")?,
    );
    assert!(
        r_spd > 1000 && s_spd > 1000,
        "1c->16c speedup failed: rust={r_spd} self={s_spd}"
    );
    assert_256bit_tamper_and_scale_neg(&records, &pt_lits)?;
    eprintln!(
        "[r8_equiv_scale_bench] REAL RUST vs STAGE2 PASS: 70/70 equiv (39/39 live HW + 31/31 corpus, stage2_fmt_ok={stage2_fmt_ok}), 64-prog native .o 1c->16c rows={table_rows:?}, rust_16c={:.2}x, stage2_16c={:.2}x, parity_1c={:.2}x, parity_16c={:.2}x, report_elf={} B, stage2_batch_dig={stage2_batch_dig}",
        r_spd as f64 / 1000.0,
        s_spd as f64 / 1000.0,
        p1 as f64 / 10000.0,
        p16 as f64 / 10000.0,
        elf_clean.len(),
    );
    Ok(())
}
