#![forbid(unsafe_code)]
//! End-to-end verification of `R9-00/libzed-pushdown`: all 8 zero-compiler-dep,
//! pure (`PortCaps = []`) push-down packages in `libzed/src/`:
//! `incremental`, `peg`, `fixpoint`, `egraph`, `tensor_ad`, `cache`,
//! `diff_patch`, and `json_rpc`, plus `libzed/tests/{pushdown_test,pushdown_bench}.zed`.
//!
//! Verifies:
//! 1. All 10 new `.zed` files are `<= 500` LOC, parse cleanly, format
//!    idempotently, have zero compiler/tooling/backend/capability-I/O imports,
//!    hold zero capability grants in `libzed/zed.manifest`, and pass hygiene.
//! 2. All 8 push-down modules check cleanly standalone AND all 8 integrated
//!    simultaneously (`pushdown_test.zed` -> `255`, `pushdown_bench.zed` ->
//!    all 8 scaling drivers `> 0`) in native Cranelift JIT with `0` warnings
//!    and `live_objects() == 0`.
//! 3. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols across `defined` &
//!    `undefined`, `0` debug bytes, `live_objects() == 0`,
//!    `max_check_executions <= 1`) across all 8 push-down packages.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, build_aot,
    compile_source, inspect_elf64, is_elf_magic, link_workspace_to_source,
    load_workspace_from_file, verify_differential, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::RtContext;
use zed_span::FileId;
use zed_syntax::{format_module, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

const PUSHDOWN_MODULES: [&str; 8] = [
    "algo/incremental",
    "algo/peg",
    "algo/fixpoint",
    "algo/egraph",
    "math/tensor_ad",
    "sys/cache",
    "algo/diff_patch",
    "proto/json_rpc",
];

const PUSHDOWN_TESTS: [&str; 2] = ["pushdown_test", "pushdown_bench"];

static ELF_SEQ: AtomicU64 = AtomicU64::new(0);

fn discover_libzed_root() -> Result<PathBuf, Box<dyn Error>> {
    if let Some(raw) = std::env::var_os("ZED_LIBZED_DIR") {
        let candidate = PathBuf::from(raw);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
        return Err(format!(
            "ZED_LIBZED_DIR `{}` does not contain `zed.manifest`",
            candidate.display()
        )
        .into());
    }
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in ["../../../libzed", "../../libzed"] {
        let candidate = manifest_dir.join(rel);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
    }
    Err("libzed root not found: set ZED_LIBZED_DIR or place `libzed/` beside workspace".into())
}

fn find_hygiene_violation(text: &str) -> Option<String> {
    let lower = text.to_ascii_lowercase();
    let sub_pairs: &[(&str, &str)] = &[
        ("/", "home/"),
        ("/", "users/"),
        ("zed-", "impl"),
        ("zed-dev-", "dag"),
        ("single source ", "of truth"),
        ("russian ", "doll"),
    ];
    for &(a, b) in sub_pairs {
        let pat = format!("{a}{b}");
        if lower.contains(&pat) {
            return Some(pat);
        }
    }
    let word_pairs: &[(&str, &str)] = &[
        ("go", "lden"),
        ("se", "am"),
        ("se", "ams"),
        ("ga", "te"),
        ("ga", "tes"),
        ("ga", "ted"),
        ("ga", "ting"),
        ("leve", "rage"),
        ("leve", "raged"),
        ("leve", "raging"),
        ("guard", "rail"),
        ("guard", "rails"),
        ("fall", "back"),
        ("open", "ai"),
        ("anth", "ropic"),
        ("clau", "de"),
        ("gemi", "ni"),
        ("cod", "ex"),
        ("op", "us"),
        ("son", "net"),
        ("fa", "ble"),
        ("car", "bon"),
        ("as", "tra"),
        ("g", "pt"),
    ];
    let banned: Vec<String> = word_pairs.iter().map(|(a, b)| format!("{a}{b}")).collect();
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        for word in &banned {
            if tok == word {
                return Some(word.clone());
            }
        }
    }
    None
}

fn link_entry_with_main(entry: &Path, main_suffix: &str) -> Result<String, Box<dyn Error>> {
    let ws = load_workspace_from_file(entry, &PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "workspace load errors for {}: {:?}",
        entry.display(),
        ws.diagnostics
    );
    let mut linked = link_workspace_to_source(&ws);
    if !linked.ends_with('\n') {
        linked.push('\n');
    }
    linked.push_str(main_suffix);
    Ok(linked)
}

fn run_jit_entry_int(tag: &str, linked_source: &str) -> Result<i64, Box<dyn Error>> {
    let unit = compile_source(
        &format!("{tag}.zed"),
        linked_source,
        CompileConfig::default(),
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.is_empty(),
        "{tag} compile diagnostics:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::default();
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0, "{tag}: leaked runtime objects");
    match &val {
        Value::Int(n) => n
            .to_i64()
            .ok_or_else(|| format!("{tag}: int out of range: {n}").into()),
        other => Err(format!("{tag}: expected Int, got {other:?}").into()),
    }
}

fn verify_4way_and_elf(
    tag: &str,
    linked_source: &str,
    expected_canonical: &str,
) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential(tag, linked_source, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE JIT"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE JIT != post-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE JIT != AOT"
    );
    assert_eq!(
        rep.aot_canonical, expected_canonical,
        "{tag}: unexpected canonical result"
    );
    assert!(
        rep.max_check_executions <= 1,
        "{tag}: duplicate checker execution ({})",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        rep.aot_size_bytes
    );

    let unit = compile_source(
        &format!("{tag}.zed"),
        linked_source,
        CompileConfig::default(),
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.is_empty(),
        "{tag} compile diagnostics:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let seq = ELF_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_path = std::env::temp_dir().join(format!(
        "zed-r9-pushdown-elf-{tag}-{}-{seq}",
        std::process::id()
    ));
    let mut cfg = BuildConfig::new(out_path.clone());
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&out_path)?;
    let _ = fs::remove_file(&out_path);

    assert!(is_elf_magic(&bytes), "{tag}: invalid ELF magic");
    assert!(
        built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: built ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        built.binary.size_bytes
    );
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped ELF kept debug sections"
    );
    for sym in elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for &banned in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(banned),
                "{tag}: stripped ELF leaked compiler symbol `{sym}` (`{banned}`)"
            );
        }
    }
    Ok(built.binary.size_bytes)
}

#[test]
fn r9_pushdown_modules_loc_format_zero_compiler_deps_pure_caps_and_hygiene() -> TestRes {
    let libzed = discover_libzed_root()?;
    let mut all_paths = Vec::new();
    for m in PUSHDOWN_MODULES {
        all_paths.push((format!("src/{m}.zed"), true));
    }
    for t in PUSHDOWN_TESTS {
        all_paths.push((format!("tests/{t}.zed"), false));
    }
    for (rel, is_src) in &all_paths {
        let text = fs::read_to_string(libzed.join(rel))?;
        let loc = text.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC budget ({loc})");
        if let Some(hit) = find_hygiene_violation(&text) {
            return Err(format!("{rel}: hygiene violation `{hit}`").into());
        }
        for line in text.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("import ") {
                assert!(
                    !trimmed.contains("compiler")
                        && !trimmed.contains("tooling")
                        && !trimmed.contains("backend"),
                    "{rel}: forbidden compiler/tooling/backend import `{trimmed}`"
                );
                if *is_src {
                    assert!(
                        !trimmed.contains("src.sys.fs")
                            && !trimmed.contains("src.sys.proc")
                            && !trimmed.contains("src.text.log")
                            && !trimmed.contains("src.fs")
                            && !trimmed.contains("src.proc")
                            && !trimmed.contains("src.log"),
                        "{rel}: pure pushdown module must not import capability I/O `{trimmed}`"
                    );
                }
            }
        }
        let mut i1 = Interner::new();
        let parsed = parse_module(FileId(0), &text, &mut i1);
        assert!(parsed.errors.is_empty(), "{rel} parse: {:?}", parsed.errors);
        let fmt1 = format_module(&parsed.arena, &i1, &parsed.top_decls);
        let mut i2 = Interner::new();
        let parsed2 = parse_module(FileId(1), &fmt1, &mut i2);
        assert!(
            parsed2.errors.is_empty(),
            "{rel} fmt parse: {:?}",
            parsed2.errors
        );
        assert_eq!(fmt1, format_module(&parsed2.arena, &i2, &parsed2.top_decls));
    }

    let ws = load_workspace_from_file(
        &libzed.join("tests/pushdown_test.zed"),
        &PackageConfig::default(),
    )?;
    assert!(
        !ws.has_errors(),
        "pushdown_test.zed workspace load errors: {:?}",
        ws.diagnostics
    );
    let manifest = ws.manifest.as_ref().ok_or("missing zed.manifest")?;
    for m in PUSHDOWN_MODULES {
        let mut segs = vec!["src".to_owned()];
        segs.extend(m.split('/').map(str::to_owned));
        let caps = manifest.granted_for_unit(&segs);
        assert!(
            caps.is_empty(),
            "push-down module `{}` must have PortCaps = [], found {caps:?}",
            segs.join(".")
        );
    }
    for m in PUSHDOWN_MODULES {
        let linked =
            link_entry_with_main(&libzed.join(format!("src/{m}.zed")), "main() -> int = 1;\n")?;
        let unit = compile_source(
            &format!("standalone_{}.zed", m.replace('/', "_")),
            &linked,
            CompileConfig::default(),
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "src/{m}.zed standalone diagnostics:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    Ok(())
}

#[test]
fn r9_pushdown_all_8_integrated_jit_and_bench_smoke() -> TestRes {
    let libzed = discover_libzed_root()?;
    let linked_test = link_entry_with_main(
        &libzed.join("tests/pushdown_test.zed"),
        "main() -> int = test_all_8_pushdown_integrated();\n",
    )?;
    let mask = run_jit_entry_int("all_8_pushdown_jit", &linked_test)?;
    assert_eq!(
        mask, 255,
        "expected all 8 push-down suites passing (mask 255), got {mask}"
    );

    let bench_smoke = concat!(
        "main() -> int = {\n",
        "    local a = bench_inc_plan_linear(16);\n",
        "    local b = bench_inc_early_cutoff_o1(bench_inc_build_fixture(16));\n",
        "    local c = bench_egraph_linear(8);\n",
        "    local d = bench_fixpoint_wto_linear(16);\n",
        "    local e = bench_diff_patch_linear(16);\n",
        "    local f = bench_peg_ad_rpc_linear(16);\n",
        "    local g = bench_cache_get_o1_expect_zero(bench_cache_build_fixture(32), 7);\n",
        "    local h = bench_o1_policies_expect_zero(100);\n",
        "    if a > 0 && b > 0 && c > 0 && d > 0 && e > 0 && f > 0 && g > 0 && h > 0 { 1 } else { 0 }\n",
        "};\n",
    );
    let linked_bench = link_entry_with_main(&libzed.join("tests/pushdown_bench.zed"), bench_smoke)?;
    let ok = run_jit_entry_int("pushdown_bench_smoke", &linked_bench)?;
    assert_eq!(ok, 1, "one or more pushdown scaling drivers returned <= 0");
    Ok(())
}

#[test]
fn r9_pushdown_8_packages_4way_differential_parity_and_elf_audit() -> TestRes {
    let libzed = discover_libzed_root()?;
    let checks: [(&str, &str, &str); 8] = [
        (
            "algo/incremental",
            r#"main() -> int = {
    local d = inc_dag_build(3, [0, 1], [1, 2], [20, 0, 0], [0, 4, 1], [0, 10, 5], [3, 0, 0], [false, false, true]);
    match d {
        #invalidDag -> -1, #cyclic -> -2,
        dag -> match inc_eval_wave_cutoff(dag, 0, 25) {
            #invalidNode -> -3,
            pr -> pr[1].evaluated * 100 + pr[1].cutoffs * 10 + (inc_plan_strata(pr[0])[2] else #outOfBounds -> 0)
        }
    }
};
"#,
            "int:214",
        ),
        (
            "algo/peg",
            r#"main() -> int =
    match peg_compile_rules([peg_op_range(), peg_op_lit(), peg_op_seq(), peg_op_star(), peg_op_seq()], [48, 43, 1, 2, 0], [57, 0, 0, 0, 3]) {
        #invalidGrammar -> -1,
        g -> match peg_parse_left_rec(g, 0, 43, [49, 43, 50, 43, 51]) {
            #parseError -> -2,
            pr -> pr[0] * 10 + pr[1] + (if peg_verify_roundtrip(g, 4, [[49], [50]], 43) { 100 } else { 0 })
        }
    };
"#,
            "int:153",
        ),
        (
            "algo/fixpoint",
            r#"main() -> int = {
    local s = scalar_from_range_mod(1, 10, 0, 3);
    local u0 = utvpi_new(2);
    local u1 = utvpi_add_unit_two_var(u0, 0, 1, 0, 1, 1) else #invalidVar -> u0;
    local u2 = utvpi_add_unit_two_var(u1, 0, -1, 0, -1, -1) else #invalidVar -> u1;
    local inf = match utvpi_check_feasible(u2, 8) { #infeasible -> 10, _ -> 0 };
    local fp = match wto_solve_edges(3, [0, 1, 2], [1, 2, 1], 0, 0, 0, [0, 1, 0], 2, 16) {
        #invalidCfg -> 0, r -> if r.converged { 100 } else { 0 }
    };
    fp + inf + (if !scalar_is_empty(s) { 1 } else { 0 })
};
"#,
            "int:111",
        ),
        (
            "algo/egraph",
            r#"main() -> int = {
    local eg0 = eg_new(16);
    local rx = eg_add_node(eg0, eg_op_var(), -1, -1, 7);
    local r1 = eg_add_node(rx[0], eg_op_const(), -1, -1, 1);
    local rm = eg_add_node(r1[0], eg_op_mul(), rx[1], r1[1], 0);
    local sat = eg_saturate_bounded(rm[0], 3);
    local best = match eg_extract_acyclic(sat, rm[1], [1, 1, 5, 10, 2]) {
        #invalidClass -> -1, p -> p.best_val
    };
    local ok = if eg_verify_proof_cert(ProofForestCert(step_kinds: [1], step_a: [1], step_b: [2], step_aux: [2], goal_lhs: 1, goal_rhs: 2)) { 100 } else { 0 };
    ok + best
};
"#,
            "int:107",
        ),
        (
            "math/tensor_ad",
            r#"main() -> int = {
    local sw = if swizzle_verify_bijective(SwizzleSpec(bits: 2, base: 2, shift: 2), 64) { 100 } else { 0 };
    local ix = ad_tape_input(ad_tape_new(), 3.0);
    local sq = ad_tape_square(ix[0], ix[1]);
    local g = match ad_tape_vjp_reverse(sq[0], sq[1], 1.0) {
        #invalidTape -> 0, #notDifferentiable -> 0,
        adj -> if (adj[ix[1]] else #outOfBounds -> 0.0) == 6.0 { 6 } else { 0 }
    };
    local rv = match revolve_plan_schedule(50, 4) { #invalidRevolve -> 0, p -> p.peak_snaps_used * 10 };
    sw + rv + g
};
"#,
            "int:146",
        ),
        (
            "sys/cache",
            r#"main() -> int = {
    local c1 = flat_cache_insert(flat_cache_new(8), 11, 22, 77);
    local hit = flat_cache_get_o1(c1, 11, 22);
    local lp = lru_cache_put(lru_cache_new(64), 1, 9, 32);
    local rp = rc_cache_insert(rc_cache_new(), 5, 16);
    local sw = rc_cache_sweep_zero(rc_cache_release(rp[0], rp[1]));
    hit + lp[0].live_count * 100 + sw[1] * 10
};
"#,
            "int:187",
        ),
        (
            "algo/diff_patch",
            r#"main() -> int = {
    local sd = match semantic_diff_snapshots([1, 2], [10, 20], [1, 3], [10, 30]) {
        #unsortedSnapshot -> 0, r -> r.added * 100 + r.removed * 10 + r.unchanged
    };
    local base = [97, 98, 99];
    local p = match apply_patch_atomic(base, patch_hash_bytes(base), [PatchHunk(start: 1, end: 2, replacement: [88])]) {
        #staleHash -> 0, #overlapConflict -> 0, #outOfBounds -> 0, out -> out.len
    };
    sd * 10 + p
};
"#,
            "int:1113",
        ),
        (
            "proto/json_rpc",
            r#"main() -> int = {
    local body = [123, 34, 97, 34, 58, 49, 125];
    local fr = rpc_encode_frame(body);
    local ok = match rpc_decode_frame(fr, 256, 8) {
        #malformedHeader -> 0, #frameTooLarge -> 0, #truncatedFrame -> 0,
        #invalidJson -> 0, #nestingTooDeep -> 0, f -> f.content_length * 10 + f.summary.root_kind
    };
    local bad = match json_parse_strict([48, 49], 8) { #invalidJson -> 100, _ -> 0 };
    bad + ok
};
"#,
            "int:176",
        ),
    ];

    let mut summary = Vec::new();
    for (pkg, main_src, want) in checks {
        let linked = link_entry_with_main(&libzed.join(format!("src/{pkg}.zed")), main_src)?;
        let tag = pkg.replace('/', "_");
        let sz = verify_4way_and_elf(&tag, &linked, want)?;
        summary.push(format!("{pkg}={sz} B"));
    }
    println!(
        "[r9_libzed_pushdown] 8/8 4-way stripped ELFs (0 compiler syms, < {MAX_STANDALONE_AOT_BYTES} B): {}",
        summary.join(", ")
    );
    Ok(())
}
