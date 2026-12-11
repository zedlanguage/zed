//! End-to-end `R8-00/libzed-verify` bootstrap standard library verification suite:
//!
//! 1. Validates `libzed/zed.manifest` least-privilege capability grants,
//!    exhaustive 22-crate Layer-0..Layer-5 coverage in `docs/bootstrap_manifest.md`,
//!    and strict public hygiene across every file in `libzed`.
//! 2. Checks all 14 `src/*.zed` modules and all 5 `tests/*.zed` suites under
//!    `zed-driver` (`CheckConfig::default()` uniform 4-form blocks, 0 errors,
//!    0 warnings, `max_check_executions == 1`) and executes every JIT unit test
//!    with verified `live_objects() == 0`.
//! 3. Proves full 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//!    Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//!    `live_objects() == 0`) over linked multi-unit `libzed` suites covering all
//!    14 bootstrap modules.
//!
//! Locates `libzed` via `ZED_LIBZED_DIR` or sibling `../libzed` relative to the
//! repository root (zero hardcoded user-directory paths).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{AotOutputMode, JitConfig, JitModule, OptLevel};
use zed_diag::Severity;
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig, build_aot,
    compile_source_with_mode, compile_workspace_file, derive_workspace_runtime_policy,
    inspect_elf64, is_elf_magic, link_workspace_to_source, load_workspace_from_file,
    run_tests_file, verify_differential_with_mode,
};
use zed_hash::{Hasher, SplitMix64, fnv1a_64};
use zed_resolve::Capability;
use zed_rt::RtContext;
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

const LIBZED_SRC_MODULES: &[&str] = &[
    "core/brand",
    "sys/cli",
    "codec/base",
    "text/diag",
    "core/ds",
    "sys/fs",
    "algo/graph",
    "core/hash",
    "core/intern",
    "text/log",
    "math/num",
    "sys/parallel",
    "sys/proc",
    "text/text",
];

const LIBZED_TEST_SUITES: &[&str] = &[
    "all_test",
    "bench_drivers",
    "ds_math_test",
    "io_sys_test",
    "text_diag_test",
];

const ALL_22_RUST_CRATES: &[&str] = &[
    "xtask",
    "zed-benchkit",
    "zed-check",
    "zed-codegen",
    "zed-diag",
    "zed-domains",
    "zed-driver",
    "zed-ds",
    "zed-hash",
    "zed-intern",
    "zed-kernel",
    "zed-num",
    "zed-opt",
    "zed-resolve",
    "zed-rt",
    "zed-span",
    "zed-stage",
    "zed-syntax",
    "zed-types",
    "zed-verify",
    "zed-zir",
    "zedc",
];

const FORBIDDEN_COMPILER_SYM_PREFIXES: &[&str] = &[
    "zed_driver",
    "zed_check",
    "zed_syntax",
    "zed_resolve",
    "zed_stage",
    "zed_opt",
    "zed_verify",
    "zed_kernel",
    "zed_codegen",
    "cranelift",
];

static ELF_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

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
    Err(
        "libzed root not found: set ZED_LIBZED_DIR or check out `libzed/` beside the workspace"
            .into(),
    )
}

fn collect_libzed_text_files(root: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut files = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let mut entries: Vec<PathBuf> = fs::read_dir(&dir)?
            .filter_map(|e| e.ok().map(|entry| entry.path()))
            .collect();
        entries.sort();
        for path in entries {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if path.is_dir() {
                if name != ".git" && name != "build" && name != "target" {
                    stack.push(path);
                }
            } else if matches!(
                path.extension().and_then(|e| e.to_str()),
                Some("zed" | "md" | "manifest")
            ) {
                files.push(path);
            }
        }
    }
    files.sort();
    Ok(files)
}

fn is_bootstrap_corpus_file(root: &Path, path: &Path) -> bool {
    let Ok(rel) = path.strip_prefix(root) else {
        return false;
    };
    let s = rel.to_string_lossy();
    if s == "zed.manifest" || s.starts_with("docs/") {
        return true;
    }
    if LIBZED_SRC_MODULES
        .iter()
        .any(|m| s == format!("src/{m}.zed") || s.starts_with(&format!("src/{m}/")))
    {
        return true;
    }
    LIBZED_TEST_SUITES
        .iter()
        .any(|t| s == format!("tests/{t}.zed"))
}

fn find_hygiene_violation(text: &str, check_prose_style: bool) -> Option<String> {
    let lower = text.to_ascii_lowercase();
    // Assemble forbidden patterns dynamically so this test file stays free of
    // literal banned prose terms and private-path prefixes.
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
    let hard_word_pairs: &[(&str, &str)] = &[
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
    let style_word_pairs: &[(&str, &str)] = &[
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
    ];
    let mut banned_words: Vec<String> = hard_word_pairs
        .iter()
        .map(|(a, b)| format!("{a}{b}"))
        .collect();
    if check_prose_style {
        banned_words.extend(style_word_pairs.iter().map(|(a, b)| format!("{a}{b}")));
    }
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        for word in &banned_words {
            if tok == word {
                return Some(word.clone());
            }
        }
    }
    None
}

fn link_libzed_entry_with_main(
    entry_path: &Path,
    main_suffix: &str,
) -> Result<(String, SyntaxMode), Box<dyn Error>> {
    let ws = load_workspace_from_file(entry_path, &PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "workspace load errors for {}: {:?}",
        entry_path.display(),
        ws.diagnostics
    );
    let mut linked = link_workspace_to_source(&ws);
    if !linked.ends_with('\n') {
        linked.push('\n');
    }
    linked.push_str(main_suffix);
    Ok((linked, ws.syntax_mode))
}

fn assert_stripped_elf_clean(tag: &str, linked_source: &str, mode: SyntaxMode) -> TestRes {
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        linked_source,
        zed_driver::CompileConfig::default(),
        mode,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors for {tag}: {:?}",
        unit.diagnostics
    );
    let seq = ELF_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_path = std::env::temp_dir().join(format!(
        "zed-r8-libzed-elf-{tag}-{}-{seq}",
        std::process::id()
    ));
    let mut build_cfg = BuildConfig::new(out_path.clone());
    build_cfg.emit_dwarf = false;
    let build_res = build_aot(&unit, &build_cfg);
    let built = match build_res {
        Ok(b) => b,
        Err(err) => {
            let _ = fs::remove_file(&out_path);
            return Err(Box::new(err));
        }
    };
    let bytes = fs::read(&out_path)?;
    let _ = fs::remove_file(&out_path);

    assert!(is_elf_magic(&bytes), "{tag}: AOT output is not valid ELF");
    assert!(
        built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        built.binary.size_bytes
    );
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped ELF kept debug sections"
    );
    for sym_name in elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf.undefined.iter().map(String::as_str))
    {
        let lower = sym_name.to_ascii_lowercase();
        for &prefix in FORBIDDEN_COMPILER_SYM_PREFIXES {
            assert!(
                !lower.contains(prefix),
                "{tag}: stripped AOT ELF leaked compiler symbol `{sym_name}` matching `{prefix}`"
            );
        }
    }
    Ok(())
}

fn verify_group_4way_and_elf(
    tag: &str,
    entry_path: &Path,
    main_suffix: &str,
    expected_canonical: &str,
    oracle_cfg: &OracleConfig,
) -> Result<u64, Box<dyn Error>> {
    let (linked, mode) = link_libzed_entry_with_main(entry_path, main_suffix)?;
    let rep = verify_differential_with_mode(tag, &linked, oracle_cfg, mode)?;
    assert_eq!(
        rep.max_check_executions, 1,
        "{tag}: duplicate checker execution"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        rep.aot_size_bytes
    );
    assert_eq!(
        rep.aot_canonical, expected_canonical,
        "{tag}: canonical output mismatch"
    );
    assert_stripped_elf_clean(&format!("{tag}_elf"), &linked, mode)?;
    Ok(rep.aot_size_bytes)
}

#[test]
fn r8_libzed_manifest_inventory_and_public_hygiene() -> TestRes {
    let root = discover_libzed_root()?;
    let all_test = root.join("tests/all_test.zed");
    let ws = load_workspace_from_file(&all_test, &PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "workspace errors loading all_test.zed: {:?}",
        ws.diagnostics
    );
    assert!(
        ws.units.len() > LIBZED_SRC_MODULES.len(),
        "expected > {} loaded units in all_test.zed, got {}",
        LIBZED_SRC_MODULES.len(),
        ws.units.len()
    );
    for &mod_name in LIBZED_SRC_MODULES {
        let dotted = format!("src.{}", mod_name.replace('/', "."));
        assert!(
            ws.units.iter().any(|u| u.dotted == dotted),
            "all_test.zed did not load required core module `{dotted}`"
        );
    }
    let manifest = ws.manifest.as_ref().ok_or("missing parsed zed.manifest")?;
    assert_eq!(manifest.version.as_deref(), Some("0.1.0"));
    assert_eq!(manifest.compiler.as_deref(), Some("0.1.0"));
    assert_eq!(manifest.cprefix.as_deref(), Some("libzed"));

    let fs_caps = manifest.granted_for_unit(&["src".to_owned(), "sys".to_owned(), "fs".to_owned()]);
    assert!(fs_caps.contains(&Capability::Named("fs".to_owned())));
    assert_eq!(fs_caps.len(), 1);

    let proc_caps =
        manifest.granted_for_unit(&["src".to_owned(), "sys".to_owned(), "proc".to_owned()]);
    assert!(proc_caps.contains(&Capability::Named("proc".to_owned())));
    assert!(proc_caps.contains(&Capability::Named("env".to_owned())));
    assert_eq!(proc_caps.len(), 2);

    let log_caps =
        manifest.granted_for_unit(&["src".to_owned(), "text".to_owned(), "log".to_owned()]);
    assert!(log_caps.contains(&Capability::Named("stdio".to_owned())));
    assert!(log_caps.contains(&Capability::Named("clock".to_owned())));
    assert!(
        log_caps.iter().all(|c| {
            matches!(c, Capability::Named(n) if matches!(n.as_str(), "stdio" | "clock" | "log"))
        }),
        "unexpected log capability grants: {log_caps:?}"
    );

    for &(dom, pure_mod) in &[
        ("core", "brand"),
        ("sys", "cli"),
        ("codec", "base"),
        ("text", "diag"),
        ("core", "ds"),
        ("algo", "graph"),
        ("core", "hash"),
        ("core", "intern"),
        ("math", "num"),
        ("sys", "parallel"),
        ("text", "text"),
    ] {
        let caps =
            manifest.granted_for_unit(&["src".to_owned(), dom.to_owned(), pure_mod.to_owned()]);
        assert!(
            caps.is_empty(),
            "pure module src.{dom}.{pure_mod} must have zero capability grants, found {caps:?}"
        );
    }
    // Zero flat top-level `.zed` modules remain directly in `libzed/src/`.
    let flat_top: Vec<_> = fs::read_dir(root.join("src"))?
        .filter_map(Result::ok)
        .filter(|e| {
            e.path().is_file() && e.path().extension().and_then(|x| x.to_str()) == Some("zed")
        })
        .collect();
    assert!(
        flat_top.is_empty(),
        "expected zero flat top-level libzed/src/*.zed files, found {flat_top:?}"
    );

    let manifest_doc = fs::read_to_string(root.join("docs/bootstrap_manifest.md"))?;
    for &crate_name in ALL_22_RUST_CRATES {
        assert!(
            manifest_doc.contains(crate_name),
            "docs/bootstrap_manifest.md missing crate `{crate_name}`"
        );
    }
    for &mod_name in LIBZED_SRC_MODULES {
        let expected = format!("src/{mod_name}.zed");
        assert!(
            manifest_doc.contains(&expected),
            "docs/bootstrap_manifest.md missing module `{expected}`"
        );
    }
    assert!(manifest_doc.contains("zed/prelude/"));
    assert!(manifest_doc.contains("FrankenTorch"));

    let text_files = collect_libzed_text_files(&root)?;
    assert!(
        text_files.len() >= 21,
        "expected >= 21 libzed files, found {}",
        text_files.len()
    );
    for path in text_files {
        let content = fs::read_to_string(&path)?;
        if let Some(hit) = find_hygiene_violation(&content, is_bootstrap_corpus_file(&root, &path))
        {
            return Err(format!("public hygiene violation `{hit}` in `{}`", path.display()).into());
        }
    }
    Ok(())
}

#[test]
fn r8_libzed_all_19_files_check_zero_warnings_and_jit_pass() -> TestRes {
    let root = discover_libzed_root()?;
    let mut files = Vec::with_capacity(LIBZED_SRC_MODULES.len() + LIBZED_TEST_SUITES.len());
    for &m in LIBZED_SRC_MODULES {
        files.push(root.join("src").join(format!("{m}.zed")));
    }
    for &t in LIBZED_TEST_SUITES {
        files.push(root.join("tests").join(format!("{t}.zed")));
    }

    let mut total_jit_passed = 0usize;
    for path in &files {
        let cw = compile_workspace_file(path, PackageConfig::default())?;
        assert!(
            !cw.has_errors(),
            "check errors in {}:\n{}",
            path.display(),
            cw.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let warn_cnt = cw
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        assert_eq!(
            warn_cnt,
            0,
            "unexpected warnings in {}:\n{}",
            path.display(),
            cw.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let compiled = cw.require_compiled()?;
        assert_eq!(
            compiled.metrics().max_check_executions,
            1,
            "{}: duplicate checker execution",
            path.display()
        );

        let report = run_tests_file(path, &RunConfig::default())?;
        assert_eq!(
            report.failed,
            0,
            "JIT test failures in {}: {:?}",
            path.display(),
            report.cases
        );
        assert!(
            report.passed >= 1,
            "expected >= 1 JIT test in {}",
            path.display()
        );
        total_jit_passed += report.passed;
    }
    assert!(
        total_jit_passed >= 45,
        "expected >= 45 JIT tests across all 19 libzed files, got {total_jit_passed}"
    );
    Ok(())
}

#[test]
fn r8_libzed_4way_differential_parity_all_14_modules_and_elf_audit() -> TestRes {
    let root = discover_libzed_root()?;
    let oracle_cfg = OracleConfig::default();

    // 1. `brand` + `ds` (nominal indices, flat arenas, dense map, 60-bit bitset, union-find, radix sort clamp).
    let brand_ds_sz = verify_group_4way_and_elf(
        "r8_libzed_brand_ds",
        &root.join("src/core/ds.zed"),
        "main() -> (bool, bool, bool, bool) = {\n    ar = int_arena_push(int_arena_new(), 77);\n    bs = bitset_set(bitset_new(128), 61);\n    uf = uf_union(uf_new(4), 0, 2);\n    rp = radix_sort_pairs([20, 10, 30], [1, 2]);\n    ((int_arena_get(ar[0], ar[1]) else #outOfBounds -> 0) == 77, bitset_test(bs, 61) && bitset_count(bs) == 1, uf_connected(uf[0], 0, 2), rp[0].len == 2 && rp[1].len == 2)\n};\n",
        "tuple:(bool:true,bool:true,bool:true,bool:true)",
        &oracle_cfg,
    )?;

    // 2. `graph` (CSR, Tarjan SCC, Bourdoncle WTO, Cooper-Harvey-Kennedy dominators + DF dedup, shortest cycle).
    let graph_sz = verify_group_4way_and_elf(
        "r8_libzed_graph",
        &root.join("src/algo/graph.zed"),
        "main() -> (int, int, int, int) = {\n    cyc = digraph_from_edges(4, [0, 1, 2, 2], [1, 2, 1, 3]);\n    scc = tarjan_scc(cyc);\n    wto = bourdoncle_wto(cyc, 0);\n    dia = digraph_from_edges(6, [0, 0, 1, 1, 3, 4, 2], [1, 2, 3, 4, 5, 5, 5]);\n    dom = compute_dominators(dia, 0);\n    (scc.comp_count, wto.len, dom_frontier(dom, 1).len, shortest_cycle(cyc).len)\n};\n",
        "tuple:(int:3,int:5,int:1,int:2)",
        &oracle_cfg,
    )?;

    // 3. `num` (exact gcd/pow_mod negative-exp fail-closed, total f64 order -0.0 < +0.0, broadcast [0]x[1]->[0]).
    let num_sz = verify_group_4way_and_elf(
        "r8_libzed_num",
        &root.join("src/math/num.zed"),
        "main() -> (int, bool, bool, bool) = {\n    neg_ok = match pow_mod(2, -1, 7) { #negativeExponent -> true, _ -> false };\n    zero_ok = match broadcast_shapes(shape_new([0]), shape_new([1])) { #shapeMismatch -> false, sh -> sh.dims.len == 1 && (sh.dims[0] else #outOfBounds -> -1) == 0 };\n    ord_ok = match f64_total_cmp(-0.0, 0.0) { #lt -> true, _ -> false };\n    (gcd(48, 18), neg_ok, zero_ok, ord_ok)\n};\n",
        "tuple:(int:6,bool:true,bool:true,bool:true)",
        &oracle_cfg,
    )?;

    // 4. `hash` (official BLAKE3-256 vectors, domain separation, SplitMix64, FNV-1a, length-prefixed int).
    let hash_sz = verify_group_4way_and_elf(
        "r8_libzed_hash",
        &root.join("src/core/hash.zed"),
        "main() -> (Utf8String, Utf8String, bool, bool) = {\n    ha = hasher_finalize(hasher_write_int(hasher_new(#ast), 0));\n    hb = hasher_finalize(hasher_write_int(hasher_new(#ast), shl(1, 64)));\n    p1 = prng_next(prng_new(42));\n    p2 = prng_next(prng_new(42));\n    (blake3_hex_u8([]), blake3_hex_u8([97, 98, 99]), !digest_eq(ha, hb), p1[1] == p2[1])\n};\n",
        "tuple:(str:\"af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262\",str:\"6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85\",bool:true,bool:true)",
        &oracle_cfg,
    )?;

    // 5. `text` (RFC 3629 continuation guard, cross-file span_merge guard, O(log L) LineIndex).
    let text_sz = verify_group_4way_and_elf(
        "r8_libzed_text",
        &root.join("src/text/text.zed"),
        "main() -> (bool, int, int) = {\n    r0 = source_map_add(source_map_new(), \"a.zed\", [97, 10, 98, 10, 99]);\n    r1 = source_map_add(r0[0], \"b.zed\", [120]);\n    m = span_merge(span_new(r0[1], 2, 5), span_new(r1[1], 1, 9));\n    li = line_index_build([97, 10, 98, 10, 99]);\n    (utf8_is_cont(191) && !utf8_is_cont(192), span_len(m), line_index_col_at(li, [97, 10, 98, 10, 99], 3).line)\n};\n",
        "tuple:(bool:true,int:3,int:2)",
        &oracle_cfg,
    )?;

    // 6. `codec` (framed binary, hex, Base64, RFC 8259 JSON incl. surrogate rejection).
    let codec_sz = verify_group_4way_and_elf(
        "r8_libzed_codec",
        &root.join("src/codec/base.zed"),
        "main() -> (Utf8String, Utf8String, bool) = (hex_encode_u8([0, 171, 205]), base64_encode_u8([77]), json_escape_u8([233, 55296, 57343]) == \"\\\\u00e9\\\\ufffd\\\\ufffd\");\n",
        "tuple:(str:\"00abcd\",str:\"TQ==\",bool:true)",
        &oracle_cfg,
    )?;

    // 7. `intern` (arena string interner, SymSpell suggestions, bounded Damerau-Levenshtein).
    let intern_sz = verify_group_4way_and_elf(
        "r8_libzed_intern",
        &root.join("src/core/intern.zed"),
        "main() -> (bool, int, int) = {\n    r = interner_intern(interner_new(), \"compiler\");\n    sp = spelling_insert(spelling_new(), r[1], [99, 111, 109, 112, 105, 108, 101, 114]);\n    q = spelling_suggest(sp, [99, 111, 109, 112, 112, 105, 108, 101, 114], 1, 2);\n    ((interner_resolve(r[0], r[1]) else #outOfBounds -> \"\") == \"compiler\", q.len, damerau_levenshtein([97, 98], [98, 97], 2))\n};\n",
        "tuple:(bool:true,int:1,int:1)",
        &oracle_cfg,
    )?;

    // 8. `cli` (deterministic CLI parser + typo flag suggestion).
    let cli_sz = verify_group_4way_and_elf(
        "r8_libzed_cli",
        &root.join("src/sys/cli.zed"),
        "main() -> (bool, Utf8String) = {\n    spec = CommandSpec(name: \"tool\", summary: \"CLI\", flags: [FlagSpec(long_name: \"verbose\", short_name: \"v\", kind: #boolFlag, help: \"v\")], subcommands: [\"check\"]);\n    ok = match parse_cli(spec, [\"check\", \"--verbose\", \"a.zed\"]) { #unknownFlag(_, _) -> false, #missingValue(_) -> false, #unexpectedValue(_) -> false, #unknownCommand(_, _) -> false, p -> p.command == \"check\" && cli_has_flag(p, \"verbose\") };\n    (ok, suggest_flag_u8([[45, 45, 118, 101, 114, 98, 111, 115, 101]], [45, 45, 118, 101, 114, 98, 115, 111, 101]))\n};\n",
        "tuple:(bool:true,str:\"--verbose\")",
        &oracle_cfg,
    )?;

    // 9. `diag` (O(K+E) radix-sorted point-insertion fix planner + lone-surrogate sanitizer).
    let diag_sz = verify_group_4way_and_elf(
        "r8_libzed_diag",
        &root.join("src/text/diag.zed"),
        "main() -> (int, int, bool) = {\n    d0 = empty_doc();\n    sp0 = d0.primary_span;\n    d1 = d0 with { code = \"A\", repairs = [RepairOption(title: \"r1\", safety: #machineSafe, edits: [TextEdit(span: sp0, replacement: \";\")])] };\n    d2 = d0 with { code = \"B\", repairs = [RepairOption(title: \"r2\", safety: #machineSafe, edits: [TextEdit(span: sp0, replacement: \",\")])] };\n    bag = diag_bag_push(diag_bag_push(diag_bag_new(), d1), d2);\n    plan = build_fix_plan(bag, #machineSafe);\n    (plan.entries.len, plan.skipped_overlapping, sanitize_u8([131070, 55296, 57343]) == \"\\\\u{1fffe}\\\\u{fffd}\\\\u{fffd}\")\n};\n",
        "tuple:(int:1,int:1,bool:true)",
        &oracle_cfg,
    )?;

    // 10. `fs` + `proc` + `log` + `parallel` (capability paths/VFS/atomic stage, hermetic proc, bounded log, DAG waves/tree reductions).
    let io_sys_sz = verify_group_4way_and_elf(
        "r8_libzed_io_sys",
        &root.join("tests/io_sys_test.zed"),
        "main() -> (bool, bool, bool) = (test_fs_paths_and_atomic_stage(), test_proc_hermetic_and_caps(), test_log_and_parallel());\n",
        "tuple:(bool:true,bool:true,bool:true)",
        &oracle_cfg,
    )?;

    eprintln!(
        "[r8_libzed_verify] 10-group 4-way stripped ELFs (14/14 modules, 0 compiler syms, < {} B): brand_ds={} B, graph={} B, num={} B, hash={} B, text={} B, codec={} B, intern={} B, cli={} B, diag={} B, io_sys={} B",
        MAX_STANDALONE_AOT_BYTES,
        brand_ds_sz,
        graph_sz,
        num_sz,
        hash_sz,
        text_sz,
        codec_sz,
        intern_sz,
        cli_sz,
        diag_sz,
        io_sys_sz,
    );
    Ok(())
}

#[test]
fn r8_libzed_hash_exact_parity_against_rust_zed_hash() -> TestRes {
    let root = discover_libzed_root()?;
    let (linked, mode) = link_libzed_entry_with_main(
        &root.join("src/core/hash.zed"),
        r#"
probe_sm42_s1_hi() -> int = shr(prng_next(prng_new(42))[1], 32);
probe_sm42_s1_lo() -> int = bitAnd(prng_next(prng_new(42))[1], 4294967295);
probe_sm42_s2_hi() -> int = shr(prng_next(prng_next(prng_new(42))[0])[1], 32);
probe_sm42_s2_lo() -> int = bitAnd(prng_next(prng_next(prng_new(42))[0])[1], 4294967295);
probe_fnv_foobar_hi() -> int = shr(fnv1a_64_u8([102, 111, 111, 98, 97, 114]), 32);
probe_fnv_foobar_lo() -> int = bitAnd(fnv1a_64_u8([102, 111, 111, 98, 97, 114]), 4294967295);
probe_b3_multichunk_framed() -> Utf8String = {
    hdr = [0, 1, 0, 0, 0, 0, 0, 0, 0, 120, 9, 76, 4, 0, 0, 0, 0, 0, 0];
    msg = loop {
        initial i = 0;
        initial .acc = hdr;
        while i < 1100;
        acc' = acc.push(65);
        i' = i + 1;
    }.acc;
    blake3_hex_u8(msg)
};
probe_int_no_64bit_collision() -> bool = !digest_eq(
    hasher_finalize(hasher_write_int(hasher_new(#value), 0)),
    hasher_finalize(hasher_write_int(hasher_new(#value), shl(1, 64))),
);
"#,
    )?;
    let unit = compile_source_with_mode(
        "r8_libzed_hash_parity.zed",
        &linked,
        zed_driver::CompileConfig::default(),
        mode,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors: {}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &residual.residual_module,
        &residual.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;

    let call_i64 = |name: &str| -> Result<i64, Box<dyn Error>> {
        let sym = unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let mut ctx = RtContext::default();
        let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
        let v = out.as_raw_word().as_int().ok_or("expected int")?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        Ok(v)
    };
    let call_u64_pair = |hi_fn: &str, lo_fn: &str| -> Result<u64, Box<dyn Error>> {
        let hi = u64::try_from(call_i64(hi_fn)?)?;
        let lo = u64::try_from(call_i64(lo_fn)?)?;
        Ok((hi << 32) | lo)
    };

    let mut rust_rng = SplitMix64::new(42);
    assert_eq!(
        call_u64_pair("probe_sm42_s1_hi", "probe_sm42_s1_lo")?,
        rust_rng.next_u64()
    );
    assert_eq!(
        call_u64_pair("probe_sm42_s2_hi", "probe_sm42_s2_lo")?,
        rust_rng.next_u64()
    );
    assert_eq!(
        call_u64_pair("probe_fnv_foobar_hi", "probe_fnv_foobar_lo")?,
        fnv1a_64(b"foobar")
    );

    let mut rust_h = Hasher::with_domain("x");
    rust_h.write_bytes(&[b'A'; 1100]);
    let expected_hex = rust_h.finish().to_hex();
    let sym_b3 = unit
        .interner
        .get("probe_b3_multichunk_framed")
        .ok_or("missing probe_b3_multichunk_framed")?;
    let mut ctx = RtContext::default();
    let b3_out = jit.call_by_name_owned(sym_b3, &mut ctx, &[])?;
    let actual_hex = ctx.heap.inspect_rope_to_string(b3_out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(b3_out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(actual_hex, expected_hex);

    let sym_nc = unit
        .interner
        .get("probe_int_no_64bit_collision")
        .ok_or("missing probe_int_no_64bit_collision")?;
    let nc_out = jit.call_by_name_owned(sym_nc, &mut ctx, &[])?;
    assert_eq!(nc_out.as_raw_word().as_bool(), Some(true));
    ctx.heap.release(nc_out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r8_libzed_live_os_capability_ports_aot_and_pmu() -> TestRes {
    let root = discover_libzed_root()?;
    let live_entry = root.join("tests/io_sys_live.zed");
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let cw = compile_workspace_file(&live_entry, pkg_cfg)?;
    assert!(
        !cw.has_errors(),
        "io_sys_live compile errors: {:?}",
        cw.diagnostics
    );
    let policy = derive_workspace_runtime_policy(&cw);
    assert!(policy.from_manifest, "expected manifest-derived policy");

    let seq = ELF_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir().join(format!(
        "zed-r8-libzed-live-os-{}-{seq}",
        std::process::id()
    ));
    let scratch_dir = tmp_dir.join("stage");
    fs::create_dir_all(&scratch_dir)?;
    let scratch_str = scratch_dir
        .to_str()
        .ok_or("non-UTF8 scratch dir path")?
        .to_owned();
    let bin_path = tmp_dir.join("io_sys_live_bin");

    let mut caps = policy
        .port_caps
        .allow_read(&scratch_str)?
        .allow_write(&scratch_str)?;
    caps.stdout = true;
    let mut build_cfg = BuildConfig::new(bin_path.clone());
    build_cfg.emit_dwarf = false;
    build_cfg.port_caps = caps;
    build_cfg.main_limits = policy.main_limits;
    build_cfg.output_mode = AotOutputMode::ExitCode;

    let built = build_aot(cw.require_compiled()?, &build_cfg)?;
    let elf_bytes = fs::read(&bin_path)?;
    assert!(is_elf_magic(&elf_bytes), "io_sys_live is not ELF");
    assert!(
        built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "io_sys_live stripped ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        built.binary.size_bytes
    );
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0, "io_sys_live stripped ELF kept debug");
    for sym_name in elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf.undefined.iter().map(String::as_str))
    {
        let lower = sym_name.to_ascii_lowercase();
        for &prefix in FORBIDDEN_COMPILER_SYM_PREFIXES {
            assert!(
                !lower.contains(prefix),
                "io_sys_live ELF leaked compiler symbol `{sym_name}`"
            );
        }
    }

    // 1. Live granted OS execution: real fs write/exists/read/readdir/traversal-denial,
    //    real `/bin/echo` spawn + `/bin/sh` sandbox denial, real OS clock/log/stdout,
    //    and real 4-worker multicore `&&&`/`|||`.
    let out = Command::new(&bin_path).arg(&scratch_str).output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "io_sys_live failed with {:?}: stdout={stdout:?} stderr={stderr:?}",
        out.status.code()
    );
    assert!(
        stdout.contains("os-ports-verified"),
        "expected live OS log line on stdout, got: {stdout:?}"
    );
    let staged_file = scratch_dir.join("io_sys_live_stage.txt");
    assert_eq!(
        fs::read_to_string(&staged_file)?,
        "libzed-os-stage-verified"
    );
    assert!(
        !tmp_dir.join("outside_blocked.txt").exists(),
        "traversal probe must never create files outside scratch dir"
    );

    // 2. Live fail-closed OS denial: running with no scratch arg probes `/etc/hostname`
    //    (denied with `#permissionDenied`), while proc/clock/log/parallel still succeed.
    let out_denied = Command::new(&bin_path).output()?;
    assert!(
        out_denied.status.success(),
        "io_sys_live ungranted-path denial check failed: {:?}",
        out_denied.status.code()
    );

    let _ = fs::remove_dir_all(&tmp_dir);

    // 3. Also verify `libzed/tests/pmu_test.zed` passes cleanly under `zed-driver`.
    let pmu_report = run_tests_file(&root.join("tests/pmu_test.zed"), &RunConfig::default())?;
    assert!(
        pmu_report.passed > 0 && pmu_report.failed == 0,
        "libzed/tests/pmu_test.zed failed: {pmu_report:?}"
    );
    Ok(())
}
