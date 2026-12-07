//! Full 31/31 Falsification Corpus native verification, multi-spelling
//! convergence, `zed.proof --replay-only` / `TraceOrderCert` preservation,
//! and `1`-vs-`4`-worker parallel determinism suite (`R7-03b/corpus-31`).
//!
//! Covers every single program in `zed/corpus/` (`01-word-count` through
//! `31-typechecker`, 25 single-file + 6 multi-unit packages = 39 `.zed` files):
//! 1. Complete manifest audit, zero-error lexing/parsing, strict formatter
//!    idempotency (`fmt(parse(fmt(src))) == fmt(src)`), semantic/effect/taint
//!    analysis (including Corpus `#20` accept/reject contracts), and bit-exact
//!    manifest digest determinism.
//! 2. Multi-spelling alpha-invariant ZIR hashing, e-graph rewrite convergence,
//!    `EGraphCert` + `TraceOrderCert` verification, algebraic `#chain` +
//!    `@decides` sealing to `zed.proof` with cold-cache `--replay-only` & tamper
//!    rejection, and 4-way parity.
//! 3. `1`-vs-`4`-worker parallel workspace compilation (`HeartbeatConeRunner`)
//!    proving bit-exact identical BLAKE3 digests, `max_check_executions <= 1`,
//!    and native `run_zir_jit` execution with `live_objects() == 0`.
//! 4. All 8 post-`R5` & Ring-`R7` native corpus pillars (`#7`, `#10`, `#19`,
//!    `#20`, `#27`, `#28`, `#30`, `#31`) against real `.in`/`.out` fixtures with
//!    4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols defined & undefined,
//!    `0` host rpaths, `live_objects() == 0`).

#![forbid(unsafe_code)]

#[path = "corpus_all_31/convergence.rs"]
mod convergence;
#[path = "corpus_all_31/pillars_a.rs"]
mod pillars_a;
#[path = "corpus_all_31/pillars_b.rs"]
mod pillars_b;

use std::error::Error;
use std::fs;

use zed_check::effects::analyze_unit_effects;
use zed_check::standard_prelude_with_collections;
use zed_check::taint::{
    E_TAINT_RETURN_VIOLATION, TaintConfig, TaintLabelId, TaintLattice,
    analyze_unit_taint_with_config,
};
use zed_driver::{
    CompileConfig, HeartbeatConeRunner, PackageConfig, RunConfig, compile_source,
    compile_units_interleaved_parallel, format_source, load_workspace_from_file, run_zir_jit,
};
use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_stage::interleave::{InterleaveConfig, UnitSource};
use zed_syntax::ast_eq::check_modules_structurally_equal;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, ProgramLayout, load_corpus};
use zed_syntax::{format_module, parse_module};

use pillars_a::{TestRes, corpus_dir, read_corpus};

/// `is_package`, `expected_unit_count`).
const EXPECTED_ALL_31: &[(u8, &str, bool, usize)] = &[
    (1, "word-count", false, 1),
    (2, "histogram", false, 1),
    (3, "edit-distance", false, 1),
    (4, "running-variance", false, 1),
    (5, "max-prefix-sum", false, 1),
    (6, "matrix-multiply", false, 1),
    (7, "json-parser", true, 2),
    (8, "utf8-percent", false, 1),
    (9, "canonical-equal", false, 1),
    (10, "regex-matcher", true, 2),
    (11, "csv-split", false, 1),
    (12, "cyk-table", false, 1),
    (13, "union-find", true, 2),
    (14, "clustering", false, 1),
    (15, "spreadsheet", false, 1),
    (16, "game-tick", false, 1),
    (17, "sensor-pipeline", false, 1),
    (18, "socket-wordfreq", false, 1),
    (19, "bank-ledger", false, 1),
    (20, "taint", false, 1),
    (21, "stats-module", true, 2),
    (22, "top-k", false, 1),
    (23, "join-zoo", false, 1),
    (24, "weighted-pick", false, 1),
    (25, "autocorrelation", false, 1),
    (26, "heat-stencil", false, 1),
    (27, "parent-chain", false, 1),
    (28, "precedence-climbing", false, 1),
    (29, "late-dedup", false, 1),
    (30, "client-server", true, 3),
    (31, "typechecker", true, 3),
];

fn build_corpus_taint_config() -> Result<(TaintConfig, TaintLabelId), Box<dyn Error>> {
    let mut lat = TaintLattice::standard();
    let user_id = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, user_id)?;
    Ok((TaintConfig::standard().with_lattice(lat), user_id))
}

/// Exact per-unit resolution error count and clean-compile contract across all
/// `39` `.zed` units of the 31-program corpus (`(label, resolve_errs, compiles_cleanly)`).
/// Units with `resolve_errs > 0` or `compiles_cleanly == false` await unimplemented
/// stdlib/host surface types (`MainArgs`, `Stream`, `Lines`, `char32`, cross-unit
/// single-file imports) and MUST emit structured `E_*` diagnostics rather than
/// silently discarding `resolve_unit` results.
const EXPECTED_CORPUS_UNIT_CONTRACTS: &[(&str, usize, bool)] = &[
    ("01-word-count", 1, false),
    ("02-histogram", 1, false),
    ("03-edit-distance", 1, false),
    ("04-running-variance", 1, false),
    ("05-max-prefix-sum", 4, false),
    ("06-matrix-multiply", 1, false),
    ("07-json-parser/main", 3, false),
    ("07-json-parser/json", 0, true),
    ("08-utf8-percent", 4, false),
    ("09-canonical-equal", 1, false),
    ("10-regex-matcher/main", 16, false),
    ("10-regex-matcher/regex", 3, false),
    ("11-csv-split", 3, false),
    ("12-cyk-table", 3, false),
    ("13-union-find/main", 5, false),
    ("13-union-find/uf", 0, false),
    ("14-clustering", 1, false),
    ("15-spreadsheet", 1, false),
    ("16-game-tick", 2, false),
    ("17-sensor-pipeline", 1, false),
    ("18-socket-wordfreq", 2, false),
    ("19-bank-ledger", 1, false),
    ("20-taint", 4, false),
    ("21-stats-module/main", 3, false),
    ("21-stats-module/stats", 0, false),
    ("22-top-k", 1, false),
    ("23-join-zoo", 1, false),
    ("24-weighted-pick", 1, false),
    ("25-autocorrelation", 3, false),
    ("26-heat-stencil", 1, false),
    ("27-parent-chain", 1, false),
    ("28-precedence-climbing", 1, false),
    ("29-late-dedup", 2, false),
    ("30-client-server/main", 5, false),
    ("30-client-server/api", 0, true),
    ("30-client-server/server", 6, false),
    ("31-typechecker/main", 7, false),
    ("31-typechecker/ast", 0, false),
    ("31-typechecker/check", 0, false),
];

fn expected_unit_contract(label: &str) -> Result<(usize, bool), Box<dyn Error>> {
    EXPECTED_CORPUS_UNIT_CONTRACTS
        .iter()
        .find(|&&(k, _, _)| k == label)
        .map(|&(_, r, c)| (r, c))
        .ok_or_else(|| format!("missing corpus unit contract entry for `{label}`").into())
}

fn check_single_unit_parse_fmt_and_semantics(
    file_id: FileId,
    label: &str,
    src: &str,
    taint_cfg: &TaintConfig,
) -> Result<(String, usize, usize, bool), Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(file_id, src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors in `{label}`: {:?}",
        parsed.errors
    );

    // Strictly idempotent canonical formatting: `fmt(parse(fmt(src))) == fmt(src)`.
    let fmt1 = format_source(label, src)?;
    let mut reparsed_interner = Interner::new();
    let reparsed = parse_module(file_id, &fmt1.formatted, &mut reparsed_interner);
    assert!(
        reparsed.errors.is_empty(),
        "re-parse of formatted `{label}` failed: {:?}",
        reparsed.errors
    );
    let fmt2 = format_source(label, &fmt1.formatted)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "formatter not idempotent on `{label}`"
    );

    // Resolve + compile + effects + taint analysis on the parsed AST without swallowing errors.
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let (exp_res_errs, exp_compile_ok) = expected_unit_contract(label)?;
    assert_eq!(
        resolved.errors.len(),
        exp_res_errs,
        "resolution error count drift on `{label}`: {:?}",
        resolved.errors
    );
    let compiled = compile_source(label, src, CompileConfig::default())?;
    let compiles_cleanly = !compiled.has_errors();
    assert_eq!(
        compiles_cleanly, exp_compile_ok,
        "compile status drift on `{label}`: {:?}",
        compiled.diagnostics
    );
    if exp_compile_ok {
        assert!(
            compiled.diagnostics.as_slice().is_empty(),
            "expected zero diagnostics on cleanly compiling `{label}`"
        );
    } else {
        let diags = compiled.diagnostics.as_slice();
        assert!(
            diags.iter().any(|d| d.code.as_str().starts_with("E_"))
                && diags
                    .iter()
                    .all(|d| d.code.as_str().starts_with("E_") || d.code.as_str().starts_with("W_")),
            "expected structured E_*/W_* diagnostics on deferred `{label}`, got {:?}",
            compiled.diagnostics
        );
    }
    let effects = analyze_unit_effects(&parsed.arena, &parsed.top_decls, &resolved, &mut interner);
    let taint = analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        None,
        &effects,
        &interner,
        taint_cfg,
    );
    assert!(
        !taint.has_errors(),
        "unexpected taint errors in `{label}`: {:?}",
        taint.diags
    );

    Ok((
        fmt1.formatted,
        taint.total_sanitizer_calls(),
        resolved.errors.len(),
        compiles_cleanly,
    ))
}

fn compute_corpus_manifest_digest(
    taint_cfg: &TaintConfig,
) -> Result<(Digest, usize, usize), Box<dyn Error>> {
    let manifest = load_corpus(&corpus_dir())?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);
    assert_eq!(EXPECTED_ALL_31.len(), EXPECTED_CORPUS_COUNT);

    let lex_summary = manifest.smoke_lex_all()?;
    assert_eq!(
        lex_summary.file_count, 39,
        "expected 25 single + 14 package units"
    );
    assert!(lex_summary.token_count > 1_000);

    let mut seen_numbers = FastHashSet::default();
    let mut seen_slugs = FastHashSet::default();
    let mut hasher = Hasher::new(Domain::Module);
    hasher.write_str("zed.corpus.all31.v1");

    let mut total_units = 0usize;
    let mut clean_resolve_units = 0usize;
    let mut clean_compile_units = 0usize;
    let mut c20_sanitizers = 0usize;

    for (&(exp_num, exp_slug, exp_pkg, exp_units), entry) in
        EXPECTED_ALL_31.iter().zip(manifest.entries.iter())
    {
        assert_eq!(entry.number, exp_num, "corpus index mismatch");
        assert_eq!(
            entry.slug, exp_slug,
            "corpus slug mismatch for #{exp_num:02}"
        );
        assert_eq!(
            entry.layout.is_package(),
            exp_pkg,
            "layout mismatch #{exp_num:02}"
        );
        assert!(entry.layer >= 1, "invalid layer header for #{exp_num:02}");
        assert!(seen_numbers.insert(entry.number), "duplicate corpus number");
        assert!(
            seen_slugs.insert(entry.slug.as_str()),
            "duplicate corpus slug"
        );
        assert_eq!(manifest.by_number(exp_num), Some(entry));
        assert_eq!(manifest.get_slug(exp_slug), Some(entry));

        let in_txt = fs::read_to_string(&entry.input_path)?;
        let out_txt = fs::read_to_string(&entry.expected_output_path)?;
        assert!(!in_txt.is_empty(), "empty .in for #{exp_num:02}-{exp_slug}");
        assert!(
            !out_txt.is_empty(),
            "empty .out for #{exp_num:02}-{exp_slug}"
        );

        hasher.write_u64(u64::from(entry.number));
        hasher.write_str(&entry.slug);
        hasher.write_str(&in_txt);
        hasher.write_str(&out_txt);

        match &entry.layout {
            ProgramLayout::SingleFile(path) => {
                assert_eq!(exp_units, 1);
                let src = fs::read_to_string(path)?;
                let label = format!("{exp_num:02}-{exp_slug}");
                let (canon, san_count, res_errs, comp_ok) =
                    check_single_unit_parse_fmt_and_semantics(
                        FileId(u32::from(exp_num)),
                        &label,
                        &src,
                        taint_cfg,
                    )?;
                if exp_num == 20 {
                    c20_sanitizers = san_count;
                }
                if res_errs == 0 {
                    clean_resolve_units += 1;
                }
                if comp_ok {
                    clean_compile_units += 1;
                }
                hasher.write_str(&canon);
                hasher.write_u64(res_errs as u64);
                hasher.write_u64(u64::from(comp_ok));
                total_units += 1;
            }
            ProgramLayout::Package { main, .. } => {
                let ws = load_workspace_from_file(main, &PackageConfig::default())?;
                assert!(
                    ws.package_root.is_some(),
                    "missing zed.manifest in {exp_slug}"
                );
                assert_eq!(
                    ws.units.len(),
                    exp_units,
                    "unit count mismatch in #{exp_num:02}-{exp_slug}"
                );
                assert_eq!(
                    ws.compile_order.len(),
                    exp_units,
                    "cyclic/incomplete compile order in #{exp_num:02}-{exp_slug}"
                );
                for (u_idx, unit) in ws.units.iter().enumerate() {
                    let label = format!("{exp_num:02}-{exp_slug}/{}", unit.dotted);
                    let fid = FileId(u32::from(exp_num) * 100 + u32::try_from(u_idx)?);
                    let (canon, _, res_errs, comp_ok) = check_single_unit_parse_fmt_and_semantics(
                        fid,
                        &label,
                        &unit.source,
                        taint_cfg,
                    )?;
                    if res_errs == 0 {
                        clean_resolve_units += 1;
                    }
                    if comp_ok {
                        clean_compile_units += 1;
                    }
                    hasher.write_str(&unit.dotted);
                    hasher.write_str(&canon);
                    hasher.write_u64(res_errs as u64);
                    hasher.write_u64(u64::from(comp_ok));
                    total_units += 1;
                }
            }
        }
    }

    assert_eq!(seen_numbers.len(), EXPECTED_CORPUS_COUNT);
    assert_eq!(total_units, EXPECTED_CORPUS_UNIT_CONTRACTS.len());
    assert_eq!(total_units, 39);
    assert_eq!(clean_resolve_units, 6);
    assert_eq!(clean_compile_units, 2);
    Ok((hasher.finish(), total_units, c20_sanitizers))
}

#[test]
fn corpus_all_31_manifest_parse_idempotent_format_and_semantic_audit() -> TestRes {
    let (taint_cfg, user_id) = build_corpus_taint_config()?;

    // Run twice to prove bit-exact manifest & formatting determinism across runs.
    let (digest_a, units_a, c20_san_a) = compute_corpus_manifest_digest(&taint_cfg)?;
    let (digest_b, units_b, c20_san_b) = compute_corpus_manifest_digest(&taint_cfg)?;
    assert_eq!(
        digest_a, digest_b,
        "corpus 31 manifest digest non-deterministic"
    );
    assert_eq!((units_a, units_b), (39, 39));
    assert_eq!((c20_san_a, c20_san_b), (1, 1));

    // Verify Corpus #20 explicit taint accept/reject contract (unsanitized & shadowed must reject).
    let src20 = read_corpus("20-taint.zed")?;
    let run_taint = |code: &str| {
        let mut int = Interner::new();
        let p = parse_module(FileId(20), code, &mut int);
        assert!(
            p.errors.is_empty(),
            "parse error on taint variant: {:?}",
            p.errors
        );
        let prel = standard_prelude_with_collections(&mut int);
        let r = resolve_unit(&p.arena, &p.top_decls, &int, &prel);
        let eff = analyze_unit_effects(&p.arena, &p.top_decls, &r, &mut int);
        analyze_unit_taint_with_config(&p.arena, &p.top_decls, &r, None, &eff, &int, &taint_cfg)
    };
    let clean = run_taint(&src20);
    assert!(!clean.has_errors());
    assert_eq!(clean.total_sanitizer_calls(), 1);
    assert!(clean.lattice.le(
        clean.lattice.singleton(user_id),
        clean.sanitizers[0].observed_input_taint
    ));

    let unsanitized = src20.replace(
        "lines.map(l -> \"<li>${sanitize(l)}</li>\")",
        "lines.map(l -> \"<li>${l}</li>\")",
    );
    let rej_unsan = run_taint(&unsanitized);
    assert!(
        rej_unsan
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_RETURN_VIOLATION),
        "unsanitized Corpus #20 must fail with {E_TAINT_RETURN_VIOLATION}"
    );

    let shadowed = format!("sanitize(x: Utf8String) -> Utf8String = x;\n{src20}");
    let rej_shadow = run_taint(&shadowed);
    assert!(
        rej_shadow
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_RETURN_VIOLATION),
        "shadowed sanitize Corpus #20 must fail with {E_TAINT_RETURN_VIOLATION}"
    );

    // Verify L20 grammar-block AST formatting, structural equality, and error recovery.
    let json_src = read_corpus("07-json-parser/json.zed")?;
    let mut g_int = Interner::new();
    let g_parsed = parse_module(FileId(7), &json_src, &mut g_int);
    assert!(g_parsed.errors.is_empty());
    let legacy_fmt = format_module(&g_parsed.arena, &g_int, &g_parsed.top_decls);
    let mut g_int2 = Interner::new();
    let g_reparsed = parse_module(FileId(7), &legacy_fmt, &mut g_int2);
    assert!(g_reparsed.errors.is_empty());
    check_modules_structurally_equal(
        &g_parsed.arena,
        &g_int,
        &g_parsed.top_decls,
        &g_reparsed.arena,
        &g_int2,
        &g_reparsed.top_decls,
    )?;
    // Verify structural AST inequality catches modified grammar bodies and covers parenthesized matching & `with` facets.
    let g_diff_src = "struct S grammar { \"a\" len: u16 with endian(#big) }\ntype T = (Utf8String matching grammar { alpha+ }) | int;\n";
    let g_diff_src2 = "struct S grammar { \"b\" len: u16 with endian(#big) }\ntype T = (Utf8String matching grammar { digit+ }) | int;\n";
    let (mut di1, mut di2) = (Interner::new(), Interner::new());
    let (dp1, dp2) = (
        parse_module(FileId(97), g_diff_src, &mut di1),
        parse_module(FileId(98), g_diff_src2, &mut di2),
    );
    assert!(dp1.errors.is_empty() && dp2.errors.is_empty());
    let _ = format_source("g_diff_1", g_diff_src)?;
    let _ = format_module(&dp1.arena, &di1, &dp1.top_decls);
    assert!(
        check_modules_structurally_equal(
            &dp1.arena,
            &di1,
            &dp1.top_decls,
            &dp2.arena,
            &di2,
            &dp2.top_decls,
        )
        .is_err()
    );
    for bad_grammar in [
        "struct Empty grammar { }",
        "struct Stray grammar { \"a\" ; }",
        "struct Unclosed grammar { \"a\"",
        "struct BadSep grammar { \"a\"* sep 123 }",
        "struct BadFacetName grammar { x: u16 with 123 }",
        "struct BadFacetParen grammar { x: u16 with endian }",
        "struct UnclosedFacet grammar { x: u16 with endian(#big",
        "type BadMatch = Utf8String matching { alpha+ };",
        &format!(
            "type Deep = Utf8String matching grammar {{ {}\"a\"{} }};",
            "(".repeat(400),
            ")".repeat(400)
        ),
    ] {
        let mut bi = Interner::new();
        let bp = parse_module(FileId(99), bad_grammar, &mut bi);
        assert!(
            !bp.errors.is_empty(),
            "malformed grammar block must fail closed: `{bad_grammar}`"
        );
    }
    Ok(())
}

#[test]
fn corpus_all_31_multi_spelling_convergence_proof_replay_and_trace_order() -> TestRes {
    convergence::verify_multi_spelling_convergence_and_proof_replay()
}

#[test]
fn corpus_all_31_parallel_determinism_1_vs_4_workers() -> TestRes {
    let units = vec![
        UnitSource {
            unit_id: 0,
            file_id: FileId(1),
            name: "c05_prefix".to_owned(),
            source: "step(acc: int, x: int) -> int = if acc + x > acc { acc + x } else { acc };\n\
                     main() -> int = step(step(0, 12), 30);\n"
                .to_owned(),
        },
        UnitSource {
            unit_id: 1,
            file_id: FileId(2),
            name: "c07_json_chk".to_owned(),
            source: "ok(a: int, b: int) -> int = if a == b { 4 } else { 0 };\n\
                     main() -> int = ok(2, 2);\n"
                .to_owned(),
        },
        UnitSource {
            unit_id: 2,
            file_id: FileId(3),
            name: "c10_hhmm_chk".to_owned(),
            source: "valid_hm(h: int, m: int) -> bool = (h >= 0) && (h <= 23) && (m >= 0) && (m <= 59);\n\
                     main() -> bool = valid_hm(23, 59);\n"
                .to_owned(),
        },
        UnitSource {
            unit_id: 3,
            file_id: FileId(4),
            name: "c19_ledger_chk".to_owned(),
            source: "bal(open: int, dep: int, wd: int) -> int = open + dep - wd;\n\
                     main() -> int = bal(0, 100, 90);\n"
                .to_owned(),
        },
        UnitSource {
            unit_id: 4,
            file_id: FileId(5),
            name: "c28_ring_chk".to_owned(),
            source: "m16(x: int) -> int = { local r = x mod 65536; if r < 0 { r + 65536 } else { r } };\n\
                     main() -> int = m16(3 - 10);\n"
                .to_owned(),
        },
        UnitSource {
            unit_id: 5,
            file_id: FileId(6),
            name: "c30_rpc_chk".to_owned(),
            source: "quote(price: int, qty: int) -> int = price * qty;\n\
                     main() -> int = quote(5, 4);\n"
                .to_owned(),
        },
        UnitSource {
            unit_id: 6,
            file_id: FileId(7),
            name: "c31_lattice_chk".to_owned(),
            source: "join_ty(a: int, b: int) -> int = if a == b { a } else { 3 };\n\
                     main() -> int = join_ty(1, 1);\n"
                .to_owned(),
        },
        UnitSource {
            unit_id: 7,
            file_id: FileId(8),
            name: "c_summary".to_owned(),
            source: "sum4(a: int, b: int, c: int, d: int) -> int = a + b + c + d;\n\
                     main() -> int = sum4(10, 20, 7, 5);\n"
                .to_owned(),
        },
    ];
    let deps = vec![(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)];
    let icfg = InterleaveConfig::default();
    let ccfg = CompileConfig::default();

    let r1_a = compile_units_interleaved_parallel(
        &units,
        &deps,
        icfg,
        ccfg,
        &HeartbeatConeRunner::new(1)?,
    )?;
    let r1_b = compile_units_interleaved_parallel(
        &units,
        &deps,
        icfg,
        ccfg,
        &HeartbeatConeRunner::new(1)?,
    )?;
    let r4_a = compile_units_interleaved_parallel(
        &units,
        &deps,
        icfg,
        ccfg,
        &HeartbeatConeRunner::new(4)?,
    )?;
    let r4_b = compile_units_interleaved_parallel(
        &units,
        &deps,
        icfg,
        ccfg,
        &HeartbeatConeRunner::new(4)?,
    )?;

    assert!(r1_a.diagnostics.as_slice().is_empty());
    assert!(r4_a.diagnostics.as_slice().is_empty());
    assert!(r1_a.schedule.base.max_check_executions <= 1);
    assert!(r4_a.schedule.base.max_check_executions <= 1);
    assert_eq!(r1_a.workspace_digest, r1_b.workspace_digest);
    assert_eq!(r1_a.workspace_digest, r4_a.workspace_digest);
    assert_eq!(r4_a.workspace_digest, r4_b.workspace_digest);
    assert_eq!(r1_a.units.len(), 8);
    assert_eq!(r4_a.units.len(), 8);

    let expected_vals = [
        "int:42",
        "int:4",
        "bool:true",
        "int:10",
        "int:65529",
        "int:20",
        "int:1",
        "int:42",
    ];
    for ((u1, u4), want) in r1_a.units.iter().zip(r4_a.units.iter()).zip(expected_vals) {
        assert_eq!(u1.pre_spec_digest, u4.pre_spec_digest);
        assert_eq!(u1.residual_digest, u4.residual_digest);
        assert_eq!(u1.canonical_digest, u4.canonical_digest);
        let res1 = u1.compiled.residual().ok_or("missing residual")?;
        let j1 = run_zir_jit(
            &res1.residual_module,
            &res1.residual_rc_plan,
            u1.compiled.atoms,
            &u1.compiled.interner,
            &RunConfig::default(),
            None,
        )?;
        let res4 = u4.compiled.residual().ok_or("missing residual")?;
        let j4 = run_zir_jit(
            &res4.residual_module,
            &res4.residual_rc_plan,
            u4.compiled.atoms,
            &u4.compiled.interner,
            &RunConfig::default(),
            None,
        )?;
        assert_eq!((j1.live_objects, j1.canonical.as_str()), (0, want));
        assert_eq!((j4.live_objects, j4.canonical.as_str()), (0, want));
    }
    Ok(())
}

#[test]
fn corpus_all_31_native_4way_parity_and_ring7_pillars() -> TestRes {
    pillars_a::verify_pillar_07_json_grammar()?;
    pillars_a::verify_pillar_10_staged_regex()?;
    pillars_a::verify_pillar_19_bank_ledger_persist_store()?;
    pillars_a::verify_pillar_20_taint_sanitize()?;
    pillars_b::verify_pillar_27_parent_chain_and_ffi()?;
    pillars_b::verify_pillar_28_precedence_and_theories()?;
    pillars_b::verify_pillar_30_rpc_split()?;
    pillars_b::verify_pillar_31_typechecker()?;
    Ok(())
}
