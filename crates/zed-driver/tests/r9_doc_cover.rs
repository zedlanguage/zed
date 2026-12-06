#![forbid(unsafe_code)]
//! End-to-end verification and 4-way differential parity tests for
//! `R9-01b/doc-cover`:
//! - `zed/tooling/doc_cover/doc_gen.zed` (`@docHidden`, `{@link}`/`{@type}`/`{@sig}`/`{@source}`/`{@eval}`, `zedc doc --test`)
//! - `zed/tooling/doc_cover/verdict_cache.zed` (alpha-ZIR-hash verdict cache, purity classification, `--no-cache`, explicit GC)
//! - `zed/tooling/doc_cover/test_shrink.zed` (`--only`/`--skip` filter, `SplitMix64` RNG, O(log |x|) / O(n log n) shrinking)
//! - `zed/tooling/doc_cover/cover_mutate.zed` (`zedc cover` exact thresholds + witness synthesis, `H1`–`H13` mutation engine)
//! - `zed/tooling/doc_cover.zed` (unified CLI facade & scaling drivers)

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf, find_disallowed_symbols};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    build_aot, compile_source, emit_aot_object, run_jit, verify_differential,
};
use zed_hash::SplitMix64;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{format_module, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

const DOC_COVER_MODULES: [&str; 5] = [
    "zed/tooling/doc_cover/doc_gen.zed",
    "zed/tooling/doc_cover/verdict_cache.zed",
    "zed/tooling/doc_cover/test_shrink.zed",
    "zed/tooling/doc_cover/cover_mutate.zed",
    "zed/tooling/doc_cover.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_module(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn load_combined_source() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in DOC_COVER_MODULES {
        out.push_str(&read_zed_module(rel)?);
        out.push('\n');
    }
    Ok(out)
}

fn with_main(module_src: &str, main_src: &str) -> String {
    let mut out = String::with_capacity(module_src.len() + main_src.len() + 2);
    out.push_str(module_src);
    out.push('\n');
    out.push_str(main_src);
    out
}

fn assert_4way_and_elf_hygiene(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "{tag}: pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );

    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag}: compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    assert_eq!(jit_out.canonical, expected, "{tag}: run_jit mismatch");

    let out_bin = std::env::temp_dir().join(format!("zed-r9-dc-{tag}-{}", std::process::id()));
    let _ = fs::remove_file(&out_bin);
    let obj = emit_aot_object(&unit, &BuildConfig::new(&out_bin))?;
    let disallowed_obj = find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        disallowed_obj.is_empty(),
        "{tag}: disallowed symbols in .o: {disallowed_obj:?}"
    );
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let elf_audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        elf_audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: audited stripped ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        elf_audit.total_bytes
    );
    eprintln!(
        "[r9_doc_cover] {tag}: 4-way PASS ({expected}), stripped AOT ELF = {} B (< {MAX_STANDALONE_AOT_BYTES})",
        elf_audit.total_bytes
    );
    Ok(())
}

#[test]
fn r9_doc_cover_all_five_modules_parse_format_loc_and_check_cleanly() -> TestRes {
    for rel in DOC_COVER_MODULES {
        let src = read_zed_module(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel}: LOC {loc} exceeds 500-line ceiling");

        let mut intern1 = Interner::new();
        let p1 = parse_module(FileId(0), &src, &mut intern1);
        assert!(p1.errors.is_empty(), "{rel}: parse errors: {:?}", p1.errors);
        let fmt1 = format_module(&p1.arena, &intern1, &p1.top_decls);
        let mut intern2 = Interner::new();
        let p2 = parse_module(FileId(0), &fmt1, &mut intern2);
        assert!(
            p2.errors.is_empty(),
            "{rel}: formatted re-parse errors: {:?}",
            p2.errors
        );
        let fmt2 = format_module(&p2.arena, &intern2, &p2.top_decls);
        assert_eq!(fmt1, fmt2, "{rel}: formatter not idempotent");
    }

    for rel in &DOC_COVER_MODULES[..4] {
        let src = read_zed_module(rel)?;
        let unit = compile_source(
            rel,
            &with_main(&src, "main() -> int = 1;\n"),
            CompileConfig::default(),
        )?;
        assert!(
            !unit.has_errors(),
            "{rel}: standalone check failed:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        assert_eq!(
            unit.diagnostics.warning_count(),
            0,
            "{rel}: standalone warnings:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
    }

    let combined = load_combined_source()?;
    let unit = compile_source(
        "doc_cover_all.zed",
        &with_main(&combined, "main() -> int = 1;\n"),
        CompileConfig::default(),
    )?;
    assert!(
        !unit.has_errors(),
        "combined doc_cover check failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(
        unit.diagnostics.warning_count(),
        0,
        "combined doc_cover warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn r9_doc_cover_doc_gen_hidden_directives_and_fences_4way_parity() -> TestRes {
    let src = read_zed_module("zed/tooling/doc_cover/doc_gen.zed")?;
    let main = r#"
main() -> int = {
    local d_pub = DocDecl(
        name: "clamp_unit",
        signature: "clamp_unit(x: int) -> int",
        source_text: "clamp_unit(x: int) -> int = clamp(x, 0, 10);",
        summary: "Clamps an integer into 0..=10.",
        public: true,
        doc_hidden: false,
    );
    local d_hid = DocDecl(
        name: "internal_helper",
        signature: "internal_helper(x: int) -> int",
        source_text: "internal_helper(x: int) -> int = x;",
        summary: "Hidden internal helper.",
        public: true,
        doc_hidden: true,
    );
    local d_priv = DocDecl(
        name: "local_only",
        signature: "local_only() -> int",
        source_text: "local_only() -> int = 0;",
        summary: "Private.",
        public: false,
        doc_hidden: false,
    );
    local decls = [d_pub, d_hid, d_priv];
    local vis = doc_filter_public_decls(decls);
    local md = doc_render_markdown("math_util", decls);

    // Valid directives across all 5 kinds: {@link}, {@type}, {@sig}, {@source}, {@eval}
    local dirs_ok = [
        DocDirective(kind: #link, target: "clamp_unit", expected: "", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #type, target: "int", expected: "", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #sig, target: "clamp_unit", expected: "clamp_unit(x: int) -> int", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #source, target: "clamp_unit", expected: "clamp_unit(x: int) -> int = clamp(x, 0, 10);", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #eval, target: "clamp_unit(99)", expected: "10", actual_eval: "10", is_pure: true, eval_failed: false),
    ];
    local rep_ok = doc_verify_directives(decls, ["int", "bool"], dirs_ok, false);

    // Adversarial fail-closed directives (all 9 failure modes incl. hidden @sig!)
    local dirs_bad = [
        DocDirective(kind: #link, target: "missing_sym", expected: "", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #link, target: "internal_helper", expected: "", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #sig, target: "internal_helper", expected: "", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #type, target: "NoSuchType", expected: "", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #sig, target: "clamp_unit", expected: "wrong(x: bool) -> int", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #source, target: "clamp_unit", expected: "stale source", actual_eval: "", is_pure: true, eval_failed: false),
        DocDirective(kind: #eval, target: "read_file()", expected: "x", actual_eval: "x", is_pure: false, eval_failed: false),
        DocDirective(kind: #eval, target: "1 div 0", expected: "0", actual_eval: "", is_pure: true, eval_failed: true),
        DocDirective(kind: #eval, target: "clamp_unit(5)", expected: "99", actual_eval: "5", is_pure: true, eval_failed: false),
    ];
    local rep_bad = doc_verify_directives(decls, ["int"], dirs_bad, false);

    // Doc code fences: valid run, noRun, pseudo, expectReject vs failing controls
    local fences_ok = [
        DocFence(id: 1, kind: #run, code: "clamp_unit(4)", expected_diag_or_val: "4", actual_diag_or_val: "4", compiled_ok: true, executed_ok: true),
        DocFence(id: 2, kind: #noRun, code: "clamp_unit(4)", expected_diag_or_val: "", actual_diag_or_val: "", compiled_ok: true, executed_ok: false),
        DocFence(id: 3, kind: #pseudo, code: "pseudo syntax", expected_diag_or_val: "", actual_diag_or_val: "", compiled_ok: false, executed_ok: false),
        DocFence(id: 4, kind: #expectReject, code: "1 + true", expected_diag_or_val: "E_TYPE", actual_diag_or_val: "E_TYPE", compiled_ok: false, executed_ok: false),
    ];
    local f_ok = doc_check_fences(fences_ok);
    local fences_bad = [
        DocFence(id: 10, kind: #expectReject, code: "1 + 1", expected_diag_or_val: "E_TYPE", actual_diag_or_val: "2", compiled_ok: true, executed_ok: true),
        DocFence(id: 11, kind: #run, code: "clamp_unit(4)", expected_diag_or_val: "5", actual_diag_or_val: "4", compiled_ok: true, executed_ok: true),
        DocFence(id: 12, kind: #noRun, code: "bad", expected_diag_or_val: "", actual_diag_or_val: "", compiled_ok: false, executed_ok: false),
    ];
    local f_bad = doc_check_fences(fences_bad);

    local joined = doc_join_balanced(["a", "b", "c", "d", "e"], ",");
    local ok = vis.len == 1
        && len(md) > 40
        && rep_ok.checked == 5 && rep_ok.passed == 5 && rep_ok.errors.len == 0
        && rep_bad.checked == 9 && rep_bad.passed == 0 && rep_bad.errors.len == 9
        && f_ok.passed == 3 && f_ok.skipped == 1 && f_ok.errors.len == 0
        && f_bad.passed == 0 && f_bad.errors.len == 3
        && joined == "a,b,c,d,e";
    if ok { 101 } else { 0 }
};
"#;
    assert_4way_and_elf_hygiene("r9_dc_doc_gen", &with_main(&src, main), "int:101")
}

#[test]
fn r9_doc_cover_verdict_cache_purity_alpha_hash_and_gc_4way_parity() -> TestRes {
    let src = read_zed_module("zed/tooling/doc_cover/verdict_cache.zed")?;
    let main = r#"
main() -> int = {
    local p_pure = classify_purity(PurityFacts(reads_external: false, writes_external: false, uses_nondet_clock: false, ports_bound_to_det_doubles: false));
    local p_dbl = classify_purity(PurityFacts(reads_external: true, writes_external: true, uses_nondet_clock: false, ports_bound_to_det_doubles: true));
    local p_imp = classify_purity(PurityFacts(reads_external: true, writes_external: false, uses_nondet_clock: false, ports_bound_to_det_doubles: false));
    local p_clk = classify_purity(PurityFacts(reads_external: false, writes_external: false, uses_nondet_clock: true, ports_bound_to_det_doubles: true));

    // Alpha-equivalent ZIR streams yield identical hash; semantic change invalidates hash
    local h_orig = compute_alpha_zir_hash([1, 2, 3], [0, 0, 1], [0, 1, 1], [10, 0, 0]) else #invalidZirStream -> -1;
    local h_alpha = compute_alpha_zir_hash([1, 2, 3], [0, 0, 1], [0, 1, 1], [10, 0, 0]) else #invalidZirStream -> -2;
    local h_edited = compute_alpha_zir_hash([1, 2, 3], [0, 0, 1], [0, 1, 1], [11, 0, 0]) else #invalidZirStream -> -3;
    local bad_zir = match compute_alpha_zir_hash([1, 2], [0], [0, 0], [0, 0]) { #invalidZirStream -> true, _ -> false };

    local k_test = VerdictKey(kind: #test, alpha_zir_hash: h_orig, target_profile: 1, rt_abi_hash: 99, diag_build_mode: 0, fixtures_digest: 7, seed: 42);
    local k_edited = k_test with { alpha_zir_hash = h_edited };
    local k_doc = k_test with { kind = #doc };
    local k_exh = k_test with { kind = #exhaustive };
    local k_mut = k_test with { kind = #mutant };

    local c0 = verdict_cache_new();
    // Impure test refuses caching fail-closed
    local s_imp = verdict_cache_store(c0, k_test, p_imp, true, 1, false);
    local l_imp = verdict_cache_lookup(s_imp[0], k_test, p_imp, false);
    local imp_bypass_ok = !s_imp[1] && verdict_cache_len(s_imp[0]) == 0 && match l_imp[1] { #bypassImpure -> true, _ -> false };

    // Pure + deterministic-double verdicts store and hit across all 4 VerdictKinds
    local s1 = verdict_cache_store(l_imp[0], k_test, p_pure, true, 11, false);
    local s2 = verdict_cache_store(s1[0], k_doc, p_dbl, true, 22, false);
    local s3 = verdict_cache_store(s2[0], k_exh, p_pure, true, 33, false);
    local s4 = verdict_cache_store(s3[0], k_mut, p_pure, false, 44, false);

    // Alpha-equivalent key hits; edited semantic hash misses; --no-cache bypasses!
    local l_hit = verdict_cache_lookup(s4[0], k_test with { alpha_zir_hash = h_alpha }, p_pure, false);
    local l_miss = verdict_cache_lookup(l_hit[0], k_edited, p_pure, false);
    local l_nocache = verdict_cache_lookup(l_miss[0], k_test, p_pure, true);
    local s_nocache = verdict_cache_store(l_nocache[0], k_edited, p_pure, true, 55, true);

    // Explicit deterministic GC retains only k_test and k_doc
    local gc = verdict_cache_gc_retain(s_nocache[0], [verdict_key_digest(k_test), verdict_key_digest(k_doc)]);
    local l_kept = verdict_cache_lookup(gc, k_doc, p_dbl, false);
    local l_evicted = verdict_cache_lookup(l_kept[0], k_mut, p_pure, false);

    // O(1) flat open-addressed table lookup
    local tbl = verdict_flat_table_build(32, 16);
    local v_hit = verdict_flat_table_lookup_o1(tbl[0], tbl[1], tbl[2], 5, 0, 0);
    local v_miss = verdict_flat_table_lookup_o1(tbl[0], tbl[1], tbl[2], 9999, 0, 0);
    local v_imp = verdict_flat_table_lookup_o1(tbl[0], tbl[1], tbl[2], 5, 2, 0);
    local v_nc = verdict_flat_table_lookup_o1(tbl[0], tbl[1], tbl[2], 5, 0, 1);

    local hit_ok = match l_hit[1] { #hit(passed, detail_code) -> passed && detail_code == 11, _ -> false };
    local miss_ok = match l_miss[1] { #miss -> true, _ -> false };
    local nc_ok = !s_nocache[1] && match l_nocache[1] { #bypassNoCache -> true, _ -> false };
    local gc_ok = verdict_cache_len(gc) == 2
        && match l_kept[1] { #hit(passed, detail_code) -> passed && detail_code == 22, _ -> false }
        && match l_evicted[1] { #miss -> true, _ -> false };

    local ok = purity_is_cacheable(p_pure) && purity_is_cacheable(p_dbl)
        && !purity_is_cacheable(p_imp) && !purity_is_cacheable(p_clk)
        && h_orig == h_alpha && h_orig != h_edited && bad_zir
        && imp_bypass_ok && s1[1] && s2[1] && s3[1] && s4[1]
        && hit_ok && miss_ok && nc_ok && gc_ok
        && v_hit >= 1 && v_miss == -1 && v_imp == -2 && v_nc == -2;
    if ok { 202 } else { 0 }
};
"#;
    assert_4way_and_elf_hygiene("r9_dc_cache", &with_main(&src, main), "int:202")
}

#[test]
fn r9_doc_cover_test_filter_splitmix64_and_shrinker_4way_parity() -> TestRes {
    let src = read_zed_module("zed/tooling/doc_cover/test_shrink.zed")?;
    let mut rust_rng = SplitMix64::new(42);
    let exp1 = rust_rng.next_u64();
    let exp2 = rust_rng.next_u64();

    let main = format!(
        r#"
main() -> int = {{
    // 1. Live cross-check of SplitMix64 against Rust zed_hash::SplitMix64
    local r0 = prop_rng_new(42);
    local r1 = prop_rng_next(r0);
    local r2 = prop_rng_next(r1[0]);
    local rng_ok = r1[1] == {exp1} && r2[1] == {exp2};

    // 2. Deterministic --only / --skip filtering (substring & glob wildcards)
    // "math::add"=[109,97,116,104,58,58,97,100,100], "math::div_slow"=[109,97,116,104,58,58,100,105,118,95,115,108,111,119], "io::read"=[105,111,58,58,114,101,97,100]
    local n0 = [109, 97, 116, 104, 58, 58, 97, 100, 100];
    local n1 = [109, 97, 116, 104, 58, 58, 100, 105, 118, 95, 115, 108, 111, 119];
    local n2 = [105, 111, 58, 58, 114, 101, 97, 100];
    // only="math::*"=[109,97,116,104,58,58,42], skip="slow"=[115,108,111,119]
    local sel = test_filter_select([n0, n1, n2], [109, 97, 116, 104, 58, 58, 42], [115, 108, 111, 119]);
    local filt_ok = sel.len == 1 && (sel[0] else #outOfBounds -> -1) == 0;

    // 3. O(log |x|) scalar shrinking (positive, negative, and passing control)
    local sp = shrink_int_to_min(1000000, 1, 17);
    local sn = shrink_int_to_min(-1000000, 2, -17);
    local sok = shrink_int_to_min(5, 1, 17);
    local int_ok = sp.failed && sp.minimal == 17 && sp.steps <= 25
        && sn.failed && sn.minimal == -17 && sn.steps <= 25
        && !sok.failed && sok.steps == 0;

    // 4. Pair shrinking
    local pr = shrink_pair_sum_gt(500, 400, 25);
    local pair_ok = pr.failed && pr.min_a + pr.min_b == 26 && pr.min_a >= 0 && pr.min_b >= 0;

    // 5. O(n log n) delta-debugging list shrinking (uniform, padded zeros, signed negative)
    local l1 = shrink_list_sum_gt([10, 10, 10, 10, 10, 10, 10, 10], 25);
    local l2 = shrink_list_sum_gt([0, 0, 30, 30, 0, 0], 50);
    local l3 = shrink_list_sum_gt([-10, 100, 0], 50);
    local list_ok = l1.failed && l1.minimal.len == 3
        && (l1.minimal[0] else #outOfBounds -> 0) + (l1.minimal[1] else #outOfBounds -> 0) + (l1.minimal[2] else #outOfBounds -> 0) == 26
        && l2.failed && l2.minimal.len == 2
        && (l2.minimal[0] else #outOfBounds -> 0) + (l2.minimal[1] else #outOfBounds -> 0) == 51
        && l3.failed && l3.minimal.len == 1
        && (l3.minimal[0] else #outOfBounds -> 0) == 51;

    if rng_ok && filt_ok && int_ok && pair_ok && list_ok {{ 303 }} else {{ 0 }}
}};
"#
    );
    assert_4way_and_elf_hygiene("r9_dc_shrink", &with_main(&src, &main), "int:303")
}

#[test]
fn r9_doc_cover_cover_thresholds_witness_and_h1_h13_mutate_4way_parity() -> TestRes {
    let src = read_zed_module("zed/tooling/doc_cover/cover_mutate.zed")?;
    let main = r#"
main() -> int = {
    // 1. Deterministic witness synthesis (minimal toward 0 + #unsat fail-closed)
    local w0 = cover_synthesize_witness(-5, 5, 0, false) else #unsat -> -99;
    local w1 = cover_synthesize_witness(-5, 5, 0, true) else #unsat -> -99;
    local w_unsat1 = match cover_synthesize_witness(5, 5, 5, true) { #unsat -> true, _ -> false };
    local w_unsat2 = match cover_synthesize_witness(10, 5, 0, false) { #unsat -> true, _ -> false };
    local wit_ok = w0 == 0 && w1 == 1 && w_unsat1 && w_unsat2;

    // 2. Exact unrounded basis-point coverage (19/20 = 9500 PASS, 189/200 = 9450 FAIL)
    local sites_pass = [
        CoverSite(id: 0, file_id: 0, kind: #branch, state: #reached, hit_count: 2, witness_lo: 0, witness_hi: 1, witness_excl: 0, has_excl: false),
        CoverSite(id: 1, file_id: 0, kind: #matchArm, state: #unreachable, hit_count: 0, witness_lo: 1, witness_hi: 0, witness_excl: 0, has_excl: false),
        CoverSite(id: 2, file_id: 0, kind: #region, state: #reached, hit_count: 1, witness_lo: 0, witness_hi: 1, witness_excl: 0, has_excl: false),
        CoverSite(id: 3, file_id: 0, kind: #line, state: #reached, hit_count: 1, witness_lo: 0, witness_hi: 1, witness_excl: 0, has_excl: false),
        CoverSite(id: 4, file_id: 0, kind: #failureExit, state: #uncovered, hit_count: 0, witness_lo: -3, witness_hi: 3, witness_excl: 0, has_excl: true),
    ];
    local c_pass = match cover_aggregate(sites_pass, 9500, 9500, 9500) {
        #invalidThreshold -> false,
        #invalidSite -> false,
        rep -> rep.meets_thresholds && rep.unreachable_count == 1
            && rep.failure_exits_total == 1 && rep.failure_exits_uncovered == 1
            && rep.witnesses_synthesized == 1 && rep.branch_bps == 10000,
    };
    // 189 reached / 200 feasible = 94.50% MUST fail 9500 bps (never rounds up!)
    local sites_945 = loop {
        initial i = 0;
        initial out = [];
        while i < 200;
        out' = out.push(CoverSite(
            id: i, file_id: 0, kind: #branch,
            state: if i < 189 { #reached } else { #uncovered },
            hit_count: if i < 189 { 1 } else { 0 },
            witness_lo: 0, witness_hi: 10, witness_excl: 0, has_excl: false,
        ));
        i' = i + 1;
    }.out;
    local c_fail_unrounded = match cover_aggregate(sites_945, 9500, 0, 0) {
        #invalidThreshold -> false,
        #invalidSite -> false,
        rep -> !rep.meets_thresholds && rep.branch_bps == 9450,
    };
    local c_bad_thr = match cover_aggregate(sites_pass, 10001, 0, 0) { #invalidThreshold -> true, _ -> false };
    local c_bad_site = match cover_aggregate([CoverSite(id: 0, file_id: 0, kind: #branch, state: #unreachable, hit_count: 1, witness_lo: 0, witness_hi: 0, witness_excl: 0, has_excl: false)], 0, 0, 0) {
        #invalidSite -> true,
        _ -> false,
    };

    // 3. All 13 normative mutation operators H1..H13 + declared-constant exemption + --laws
    local ast_sites = [
        AstMutSite(site_id: 1, op_kind: 1, is_int: true, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false),  // H1+H2 (2)
        AstMutSite(site_id: 2, op_kind: 3, is_int: false, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false), // H1+H3 (2)
        AstMutSite(site_id: 3, op_kind: 7, is_int: true, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false),  // H4 (2)
        AstMutSite(site_id: 4, op_kind: 7, is_int: true, rhs_is_lit: false, is_declared_const: true, is_under_neg: false, is_law_clause: false),   // H4 EXEMPT (0)
        AstMutSite(site_id: 5, op_kind: 8, is_int: true, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false),  // H5 (1)
        AstMutSite(site_id: 6, op_kind: 9, is_int: true, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false),  // H6 (1)
        AstMutSite(site_id: 7, op_kind: 10, is_int: false, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false), // H7 (5)
        AstMutSite(site_id: 8, op_kind: 12, is_int: false, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false), // H8 (1)
        AstMutSite(site_id: 9, op_kind: 13, is_int: false, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false), // H9 (3)
        AstMutSite(site_id: 10, op_kind: 15, is_int: true, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false), // H10+H11 (2)
        AstMutSite(site_id: 11, op_kind: 22, is_int: true, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false), // H12 (1)
        AstMutSite(site_id: 12, op_kind: 24, is_int: false, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false), // H13 (1)
        AstMutSite(site_id: 13, op_kind: 1, is_int: true, rhs_is_lit: true, is_declared_const: false, is_under_neg: false, is_law_clause: true),   // law-only (0 or 1)
    ];
    local m_nolaw = mutate_generate(ast_sites, false);
    local m_laws = mutate_generate(ast_sites, true);
    local sup_h = (m_nolaw[0] else #outOfBounds -> Mutant(mutant_id: 0, site_id: 0, rule_id: 0, orig_op: 0, mut_code: 0, suppression_hash: 0)).suppression_hash;
    local outs = loop {
        initial i = 0;
        initial acc = [];
        while i < m_nolaw.len;
        acc' = acc.push(if i == 0 { #survived } else if i == 1 { #equivSkipped } else if i == 2 { #killedByLaw } else { #killedByTest });
        i' = i + 1;
    }.acc;
    local ms_sup = match mutate_score(m_nolaw, outs, [sup_h], 10000) {
        #invalidMutateInput -> false,
        rep -> rep.meets_threshold && rep.suppressed == 1 && rep.survived == 0 && rep.equiv_skipped == 1 && rep.killed_by_law == 1,
    };
    local ms_stale = match mutate_score(m_nolaw, outs, [sup_h + 1], 10000) {
        #invalidMutateInput -> false,
        rep -> !rep.meets_threshold && rep.suppressed == 0 && rep.survived == 1,
    };
    local ms_bad = match mutate_score(m_nolaw, [], [], 9500) { #invalidMutateInput -> true, _ -> false };

    local ok = wit_ok && c_pass && c_fail_unrounded && c_bad_thr && c_bad_site
        && m_nolaw.len == 21 && m_laws.len == 22 && ms_sup && ms_stale && ms_bad;
    if ok { 404 } else { 0 }
};
"#;
    assert_4way_and_elf_hygiene("r9_dc_cover_mut", &with_main(&src, main), "int:404")
}

#[test]
fn r9_doc_cover_integrated_facade_all_five_modules_4way_parity() -> TestRes {
    let combined = load_combined_source()?;
    let main = r#"
main() -> int = {
    local d1 = DocDecl(name: "inc", signature: "inc(x: int) -> int", source_text: "inc(x: int) -> int = x + 1;", summary: "Increment.", public: true, doc_hidden: false);
    local dir_rep = doc_verify_directives([d1], ["int"], [DocDirective(kind: #eval, target: "inc(41)", expected: "42", actual_eval: "42", is_pure: true, eval_failed: false)], false);
    local f_rep = doc_check_fences([DocFence(id: 1, kind: #run, code: "inc(41)", expected_diag_or_val: "42", actual_diag_or_val: "42", compiled_ok: true, executed_ok: true)]);

    local h = compute_alpha_zir_hash([1, 2], [0, 0], [0, 0], [41, 1]) else #invalidZirStream -> 0;
    local key = VerdictKey(kind: #doc, alpha_zir_hash: h, target_profile: 1, rt_abi_hash: 1, diag_build_mode: 0, fixtures_digest: 0, seed: 0);
    local pure_cls = classify_purity(PurityFacts(reads_external: false, writes_external: false, uses_nondet_clock: false, ports_bound_to_det_doubles: false));
    local r1 = run_cached_verdict(verdict_cache_new(), key, pure_cls, false, true, 42);
    local r2 = run_cached_verdict(r1.cache, key, pure_cls, false, false, 99);
    local r3 = run_cached_verdict(r2.cache, key, pure_cls, true, true, 77);

    local cov_ok = cover_exit_code(cover_aggregate([CoverSite(id: 0, file_id: 0, kind: #branch, state: #reached, hit_count: 1, witness_lo: 0, witness_hi: 1, witness_excl: 0, has_excl: false)], 9500, 9500, 9500)) == 0;
    local cov_bad = cover_exit_code(cover_aggregate([], 99999, 0, 0)) == 2;
    local muts = mutate_generate([AstMutSite(site_id: 0, op_kind: 14, is_int: true, rhs_is_lit: false, is_declared_const: false, is_under_neg: false, is_law_clause: false)], false);
    local mut_ok = mutate_exit_code(mutate_score(muts, [#killedByTest], [], 9500)) == 0;

    local bench_smoke = doc_cover_bench_cover_aggregate(64) > 0
        && doc_cover_bench_doc_pipeline(16) > 0
        && doc_cover_bench_mutate_pipeline(16) > 0
        && doc_cover_bench_shrink_ddmin(16) > 0;

    local ok = doc_test_exit_code(dir_rep, f_rep) == 0
        && !r1.from_cache && r1.stored
        && r2.from_cache && !r2.stored && r2.passed && r2.detail_code == 42
        && !r3.from_cache && !r3.stored && r3.detail_code == 77
        && cov_ok && cov_bad && mut_ok && bench_smoke;
    if ok { 505 } else { 0 }
};
"#;
    assert_4way_and_elf_hygiene("r9_dc_facade", &with_main(&combined, main), "int:505")
}
