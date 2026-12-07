//! End-to-end verification suite for `R9-01a/lsp-features`:
//! Self-hosted LSP feature handlers (`zed/tooling/lsp_handlers.zed` +
//! `zed/tooling/lsp_handlers/{hover_inlay,tokens_nav,watch_probes,semantic_query}.zed`)
//! verified across:
//! 1. Standalone parse, idempotent `format_source`, `<= 500` LOC, and `zed-check`
//!    validation of every `.zed` module, the assembled `lsp_handlers` bundle, and full
//!    collision-free composition with `zed/tooling/lsp_core*`;
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols across defined and undefined,
//!    `live_objects() == 0`, `max_check_executions <= 1`) covering:
//!    - `O(log N)` `textDocument/hover` (`TyDoc`, domain intervals, physical units, facets),
//!      `textDocument/definition` (local, field, UFCS, cross-unit import + `#unresolvedSymbol`),
//!      `textDocument/semanticTokens/full` LSP delta encoding & non-overlap validation,
//!      `textDocument/inlayHint` (types, bounds/units, strata, failure propagation), and
//!      `CompileDag`-synchronized `textDocument/publishDiagnostics`;
//!    - Tool-only pure `//> expr` watch probes (`watch_probes_are_semantic_noops`,
//!      fail-closed `#impureWatchProbe` purity enforcement, deterministic evaluation,
//!      and 1-click `promote_watch_to_test_row` with `expect_hash` precondition);
//!    - Semantic `zedc query --type` (parameter-name-invariant contravariant/covariant
//!      set-theoretic subtyping with units, failure atoms, and `--pure`/`--no-writes`),
//!      `O(1)` `--by-hash` alpha-ZIR index lookup, and `O(N)` `--duplicates` grouping.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    format_source, verify_differential,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const HANDLER_SUBMODULES: &[&str] = &[
    "lsp_handlers/hover_inlay.zed",
    "lsp_handlers/tokens_nav.zed",
    "lsp_handlers/watch_probes.zed",
    "lsp_handlers/semantic_query.zed",
];

fn tooling_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tooling")
}

fn read_tooling_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(tooling_dir().join(rel))?)
}

fn assemble_lsp_handlers() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in HANDLER_SUBMODULES {
        out.push_str(&read_tooling_file(rel)?);
        out.push('\n');
    }
    out.push_str(&read_tooling_file("lsp_handlers.zed")?);
    out.push('\n');
    Ok(out)
}

fn bytes_literal_expr(raw: &[u8]) -> String {
    let mut s = String::from("Bytes(");
    for (i, &b) in raw.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&b.to_string());
    }
    s.push(')');
    s
}

fn assert_4way_lsp(tag: &str, module_src: &str, driver_main: &str, expected: &str) -> TestRes {
    let full = format!("{module_src}\n\n{driver_main}\n");
    let compiled = compile_source(tag, &full, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "compile errors in `{tag}`:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential(tag, &full, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[r9_lsp_features] {tag}: 4-way PASS canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn r9_lsp_features_all_modules_parse_format_and_check_cleanly() -> TestRes {
    let all_files = [
        "lsp_handlers/hover_inlay.zed",
        "lsp_handlers/tokens_nav.zed",
        "lsp_handlers/watch_probes.zed",
        "lsp_handlers/semantic_query.zed",
        "lsp_handlers.zed",
    ];
    for (idx, rel) in all_files.iter().enumerate() {
        let src = read_tooling_file(rel)?;
        assert!(!src.is_empty(), "empty LSP module `{rel}`");
        let loc = src.lines().count();
        assert!(loc <= 500, "`{rel}` has {loc} LOC (> 500 limit)");
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(idx as u32 + 1), &src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "parse errors in `{rel}`: {:?}",
            parsed.errors
        );
        let fmt1 = format_source(rel, &src)?;
        let fmt2 = format_source(rel, &fmt1.formatted)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "formatter not idempotent on `{rel}`"
        );
    }

    for rel in HANDLER_SUBMODULES {
        let src = read_tooling_file(rel)?;
        let with_stub = format!("{src}\n\nmain() -> int = 0;\n");
        let cu = compile_source(rel, &with_stub, CompileConfig::default())?;
        assert!(
            !cu.has_errors(),
            "standalone zed-check errors in `{rel}`:\n{}",
            cu.render_diagnostics(DiagFormat::Plain)
        );
    }

    let assembled = assemble_lsp_handlers()?;
    let cu_handlers = compile_source(
        "lsp_handlers_assembled",
        &format!("{assembled}\nmain() -> int = 0;\n"),
        CompileConfig::default(),
    )?;
    assert!(
        !cu_handlers.has_errors(),
        "assembled lsp_handlers errors:\n{}",
        cu_handlers.render_diagnostics(DiagFormat::Plain)
    );

    // Verify zero symbol collisions when composed directly with `lsp_core` + `dag.zed` + `unit_image.zed`.
    let full_stack = format!(
        "{}\n{}\n{}\n{}\nmain() -> int = 0;\n",
        read_tooling_file("lsp_core/dag.zed")?,
        read_tooling_file("lsp_core/unit_image.zed")?,
        read_tooling_file("lsp_core.zed")?,
        assembled
    );
    let cu_stack = compile_source("lsp_full_stack", &full_stack, CompileConfig::default())?;
    assert!(
        !cu_stack.has_errors(),
        "full lsp_core + lsp_handlers stack errors:\n{}",
        cu_stack.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn r9_lsp_hover_inlay_definition_tokens_and_diag_sync_4way_parity() -> TestRes {
    let base = format!(
        "{}\n{}\n",
        read_tooling_file("lsp_handlers/hover_inlay.zed")?,
        read_tooling_file("lsp_handlers/tokens_nav.zed")?
    );
    let driver = r#"
main() -> (bool, bool, bool, bool, bool, int, int, int, int) = {
    // 1. Hover: O(log N) span binary search returning TyDoc, [lo..hi], unit, and active facets.
    local spans = SpanFactIndex(
        file_id: 7,
        start_off: [0, 10, 25],
        end_off: [6, 18, 35],
        line: [0, 1, 3],
        col: [0, 4, 2],
        ty_tag: [hov_ty_int(), hov_ty_f64(), hov_ty_bytes()],
        has_lo: [1, 1, 0],
        lo: [1, 0, 0],
        has_hi: [1, 1, 0],
        hi: [100, 120, 0],
        unit_id: [hov_unit_none(), hov_unit_m_per_s(), hov_unit_db()],
        facet_mask: [hov_facet_clean() + hov_facet_exact(), hov_facet_clean() + hov_facet_ieee() + hov_facet_cryptosafe(), hov_facet_approx()],
        stratum: [hov_stratum_static(), hov_stratum_loop_inv(), hov_stratum_init_once()],
        fail_atom_mask: [0, 1, 2],
        sym_id: [10, 20, 30],
    );
    local h_hit = lsp_handle_hover(spans, 7, 10);
    local h_end_excl = lsp_handle_hover(spans, 7, 18);
    local h_wrong_f = lsp_handle_hover(spans, 9, 10);
    local bad_spans = SpanFactIndex(
        file_id: 7, start_off: [10, 5], end_off: [15, 12], line: [0, 0], col: [0, 0],
        ty_tag: [1, 1], has_lo: [0, 0], lo: [0, 0], has_hi: [0, 0], hi: [0, 0],
        unit_id: [0, 0], facet_mask: [1, 1], stratum: [1, 1], fail_atom_mask: [0, 0], sym_id: [1, 2],
    );
    local h_bad_idx = lsp_handle_hover(bad_spans, 7, 10);
    local hover_ok = h_hit.ok
        && h_hit.span_idx == 1
        && h_hit.ty_tag == hov_ty_f64()
        && h_hit.ty_name == "f64"
        && h_hit.has_lo && h_hit.lo == 0 && h_hit.has_hi && h_hit.hi == 120
        && h_hit.unit_id == hov_unit_m_per_s() && h_hit.unit_name == "m/s"
        && h_hit.facet_mask == (hov_facet_clean() + hov_facet_ieee() + hov_facet_cryptosafe())
        && hov_query_scalar(spans, 14) > 0
        && hov_query_scalar(spans, 20) == 0
        && !h_end_excl.ok && h_end_excl.err == hov_err_no_span()
        && !h_wrong_f.ok && h_wrong_f.err == hov_err_wrong_file()
        && !h_bad_idx.ok && h_bad_idx.err == hov_err_bad_index();

    // 2. Inlay hints across lines [0..=2]: span 0 emits type+bound+stratum (3); span 1 emits all 4 (type+bound+stratum+fail).
    local inlays = lsp_collect_inlay_hints(spans, 0, 2);
    local inlay_ok = inlays.ok && inlays.hint_count == 7;

    // 3. CompileDag-synchronized `publishDiagnostics`: monotonic rev + epoch >= rev; stale rejected.
    local pub_ok = lsp_publish_diagnostics_sync(7, 5, 5, 4, [1, 2, 1], [10, 12, 20], [101, 202, 103]);
    local pub_stale_rev = lsp_publish_diagnostics_sync(7, 4, 6, 4, [], [], []);
    local pub_lag_dag = lsp_publish_diagnostics_sync(7, 6, 5, 4, [], [], []);
    local diag_sync_ok = pub_ok.ok && pub_ok.error_count == 2 && pub_ok.warn_count == 1 && pub_ok.diag_digest > 0
        && !pub_stale_rev.ok && pub_stale_rev.err == hov_err_stale_rev()
        && !pub_lag_dag.ok && pub_lag_dag.err == hov_err_stale_rev();

    // 4. Go-to-definition covering local, field, UFCS method, cross-unit import + `#unresolvedSymbol`.
    local defs = DefIndex(
        file_id: 7,
        ref_start: [0, 10, 20, 30, 40],
        ref_end: [5, 16, 26, 36, 46],
        def_file: [7, 7, 7, 12, 7],
        def_line: [2, 8, 15, 3, 0],
        def_col: [4, 6, 0, 10, 0],
        def_kind: [def_kind_local(), def_kind_field(), def_kind_ufcs(), def_kind_import(), def_kind_local()],
        def_sym_id: [101, 102, 103, 104, 105],
        def_valid: [1, 1, 1, 1, 0],
    );
    local d_loc = lsp_handle_definition(defs, 7, 2);
    local d_fld = lsp_handle_definition(defs, 7, 12);
    local d_ufc = lsp_handle_definition(defs, 7, 22);
    local d_imp = lsp_handle_definition(defs, 7, 32);
    local d_unres = lsp_handle_definition(defs, 7, 42);
    local d_miss = lsp_handle_definition(defs, 7, 18);
    local def_ok = d_loc.ok && d_loc.kind == def_kind_local() && d_loc.line == 2 && d_loc.col == 4
        && d_fld.ok && d_fld.kind == def_kind_field() && d_fld.line == 8
        && d_ufc.ok && d_ufc.kind == def_kind_ufcs() && d_ufc.line == 15
        && d_imp.ok && d_imp.kind == def_kind_import() && d_imp.file_id == 12 && d_imp.line == 3 && d_imp.col == 10
        && !d_unres.ok && d_unres.err == tn_err_unresolved_sym()
        && !d_miss.ok && d_miss.err == tn_err_unresolved_sym()
        && def_query_scalar(defs, 32) > 0 && def_query_scalar(defs, 42) == 0;

    // 5. Semantic tokens delta encoding (`[deltaLine, deltaStart, len, kind, mod]`) & non-overlap checks.
    local sem = lsp_encode_semantic_tokens([0, 0, 2], [2, 10, 4], [5, 3, 6], [sem_tok_function(), sem_tok_param(), sem_tok_var()], [sem_mod_def(), sem_mod_readonly(), sem_mod_cryptosafe()]);
    local sem_overlap = lsp_encode_semantic_tokens([0, 0], [2, 6], [5, 3], [6, 4], [1, 0]);
    local sem_unsorted = lsp_encode_semantic_tokens([2, 1], [0, 0], [3, 3], [4, 4], [0, 0]);
    local d0 = sem.data[0] else #outOfBounds -> -1;
    local d1 = sem.data[1] else #outOfBounds -> -1;
    local d5 = sem.data[5] else #outOfBounds -> -1;
    local d6 = sem.data[6] else #outOfBounds -> -1;
    local d10 = sem.data[10] else #outOfBounds -> -1;
    local d11 = sem.data[11] else #outOfBounds -> -1;
    local sem_ok = sem.ok && sem.token_count == 3 && sem.data.len == 15
        && lsp_verify_semantic_token_stream(sem.data)
        && d0 == 0 && d1 == 2 && d5 == 0 && d6 == 8 && d10 == 2 && d11 == 4
        && !sem_overlap.ok && sem_overlap.err == tn_err_invalid_tok_order()
        && !sem_unsorted.ok && sem_unsorted.err == tn_err_invalid_tok_order()
        && !lsp_verify_semantic_token_stream([0, 2, 5, 6, 1, 0, 4, 3, 4, 0]);

    (hover_ok, inlay_ok, diag_sync_ok, def_ok, sem_ok, h_hit.lo, h_hit.hi, d_imp.file_id, sem.data.len)
};
"#;
    assert_4way_lsp(
        "r9_lsp_hover_def_tokens_inlay",
        &base,
        driver,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,int:0,int:120,int:12,int:15)",
    )
}

#[test]
fn r9_lsp_watch_probes_purity_semantic_noop_and_promote_4way_parity() -> TestRes {
    let wp_src = read_tooling_file("lsp_handlers/watch_probes.zed")?;
    let src_plain = b"f(x, y) = x + y;\ng(z) = z * 2;\n";
    let src_one = b"f(x, y) = x + y;\n  //> x + 1\ng(z) = z * 2;\n";
    let src_multi =
        b"f(x, y) = x + y;\n//> x + 1\n//> (x * 2) + y - 3\n//> (100 div x) + (y mod 5)\n//> -x + 50\ng(z) = z * 2;\n";
    let src_impure =
        b"f(x) = x;\n//> stdout.write(x)\n//> port + 1\n//> fs + x\n//> clock + 1\n//> net + 1\n//> mut + 1\n//> @foreign\n//> x!\n//> process + 1\n";
    let src_errs = b"f(x) = x;\n//> x div 0\n//> missing + 1\n//> (x + 1\n";

    let plain_lit = bytes_literal_expr(src_plain);
    let one_lit = bytes_literal_expr(src_one);
    let multi_lit = bytes_literal_expr(src_multi);
    let impure_lit = bytes_literal_expr(src_impure);
    let errs_lit = bytes_literal_expr(src_errs);

    let driver = format!(
        r#"
main() -> (bool, bool, bool, bool, int, int, int, int) = {{
    local x_bs = Bytes(120);
    local y_bs = Bytes(121);
    local vh = [wp_ident_hash(x_bs, 0, 1), wp_ident_hash(y_bs, 0, 1)];
    local vv = [41, 13];

    // 1. Semantic-noop proof: adding 1 or 4 watch probes NEVER alters `prod_hash`.
    local s_plain = wp_scan_and_hash_prod({plain_lit});
    local s_one = wp_scan_and_hash_prod({one_lit});
    local s_multi = wp_scan_and_hash_prod({multi_lit});
    local noop_ok = s_plain.probe_count == 0
        && s_one.probe_count == 1
        && s_multi.probe_count == 4
        && s_plain.prod_hash == s_one.prod_hash
        && s_plain.prod_hash == s_multi.prod_hash;

    // 2. Deterministic pure evaluation across all 4 probes (`x=41, y=13`).
    local mbs = {multi_lit};
    local e0 = wp_eval_probe_slice(mbs, s_multi.probe_starts[0] else #outOfBounds -> 0, s_multi.probe_ends[0] else #outOfBounds -> 0, vh, vv);
    local e1 = wp_eval_probe_slice(mbs, s_multi.probe_starts[1] else #outOfBounds -> 0, s_multi.probe_ends[1] else #outOfBounds -> 0, vh, vv);
    local e2 = wp_eval_probe_slice(mbs, s_multi.probe_starts[2] else #outOfBounds -> 0, s_multi.probe_ends[2] else #outOfBounds -> 0, vh, vv);
    local e3 = wp_eval_probe_slice(mbs, s_multi.probe_starts[3] else #outOfBounds -> 0, s_multi.probe_ends[3] else #outOfBounds -> 0, vh, vv);
    local pure_ok = e0.ok && e0.is_pure && e0.value == 42
        && e1.ok && e1.is_pure && e1.value == 92
        && e2.ok && e2.is_pure && e2.value == 5
        && e3.ok && e3.is_pure && e3.value == 9;

    // 3. Strict fail-closed purity rejection (`#impureWatchProbe` = -4) on ALL 9 impure probes.
    local ibs = {impure_lit};
    local s_imp = wp_scan_and_hash_prod(ibs);
    local imp_all_rej = loop i {{
        while i < s_imp.probe_count;
        initial all_bad = s_imp.probe_count == 9;
        local st = s_imp.probe_starts[i] else #outOfBounds -> 0;
        local en = s_imp.probe_ends[i] else #outOfBounds -> 0;
        local ev = wp_eval_probe_slice(ibs, st, en, vh, vv);
        all_bad' = all_bad && !ev.ok && !ev.is_pure && ev.err == wp_err_impure();
    }}.all_bad;

    // 4. Fail-closed divByZero (-5), unboundVar (-6), malformed (-7), plus 1-click promote_watch_to_test_row.
    local ebs = {errs_lit};
    local s_err = wp_scan_and_hash_prod(ebs);
    local r_div0 = wp_eval_probe_slice(ebs, s_err.probe_starts[0] else #outOfBounds -> 0, s_err.probe_ends[0] else #outOfBounds -> 0, vh, vv);
    local r_unb = wp_eval_probe_slice(ebs, s_err.probe_starts[1] else #outOfBounds -> 0, s_err.probe_ends[1] else #outOfBounds -> 0, vh, vv);
    local r_mal = wp_eval_probe_slice(ebs, s_err.probe_starts[2] else #outOfBounds -> 0, s_err.probe_ends[2] else #outOfBounds -> 0, vh, vv);

    local prom_ok = promote_watch_to_test_row({one_lit}, 0, s_plain.prod_hash, vh, vv);
    local prom_stale = promote_watch_to_test_row({one_lit}, 0, s_plain.prod_hash + 1, vh, vv);
    local prom_imp = promote_watch_to_test_row(ibs, 0, s_imp.prod_hash, vh, vv);
    local prom_oob = promote_watch_to_test_row({one_lit}, 5, s_plain.prod_hash, vh, vv);
    local promote_all_ok =
        !r_div0.ok && r_div0.err == wp_err_div_by_zero()
        && !r_unb.ok && r_unb.err == wp_err_unbound_var()
        && !r_mal.ok && r_mal.err == wp_err_malformed()
        && prom_ok.ok && prom_ok.replace_line == 1 && prom_ok.eval_value == 42 && prom_ok.expect_hash == s_plain.prod_hash && prom_ok.edit_digest > 0
        && !prom_stale.ok && prom_stale.err == wp_err_hash_mismatch()
        && !prom_imp.ok && prom_imp.err == wp_err_impure()
        && !prom_oob.ok && prom_oob.err == wp_err_not_probe();

    (noop_ok, pure_ok, imp_all_rej, promote_all_ok, e0.value, e1.value, e2.value, e3.value)
}};
"#
    );
    assert_4way_lsp(
        "r9_lsp_watch_probes",
        &wp_src,
        &driver,
        "tuple:(bool:true,bool:true,bool:true,bool:true,int:42,int:92,int:5,int:9)",
    )
}

#[test]
fn r9_lsp_semantic_query_and_end_to_end_session_4way_parity() -> TestRes {
    let full_handlers = assemble_lsp_handlers()?;
    let expr_f = bytes_literal_expr(b"x + y * 2");
    let expr_g = bytes_literal_expr(b"  a  +   b * 2  // formatted differently\n");
    let expr_h = bytes_literal_expr(b"x * y + 2");
    let expr_k = bytes_literal_expr(b"y + x * 2");
    let expr_num1 = bytes_literal_expr(b"x + 12");
    let expr_num2 = bytes_literal_expr(b"x + 1 2");
    let watch_src = bytes_literal_expr(b"f(x) = x + 1;\n//> x + 1\n");

    let driver = format!(
        r#"
main() -> (bool, bool, bool, bool, int, int, int, int) = {{
    // 1. Alpha-normalizing expression hashing: f(x,y) == g(a,b) != h(x,y) != k(x,y), and `12` != `1 2`.
    local hx = sq_token_hash(Bytes(120), 0, 1);
    local hy = sq_token_hash(Bytes(121), 0, 1);
    local ha = sq_token_hash(Bytes(97), 0, 1);
    local hb = sq_token_hash(Bytes(98), 0, 1);
    local ah_f = sq_alpha_hash_expr({expr_f}, hx, hy);
    local ah_g = sq_alpha_hash_expr({expr_g}, ha, hb);
    local ah_h = sq_alpha_hash_expr({expr_h}, hx, hy);
    local ah_k = sq_alpha_hash_expr({expr_k}, hx, hy);
    local ah_n1 = sq_alpha_hash_expr({expr_num1}, hx, hy);
    local ah_n2 = sq_alpha_hash_expr({expr_num2}, hx, hy);
    local alpha_ok = ah_f == ah_g && ah_f != ah_h && ah_f != ah_k && ah_h != ah_k && ah_n1 != ah_n2;

    // 2. Semantic `--type` search (contravariant arg, covariant ret & failure atoms, units, pure/no-writes).
    local decls = [
        // id 10: (int | bool) -> int, pure (matches `int -> int | bool`!)
        DeclSig(decl_id: 10, alpha_hash: ah_f, arg_count: 1, arg0_mask: sq_mask_int() + sq_mask_bool(), arg1_mask: 0, ret_mask: sq_mask_int(), arg0_unit: 0, arg1_unit: 0, ret_unit: 0, fail_mask: sq_fail_none(), is_pure: true, writes_ext: false),
        // id 11: int -> (int | bool), pure (does NOT match `int -> int`, DOES match `int -> int | bool`)
        DeclSig(decl_id: 11, alpha_hash: ah_g, arg_count: 1, arg0_mask: sq_mask_int(), arg1_mask: 0, ret_mask: sq_mask_int() + sq_mask_bool(), arg0_unit: 0, arg1_unit: 0, ret_unit: 0, fail_mask: sq_fail_none(), is_pure: true, writes_ext: false),
        // id 12: f64[m] -> f64[m/s], pure (matches physical units m -> m/s)
        DeclSig(decl_id: 12, alpha_hash: ah_h, arg_count: 1, arg0_mask: sq_mask_f64(), arg1_mask: 0, ret_mask: sq_mask_f64(), arg0_unit: hov_unit_m(), arg1_unit: 0, ret_unit: hov_unit_m_per_s(), fail_mask: sq_fail_none(), is_pure: true, writes_ext: false),
        // id 13: int -> int | #notFound, pure (fails pure-return query `int -> int`, matches `int -> int | #notFound`)
        DeclSig(decl_id: 13, alpha_hash: ah_k, arg_count: 1, arg0_mask: sq_mask_int(), arg1_mask: 0, ret_mask: sq_mask_int(), arg0_unit: 0, arg1_unit: 0, ret_unit: 0, fail_mask: sq_fail_not_found(), is_pure: true, writes_ext: false),
        // id 14: int -> int, impure writer (excluded by `--pure` / `--no-writes`)
        DeclSig(decl_id: 14, alpha_hash: ah_f, arg_count: 1, arg0_mask: sq_mask_int(), arg1_mask: 0, ret_mask: sq_mask_int(), arg0_unit: 0, arg1_unit: 0, ret_unit: 0, fail_mask: sq_fail_none(), is_pure: false, writes_ext: true),
    ];
    local q_pure_int = QuerySig(arg_count: 1, arg0_mask: sq_mask_int(), arg1_mask: 0, ret_mask: sq_mask_int(), arg0_unit: 0, arg1_unit: 0, ret_unit: 0, fail_mask: sq_fail_none(), require_pure: true, require_no_writes: true);
    local q_fallible = QuerySig(arg_count: 1, arg0_mask: sq_mask_int(), arg1_mask: 0, ret_mask: sq_mask_int(), arg0_unit: 0, arg1_unit: 0, ret_unit: 0, fail_mask: sq_fail_not_found(), require_pure: true, require_no_writes: true);
    local q_unit_ok = QuerySig(arg_count: 1, arg0_mask: sq_mask_f64(), arg1_mask: 0, ret_mask: sq_mask_f64(), arg0_unit: hov_unit_m(), arg1_unit: 0, ret_unit: hov_unit_m_per_s(), fail_mask: sq_fail_none(), require_pure: true, require_no_writes: true);
    local q_unit_bad = QuerySig(arg_count: 1, arg0_mask: sq_mask_f64(), arg1_mask: 0, ret_mask: sq_mask_f64(), arg0_unit: hov_unit_deg_c(), arg1_unit: 0, ret_unit: hov_unit_m_per_s(), fail_mask: sq_fail_none(), require_pure: true, require_no_writes: true);
    local q_dimless_f64 = QuerySig(arg_count: 1, arg0_mask: sq_mask_f64(), arg1_mask: 0, ret_mask: sq_mask_f64(), arg0_unit: 0, arg1_unit: 0, ret_unit: 0, fail_mask: sq_fail_none(), require_pure: true, require_no_writes: true);
    local h_pi = sq_search_by_type(decls, q_pure_int);
    local h_fl = sq_search_by_type(decls, q_fallible);
    local h_uo = sq_search_by_type(decls, q_unit_ok);
    local h_ub = sq_search_by_type(decls, q_unit_bad);
    local h_df = sq_search_by_type(decls, q_dimless_f64);
    local type_ok = h_pi.len == 1 && (h_pi[0] else #outOfBounds -> -1) == 10
        && h_fl.len == 2
        && h_uo.len == 1 && (h_uo[0] else #outOfBounds -> -1) == 12
        && h_ub.len == 0
        && h_df.len == 0;

    // 3. O(1) `--by-hash` flat index + O(N) `--duplicates` grouping (`ah_f` has 3 decls: 10, 11, 14).
    local ids = [10, 11, 12, 13, 14];
    local ahs = [ah_f, ah_g, ah_h, ah_k, ah_f];
    local idx = sq_build_hash_index(ids, ahs);
    local by_h = sq_lookup_by_hash_all(idx, ah_f);
    local by_miss = sq_lookup_by_hash_all(idx, 123456789);
    local dups = sq_find_duplicates(ids, ahs);
    local hash_dup_ok = idx.ok
        && by_h.len == 3
        && by_miss.len == 0
        && sq_lookup_by_hash_scalar(idx, ah_f) > 0
        && sq_lookup_by_hash_scalar(idx, 123456789) == 0
        && dups.ok && dups.duplicate_groups == 1 && dups.duplicate_decls == 3;

    // 4. Full end-to-end `lsp_run_feature_session` integrating all 4 submodules.
    local spans = hov_build_synthetic_index(4);
    local defs = def_build_synthetic_index(4);
    local sess = lsp_run_feature_session(
        spans, defs, [0, 1], [0, 4], [4, 5], [6, 4], [1, 4],
        {watch_src}, [wp_ident_key(Bytes(120), 0, 1)], [41], decls, q_pure_int, ids, ahs, ah_f,
    );
    local sess_ok = sess.ok && sess.sem_tokens_valid && sess.watch_eval_val == 42 && sess.promote_ok
        && sess.type_hits == 1 && sess.hash_hits == 3 && sess.dup_groups == 1;

    (alpha_ok, type_ok, hash_dup_ok, sess_ok, sess.watch_eval_val, sess.type_hits, sess.hash_hits, sess.dup_groups)
}};
"#
    );
    assert_4way_lsp(
        "r9_lsp_semantic_query_and_session",
        &full_handlers,
        &driver,
        "tuple:(bool:true,bool:true,bool:true,bool:true,int:42,int:1,int:3,int:1)",
    )
}
