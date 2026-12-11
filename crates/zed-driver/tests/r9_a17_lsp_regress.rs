//! Regression tests for `A17` WP-D (`lsp_core*` and `lsp_handlers*`):
//! - `P1-1`: `lsp_frame_envelope` writes UTF-8 byte length (not code-point count) and round-trips through `lsp_parse_frame_header`
//! - `P1-3`: `watch_probes` ignores `//>` lines inside `"""..."""` and `/*...*/` while keeping `prod_hash` sensitive to their contents
//! - `P1-4`: `wp_ident_key` injective variable lookup distinguishes `"Ab"` from `"BA"`
//! - `P1-8`: `dag.zed` exported `iface_hash` is history-independent across `X -> Y -> X -> Y`
//! - `NEW-P1-1`: `SealedSpanIndex` / `SealedDefIndex` negative compile checks, overlap refusal (`#badIndex`), and sealed == unsealed parity
//!
//! Verified under 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel),
    )?)
}

fn bytes_lit(raw: &[u8]) -> String {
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

fn assert_4way(tag: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn lsp_frame_envelope_utf8_byte_len() -> TestRes {
    let lsp_src = load_zed("zed/tooling/lsp_core.zed")?;
    let body = "{\"m\":\"é\"}";
    assert_eq!(body.chars().count(), 9);
    assert_eq!(body.len(), 10);
    let want_prefix = format!("Content-Length: {}\r\n\r\n", body.len());
    let body_lit = bytes_lit(body.as_bytes());
    let pref_lit = bytes_lit(want_prefix.as_bytes());
    let want_len = body.len();

    let driver = format!(
        r#"
local starts_with_bytes(hay: Bytes, pref: Bytes) -> bool =
    if hay.len < pref.len {{
        false
    }} else {{
        loop i {{
            while i < pref.len;
            initial .ok = true;
            a = hay[i] else #outOfBounds -> -1;
            b = pref[i] else #outOfBounds -> -2;
            ok' = ok && a == b;
        }}.ok
    }};

main() -> (bool, bool, int) = {{
    framed = lsp_frame_envelope({body_lit});
    pref_ok = starts_with_bytes(framed, {pref_lit});
    parsed = lsp_parse_frame_header(framed);
    (pref_ok, parsed.ok, parsed.declared_len)
}};
"#
    );
    let full = format!("{lsp_src}\n\n{driver}\n");
    assert_4way(
        "r9_a17_lsp_frame_utf8",
        &full,
        &format!("tuple:(bool:true,bool:true,int:{want_len})"),
    )
}

#[test]
fn watch_probes_context_and_injective_var_lookup() -> TestRes {
    let wp_src = load_zed("zed/tooling/lsp_handlers/watch_probes.zed")?;
    let tq1 = bytes_lit(b"s = \"\"\"\n//> 1 + 1\n\"\"\";\n");
    let tq2 = bytes_lit(b"s = \"\"\"\n//> 2 + 2\n\"\"\";\n");
    let bc1 = bytes_lit(b"/*\n//> 1\n*/\n");
    let bc2 = bytes_lit(b"/*\n//> 2\n*/\n");
    let pos_ctrl = bytes_lit(b"x = 1;\n//> x + 1\n");
    let ab = bytes_lit(b"Ab");
    let ba = bytes_lit(b"BA");
    let probe_ba = bytes_lit(b"BA + 1");

    let driver = format!(
        r#"
main() -> (bool, bool, bool, bool, bool, int) = {{
    s_tq1 = wp_scan_and_hash_prod({tq1});
    s_tq2 = wp_scan_and_hash_prod({tq2});
    tq_ok = s_tq1.probe_count == 0 && s_tq2.probe_count == 0
        && s_tq1.prod_hash != s_tq2.prod_hash;

    s_bc1 = wp_scan_and_hash_prod({bc1});
    s_bc2 = wp_scan_and_hash_prod({bc2});
    bc_ok = s_bc1.probe_count == 0 && s_bc2.probe_count == 0
        && s_bc1.prod_hash != s_bc2.prod_hash;

    s_pos = wp_scan_and_hash_prod({pos_ctrl});
    pos_ok = s_pos.probe_count == 1;

    k_ab = wp_ident_key({ab}, 0, 2);
    k_ba = wp_ident_key({ba}, 0, 2);
    r_miss = wp_eval_probe_slice({probe_ba}, 0, 6, [k_ab], [7]);
    r_hit = wp_eval_probe_slice({probe_ba}, 0, 6, [k_ba], [7]);
    miss_ok = !r_miss.ok && r_miss.err == wp_err_unbound_var();
    hit_ok = r_hit.ok;
    (tq_ok, bc_ok, pos_ok, miss_ok, hit_ok, r_hit.value)
}};
"#
    );
    let full = format!("{wp_src}\n\n{driver}\n");
    assert_4way(
        "r9_a17_watch_probes",
        &full,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,int:8)",
    )
}

#[test]
fn dag_export_early_cutoff_history_independent() -> TestRes {
    let dag_src = load_zed("zed/tooling/lsp_core/dag.zed")?;
    let driver = r#"
main() -> (bool, bool, bool) = {
    d0 = LspDag(
        node_count: 3, edge_count: 2, epoch: 0,
        ranks: [0, 1, 2], succ_off: [0, 1, 2, 2],
        succ_dst: [1, 2], succ_dom_mask: [31, 31],
        export_mask: [31, 31, 31],
        body_hash: [10, 20, 30], iface_hash: [100, 200, 300], val_hash: [100, 200, 300],
        dirty_stamp: [0, 0, 0], queued_stamp: [0, 0, 0],
        pending_stamp: [0, 0, 0], pending_xor: [0, 0, 0],
        eval_count: [0, 0, 0], memo_refcount: [1, 1, 1], memo_live: [1, 1, 1],
    );
    e1 = dag_apply_edit(d0, 0, 11, 500, dom_all());
    b1 = dag_get(e1.dag.iface_hash, 1, -1);
    c1 = dag_get(e1.dag.iface_hash, 2, -2);
    e2 = dag_apply_edit(e1.dag, 0, 10, 100, dom_all());
    e3 = dag_apply_edit(e2.dag, 0, 11, 500, dom_all());
    b3 = dag_get(e3.dag.iface_hash, 1, -3);
    c3 = dag_get(e3.dag.iface_hash, 2, -4);
    (e1.ok && e2.ok && e3.ok, b1 == b3, c1 == c3)
};
"#;
    let full = format!("{dag_src}\n\n{driver}\n");
    assert_4way(
        "r9_a17_dag_history_indep",
        &full,
        "tuple:(bool:true,bool:true,bool:true)",
    )
}

const SEALED_INDEX_DRIVER: &str = r#"
main() -> (bool, bool, bool, bool) = {
    bad_sp = SpanFactIndex(
        file_id: 1, start_off: [0, 4], end_off: [8, 10],
        line: [0, 0], col: [0, 4], ty_tag: [1, 1],
        has_lo: [0, 0], lo: [0, 0], has_hi: [0, 0], hi: [0, 0],
        unit_id: [0, 0], facet_mask: [0, 0], stratum: [0, 0],
        fail_atom_mask: [0, 0], sym_id: [1, 2],
    );
    overlap_bad = match hov_seal_index(bad_sp) { #badIndex -> true, _ -> false };

    sp = hov_build_synthetic_index(8);
    df = def_build_synthetic_index(8);
    sp_eq = match hov_seal_index(sp) {
        #badIndex -> false,
        s -> {
            positions = [2, 22, 62];
            loop i {
                while i < 3;
                initial .eq = true;
                p = positions[i] else #outOfBounds -> 0;
                a = lsp_handle_hover_sealed(s, sp.file_id, p);
                b = lsp_handle_hover(sp, sp.file_id, p);
                eq' = eq && a.ok == b.ok && a.span_idx == b.span_idx
                    && a.ty_tag == b.ty_tag && a.unit_id == b.unit_id;
            }.eq
        },
    };
    df_eq = match def_seal_index(df) {
        #badIndex -> false,
        s -> {
            positions = [2, 22, 62];
            loop i {
                while i < 3;
                initial .eq = true;
                p = positions[i] else #outOfBounds -> 0;
                a = lsp_handle_definition_sealed(s, df.file_id, p);
                b = lsp_handle_definition(df, df.file_id, p);
                eq' = eq && a.ok == b.ok && a.file_id == b.file_id
                    && a.line == b.line && a.col == b.col;
            }.eq
        },
    };
    bad_df = DefIndex(
        file_id: 1, ref_start: [0, 3], ref_end: [5, 8],
        def_file: [1, 1], def_line: [1, 2], def_col: [0, 0],
        def_kind: [1, 1], def_sym_id: [1, 2], def_valid: [1, 1],
    );
    def_overlap_bad = match def_seal_index(bad_df) { #badIndex -> true, _ -> false };
    (overlap_bad, def_overlap_bad, sp_eq, df_eq)
};
"#;

#[test]
fn sealed_span_and_def_index_capabilities() -> TestRes {
    let hov_src = load_zed("zed/tooling/lsp_handlers/hover_inlay.zed")?;
    let def_src = load_zed("zed/tooling/lsp_handlers/tokens_nav.zed")?;

    let bad_span = format!(
        "{hov_src}\n\nmain() -> int = {{ s = SealedSpanIndex(idx: hov_build_synthetic_index(2)); s.idx.file_id }};\n"
    );
    let u_bad_span = compile_source_with_mode(
        "neg_sealed_span.zed",
        &bad_span,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        u_bad_span.has_errors(),
        "SealedSpanIndex(...) without private seal token must fail to compile"
    );

    let bad_def = format!(
        "{def_src}\n\nmain() -> int = {{ s = SealedDefIndex(idx: def_build_synthetic_index(2)); s.idx.file_id }};\n"
    );
    let u_bad_def = compile_source_with_mode(
        "neg_sealed_def.zed",
        &bad_def,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        u_bad_def.has_errors(),
        "SealedDefIndex(...) without private seal token must fail to compile"
    );

    let full = format!("{hov_src}\n\n{def_src}\n\n{SEALED_INDEX_DRIVER}\n");
    assert_4way(
        "r9_a17_sealed_indexes",
        &full,
        "tuple:(bool:true,bool:true,bool:true,bool:true)",
    )
}
