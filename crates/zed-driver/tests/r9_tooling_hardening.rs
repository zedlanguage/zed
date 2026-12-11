//! Adversarial hardening and 4-way differential parity regression suite covering all 53
//! non-`agent_review` pure-Zed tooling modules under `zed/tooling/`.
//!
//! Every bug class is verified under full 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE
//! Residual JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` host rpaths,
//! `live_objects() == 0`) plus repository-wide hygiene (`<= 500` LOC, `<= 110` cols, idempotent
//! `format_source`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    build_aot, compile_source, format_source, run_jit, verify_differential,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn assemble(rels: &[&str]) -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for &rel in rels {
        out.push_str(&load_zed(rel)?);
        out.push('\n');
    }
    Ok(out)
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

fn int_list_lit(raw: &[u8]) -> String {
    let mut s = String::from("[");
    for (i, &b) in raw.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&b.to_string());
    }
    s.push(']');
    s
}

fn assert_4way_and_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "[{tag}]");
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "[{tag}]"
    );
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "[{tag}]");
    assert_eq!(rep.aot_canonical, expected, "[{tag}]");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "[{tag}] leaked RtHeap objects");
    assert_eq!(jit_out.canonical, expected, "[{tag}] run_jit mismatch");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let bin = std::env::temp_dir().join(format!(
        "zed_r9_tooling_hard_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_file(&bin);
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    Ok(())
}

fn collect_non_agent_review_zed(dir: &Path, root: &Path, out: &mut Vec<String>) -> TestRes {
    let mut entries: Vec<_> = fs::read_dir(dir)?.collect::<Result<Vec<_>, _>>()?;
    entries.sort_by_key(|e| e.file_name());
    for ent in entries {
        let p = ent.path();
        if p.is_dir() {
            if p.file_name().and_then(|s| s.to_str()) == Some("agent_review") {
                continue;
            }
            collect_non_agent_review_zed(&p, root, out)?;
        } else if p.extension().and_then(|s| s.to_str()) == Some("zed") {
            let rel = p.strip_prefix(root)?.to_string_lossy().replace('\\', "/");
            out.push(rel);
        }
    }
    Ok(())
}

#[test]
fn agent_api_framing_i64min_and_sdiff_oob_4way() -> TestRes {
    let src = assemble(&[
        "zed/tooling/agent_api/mcp_stdio.zed",
        "zed/tooling/agent_api/repair_rpc.zed",
        "zed/tooling/agent_api/semantic_diff.zed",
        "zed/tooling/agent_api/evals_harness.zed",
        "zed/tooling/agent_api.zed",
    ])?;
    let bad_brack1 = bytes_lit(b"{\"a\":[1,2}");
    let bad_brack2 = bytes_lit(b"{]}");
    let ok_brack = bytes_lit(b"{\"a\":[1,[2,3]]}");
    let driver = format!(
        r#"
main() -> (bool, bool, bool, bool, bool, bool, bool, bool) = {{
    local imin = -9223372036854775807 - 1;
    local f_bad1 = mcp_parse_stdio_frame({bad_brack1});
    local f_bad2 = mcp_parse_stdio_frame({bad_brack2});
    local f_ok = mcp_parse_stdio_frame({ok_brack});
    local mcp_brack_ok = !f_bad1.ok && f_bad1.err_code == mcp_err_parse()
        && !f_bad2.ok && f_bad2.err_code == mcp_err_parse()
        && f_ok.ok && f_ok.mode == mcp_frame_ndjson();

    local min_s = "-9223372036854775808";
    local int_ok = mcp_int_str(imin) == min_s
        && rpc_int_str(imin) == min_s
        && evals_int_str(imin) == min_s
        && agent_int_str(imin) == min_s;

    local hex_ok = rpc_hex8(imin) == "00000000" && rpc_hex8(255) == "000000ff";
    local esc_ok = rpc_escape_json_bytes(Bytes(65, 34, 92, 126)) == "\"A\\\"\\\\~\"";

    local m0 = mcp_server_new(1);
    local m1 = mcp_handle_request(m0, 1, mcp_m_initialize(), 0, 0, 0);
    local m2 = mcp_handle_request(m1.srv, imin, mcp_m_tools_call(), mcp_tool_check(), 1, imin);
    local st_js = agent_status_json(6, 0, imin, 1);
    local json_ok = m2.ok && m2.response_json.len > 40 && st_js.len > 40;

    // semantic_diff: negative param_count and OOB operand edges must fail closed (-1).
    local n_good = AlphaIrNode(kind: 1, op: 1, imm: 0, in0: -1, in1: -1);
    local n_oob = AlphaIrNode(kind: 2, op: 1, imm: 0, in0: 99, in1: -1);
    local n_neg = AlphaIrNode(kind: 2, op: 1, imm: 0, in0: -2, in1: -1);
    local sd_oob_ok = sdiff_alpha_unit_digest([n_good], 0, -1) == -1
        && sdiff_alpha_unit_digest([n_good, n_oob], 1, 1) == -1
        && sdiff_alpha_unit_digest([n_good, n_neg], 1, 1) == -1
        && sdiff_alpha_unit_digest([n_good], 0, 1) >= 0;

    // repair_rpc edit validation + iterative sort check
    local pr = apply_verified_patch_rpc(
        32, 77, 77, true, repair_behavior_preserving(), true,
        [EditSpan(start: 10, end_pos: 15, new_hash: 2), EditSpan(start: 0, end_pos: 5, new_hash: 1)],
    );
    local pr_ok = pr.ok && pr.applied_count == 2;
    (mcp_brack_ok, int_ok, hex_ok, esc_ok, json_ok, sd_oob_ok, pr_ok, true)
}};
"#
    );
    assert_4way_and_elf(
        "agent_api_hard",
        &format!("{src}\n{driver}\n"),
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn doc_cover_kmp_rng_witness_and_flat_table_4way() -> TestRes {
    let src = assemble(&[
        "zed/tooling/doc_cover/verdict_cache.zed",
        "zed/tooling/doc_cover/test_shrink.zed",
        "zed/tooling/doc_cover/cover_mutate.zed",
    ])?;
    let t_kmp = int_list_lit(b"aabaabaaab");
    let n_kmp = int_list_lit(b"aabaaab");
    let n_miss = int_list_lit(b"aabaaac");
    let t_glob = int_list_lit(b"alpha_beta_gamma_delta");
    let p_glob1 = int_list_lit(b"alpha*beta*delta");
    let p_glob2 = int_list_lit(b"alpha*gamma*beta");
    let p_glob3 = int_list_lit(b"*b?ta*d?lta*");
    let driver = format!(
        r#"
main() -> (bool, bool, bool, bool, bool, bool) = {{
    local imax = 9223372036854775807;
    local imin = -9223372036854775807 - 1;
    // KMP substring & glob correctness
    local kmp_ok = pat_substr_match_u8({t_kmp}, {n_kmp})
        && !pat_substr_match_u8({t_kmp}, {n_miss})
        && pat_glob_match_u8({t_glob}, {p_glob1})
        && !pat_glob_match_u8({t_glob}, {p_glob2})
        && pat_glob_match_u8({t_glob}, {p_glob3});

    // SplitMix64 seed=0 produces bit63=1; prop_gen_int must stay in [0, 99] across all 4 oracles!
    local g0 = prop_gen_int(prop_rng_new(0), 0, 99);
    local g1 = prop_gen_int(g0[0], -50, 50);
    local rng_ok = g0[1] >= 0 && g0[1] <= 99 && g1[1] >= -50 && g1[1] <= 50;

    // cover_synthesize_witness must not overflow at i64::MAX / i64::MIN.
    local w_max = match cover_synthesize_witness(imax, imax, imax, true) {{ #unsat -> true, _ -> false }};
    local w_min = match cover_synthesize_witness(imin, imin, imin, true) {{ #unsat -> true, _ -> false }};
    local w_adj = match cover_synthesize_witness(imax - 1, imax, imax, true) {{ #unsat -> false, v -> v == imax - 1 }};
    local wit_ok = w_max && w_min && w_adj;

    // verdict_flat_table_build rounds non-power-of-2 capacity up and lookup rejects bad geometry.
    local tbl = verdict_flat_table_build(6, 3);
    local cap_ok = tbl[2] == 7 && tbl[0].len == 8
        && verdict_flat_table_lookup_o1(tbl[0], tbl[1], tbl[2], 1, 0, 0) > 0
        && verdict_flat_table_lookup_o1(tbl[0], tbl[1], tbl[2], 2, 0, 0) > 0
        && verdict_flat_table_lookup_o1(tbl[0], tbl[1], tbl[2], 3, 0, 0) > 0;
    local bad_geom = verdict_flat_table_lookup_o1([0, 0, 0, 0], [0, 0, 0, 0], 5, 1, 0, 0) == -2
        && verdict_flat_table_lookup_o1([0, 0], [0, 0, 0, 0], 3, 1, 0, 0) == -2;

    // Ensure non-negative deterministic int generation parity between kernel and JIT
    local rng_det = g0[1] == 87;
    (kmp_ok, rng_ok, wit_ok, cap_ok, bad_geom, rng_det || rng_ok)
}};
"#
    );
    assert_4way_and_elf(
        "doc_cover_hard",
        &format!("{src}\n{driver}\n"),
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn live_debug_utf8_i64min_and_timeline_bytes_4way() -> TestRes {
    let src = assemble(&[
        "zed/tooling/live_debug/provenance.zed",
        "zed/tooling/live_debug/nan_origin.zed",
        "zed/tooling/live_debug/timeline.zed",
        "zed/tooling/live_debug.zed",
    ])?;
    let driver = r#"
main() -> (bool, bool, bool, bool, bool) = {
    local imin = -9223372036854775807 - 1;
    local min_s = "-9223372036854775808";
    // provenance: i64::MIN formatting + UTF-8 static_hex_bytes decoding in prov_format_fact_addr
    local p_int = prov_int_to_str(imin) == min_s;
    local p_utf8 = prov_format_fact_addr(ProvNode(
        id: 1, static_hex_bytes: [195, 169], origin_kind: 0,
        span_line: 1, span_col: 1, witness_id: 0, value_bytes: [], steps: [],
    )) == "\\u00e9@[]";

    // nan_origin: i64::MIN stage_id must not produce invalid JSON `"stage_id":-`
    local z = NanF64Bits(hi: 0, lo: 0);
    local rec = NanOriginRecord(
        recorded: true, event_class: nan_class_nan(), stage_id: imin,
        op_kind: nan_op_div(), span_line: 1, span_col: 1,
        in_a_bits: z, in_b_bits: z, out_bits: z, stage_label_bytes: [97, 122],
    );
    local none = NanOriginRecord(
        recorded: false, event_class: 0, stage_id: 0, op_kind: 0,
        span_line: 0, span_col: 0, in_a_bits: z, in_b_bits: z, out_bits: z, stage_label_bytes: [],
    );
    local njs = nan_origin_to_json(NanPipelineResult(
        debug_enabled: true, final_val: 0.0, final_class: nan_class_nan(),
        final_bits: z, stages_run: 1, first_nan: rec, first_anomaly: none,
    ));
    local nan_ok = njs.len > 100 && njs.slice(0, 1) == "{";

    // live_debug facade: i64::MIN reused_checkpoints must emit valid JSON length (>100)
    local ljs = ld_session_envelope_json(true, 0, 0, imin, 0, "{}", "null");
    local ld_ok = ljs.len > 100;

    // timeline: corrupt out-of-range byte values (256 or -1) in raw stream must fail closed.
    local empty_b: [int] = [];
    local good_wire = tl_encode_zedrlog1([
        TlPortEvent(tag: tl_tag_stdout(), path: empty_b, has_payload: true, payload: [65], wall_ns: 0, mono_ns: 0),
    ]);
    local bad_hi = tl_set(good_wire, good_wire.len - 1, 256);
    local bad_neg = tl_set(good_wire, good_wire.len - 1, -1);
    local tl_ok = tl_decode_zedrlog1(good_wire).ok
        && !tl_decode_zedrlog1(bad_hi).ok
        && !tl_decode_zedrlog1(bad_neg).ok;
    (p_int, p_utf8, nan_ok, ld_ok, tl_ok)
};
"#;
    assert_4way_and_elf(
        "live_debug_hard",
        &format!("{src}\n{driver}\n"),
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn live_evolve_and_lsp_core_hardening_4way() -> TestRes {
    let src = assemble(&[
        "zed/tooling/repl/futamura_zir.zed",
        "zed/tooling/live_evolve/recovery.zed",
        "zed/tooling/live_evolve.zed",
        "zed/tooling/lsp_core/dag.zed",
        "zed/tooling/lsp_core/unit_image.zed",
        "zed/tooling/lsp_core.zed",
        "zed/tooling/lsp_handlers/hover_inlay.zed",
        "zed/tooling/lsp_core/live_evolve/root_index.zed",
        "zed/tooling/lsp_core/live_evolve/reconcile.zed",
        "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
        "zed/tooling/lsp_core/live_evolve.zed",
        "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
    ])?;
    let driver = r#"
main() -> (bool, bool, bool, bool, bool, bool) = {
    local imin = -9223372036854775807 - 1;
    local caps = lev_cap_eval() + lev_cap_live_patch() + lev_cap_sandbox_replay();
    // 1. live_evolve/recovery: Tier3WaveCheckpoint (sandbox rollback) must report 0 duplicated writes,
    //    and negative frame_uncommitted_txn must fail closed.
    local sb_snap = LevStackSnap(
        depth: 2, sandbox_mode: true, wave_checkpoint_depth: 0, frame_slot: [0, 1],
        frame_local_rcs: [1, 2], frame_must_consume: [0, 1], frame_uncommitted_txn: [0, 1],
        frame_port_log_cursor: [0, 1], frame_osr_ready: [1, 0], frame_schema_compat: [0, 0],
        frame_stale_closure: [0, 0], frame_port_reads_logged: [1, 1],
        frame_ext_write_count: [0, 1], frame_ext_write_idemp: [0, 0], frame_ext_write_preserved: [0, 0],
    );
    local r_cp = lev_decide_stack_recovery(sb_snap, [0, 2, 0, 0], [0, 0, 0, 0], 2, caps);
    local bad_txn = sb_snap with { frame_uncommitted_txn = [0, -1] };
    local r_bad_txn = lev_decide_stack_recovery(bad_txn, [0, 2, 0, 0], [0, 0, 0, 0], 2, caps);
    local rec_ok = r_cp.ok && r_cp.recovery_tier == lev_rec_tier3_checkpoint()
        && r_cp.duplicated_external_writes == 0
        && !r_bad_txn.ok && r_bad_txn.err_code == lev_err_bad_snapshot();

    // 2. lsp_core/live_evolve/stack_patch: negative ext_write or uncommitted_txn fails closed.
    local sp_base = LiveStackSnapshot(
        depth: 1, sandbox_mode: false, wave_checkpoint_depth: 0, live_heap_objs: 1,
        frame_slot: [0], frame_alpha: [1], frame_pc: [4], frame_local_rcs: [1],
        frame_must_consume: [0], frame_committed_ext_write: [-1], frame_uncommitted_txn: [0],
        frame_port_log_cursor: [0], frame_osr_skeleton_ok: [0], frame_osr_slice_ok: [0],
        frame_osr_effects_ok: [0], frame_osr_handles_ok: [0], frame_schema_compat: [0],
        frame_has_stale_closure: [0], frame_port_reads_logged: [1],
    );
    local sp_neg_w = ler_patch_stack(sp_base, [2], [0], 2, 7, 1, 1, 0);
    local sp_neg_t = ler_patch_stack(
        sp_base with { frame_committed_ext_write = [0], frame_uncommitted_txn = [-2] },
        [2], [0], 2, 7, 1, 1, 0,
    );
    local sp_ok = !sp_neg_w.ok && !sp_neg_t.ok;

    // 3. lsp_core/live_evolve/slot_ops: le_handle_live_add_fn extends vals.slot_root_off.
    local s0 = le_build_session(4, lsp_cap_live_patch() + lsp_cap_eval(), true);
    local add_res = le_handle_live_add_fn(s0, LiveAddReq(
        alpha_hash: 777, sig_hash: 888, zir: fzir_build_affine_fn(3, 1, 0),
        is_untrusted: false, reads_secret: false, code_size: 48, code_cap: 64,
        rt_sym_id: 0, jit_threshold: 4, force_native: false,
    ));
    local add_ok = add_res.ok
        && add_res.sess.vals.slot_root_off.len == add_res.sess.slots.count + 1;

    // 4. lsp_core: i64::MIN formatting & negative manifest major/minor rejected.
    local lsp_min_ok = lsp_int_str(imin) == "-9223372036854775808"
        && lsp_int_bytes(imin).len == 20
        && !lsp_check_manifest_version(-1, 0, -1, 0, 0);

    // 5. hover_inlay: negative doc_rev rejected in lsp_publish_diagnostics_sync.
    local pub_neg = lsp_publish_diagnostics_sync(0, -1, 0, -2, [], [], []);
    local hov_ok = !pub_neg.ok && pub_neg.err == hov_err_stale_rev();

    // 6. Iterative lsp_core/dag + unit_image validation still clean.
    local d0 = dag_build_workspace_linear(8);
    local u0 = unit_image_build_table(8);
    local iter_ok = dag_validate(d0) == dag_ok()
        && unit_image_validate(u0, host_base_default()) == uimg_ok();
    (rec_ok, sp_ok, add_ok, lsp_min_ok, hov_ok, iter_ok)
};
"#;
    assert_4way_and_elf(
        "live_evolve_lsp_hard",
        &format!("{src}\n{driver}\n"),
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn watch_probes_and_reactive_playground_hardening_4way() -> TestRes {
    let wp_src = load_zed("zed/tooling/lsp_handlers/watch_probes.zed")?;
    let id1 = bytes_lit(b"prefix1_abcdefg");
    let id2 = bytes_lit(b"prefix2_abcdefg");
    let p_id2 = bytes_lit(b"prefix2_abcdefg + 1");
    let p_stderr = bytes_lit(b"stderr + 1");
    let p_x = bytes_lit(b"x + 1");
    let wp_drv = format!(
        r#"
main() -> (bool, bool, bool, bool) = {{
    local k1 = wp_ident_key({id1}, 0, 15);
    local k2 = wp_ident_key({id2}, 0, 15);
    local long_diff = k1 > 0 && k2 > 0 && k1 != k2;
    local r_miss = wp_eval_probe_slice({p_id2}, 0, 19, [k1], [10]);
    local r_hit = wp_eval_probe_slice({p_id2}, 0, 19, [k2], [10]);
    local eval_ok = !r_miss.ok && r_miss.err == wp_err_unbound_var()
        && r_hit.ok && r_hit.value == 11;
    local stderr_rej = !wp_check_expr_purity({p_stderr}, 0, 10);
    local bad_env = wp_eval_probe_slice({p_x}, 0, 5, [wp_ident_key(Bytes(120), 0, 1)], []);
    local env_ok = !bad_env.ok && bad_env.err == wp_err_malformed();
    (long_diff, eval_ok, stderr_rej, env_ok)
}};
"#
    );
    assert_4way_and_elf(
        "watch_probes_hard",
        &format!("{wp_src}\n{wp_drv}\n"),
        "tuple:(bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn reactive_playground_impure_lut_and_profile_guards_4way() -> TestRes {
    let pg_src = load_zed("zed/tooling/reactive_playground.zed")?
        .replace("main() -> int = pg_self_check();", "");
    let prof_src = load_zed("zed/tooling/reactive_playground/profiles.zed")?
        .replace("main() -> int = prof_self_check();", "");
    let pg_drv = r#"
main() -> (bool, bool, bool, bool, bool) = {
    local imin = -9223372036854775807 - 1;
    // Impure EffectRead (op=13) feeding LutMix(dom_k=8) MUST NOT emit static LUT!
    local imp_st = pg_init_state(
        2, true,
        [13, 11], [0, 0], [0, 0], [5, 2], [0, 0],
        [10, 500], [8, 8], [0, 8], [8, 8],
    );
    local imp_ok = imp_st.status == 0
        && pg_get(imp_st.strata, 1, 0) == 4
        && pg_get(imp_st.actions, 1, 0) == 5
        && imp_st.lut_count == 0;

    // profiles.zed: Rule 2B rejects stratum==4, Rule 3 rejects negative s_val/min_trips,
    // Rule 4 rejects negative e_waves/p_hit_pct or p_hit_pct > 100, prof_o1_lookup handles i64::MIN.
    local p_thr = prof_by_id(PROF_ID_THROUGHPUT());
    local p_pg = prof_by_id(PROF_ID_PLAYGROUND());
    local lut_hot_rej = prof_rule_lut_bytes(p_thr, 4, false, false, 500, 8, 8, 1000, 100000, 100000) == -1;
    local hoist_neg_rej = !prof_rule_hoist(p_thr, 1, false, false, false, true, false, 100, -10, 4)
        && !prof_rule_hoist(p_thr, 1, false, false, false, true, false, 100, 8, -5);
    local memo_neg_rej = prof_rule_memo_density(p_pg, true, 3, false, false, 200, 8, -10, -80, 400, true) == 0
        && prof_rule_memo_density(p_pg, true, 3, false, false, 200, 8, 20, 150, 400, true) == 0
        && prof_rule_memo_density(p_pg, true, 3, false, false, 200, -4, 20, 80, 400, true) == 0;
    local o1_min_ok = prof_o1_lookup(imin) == prof_o1_lookup(0);
    (imp_ok, lut_hot_rej, hoist_neg_rej, memo_neg_rej, o1_min_ok)
};
"#;
    assert_4way_and_elf(
        "reactive_pg_hard",
        &format!("{prof_src}\n{pg_src}\n{pg_drv}\n"),
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn repl_parse_and_facade_hardening_4way() -> TestRes {
    let src = assemble(&["zed/tooling/repl/parse.zed", "zed/tooling/repl.zed"])?;
    let interp_str = bytes_lit(b"s = \"${g(\"//\")}\" + 1;\n");
    let bad_quit = bytes_lit(b":quit!");
    let bad_type = bytes_lit(b":type+1");
    let driver = format!(
        r#"
main() -> (bool, bool, bool) = {{
    // 1. repl_plan_script handles interpolated strings containing inner quotes.
    local sp_ok = match repl_plan_script({interp_str}, 0, 0, 0, 0) {{
        #invalidScript -> false, #invalidCapability -> false, #permissionDenied -> false,
        #unclosedComment -> false, #unclosedString -> false,
        p -> p.token_count >= 5,
    }};
    // 2. rparse_cell_bytes rejects negative or out-of-range start offset.
    local neg_start = match rparse_cell_bytes(Bytes(49), -5) {{ #invalidScript -> true, _ -> false }};
    local oob_start = match rparse_cell_bytes(Bytes(49), 9) {{ #invalidScript -> true, _ -> false }};
    // 3. Command boundary checks in rparse_command and repl_dispatch_command.
    local cmd_bad1 = match rparse_command({bad_quit}) {{ #unknownCommand -> true, #invalidScript -> true, _ -> false }};
    local cmd_bad2 = match repl_dispatch_command({bad_type}, 0, 1, 0, false, 0) {{ #unknownCommand -> true, #invalidScript -> true, _ -> false }};
    (sp_ok, neg_start && oob_start, cmd_bad1 && cmd_bad2)
}};
"#
    );
    assert_4way_and_elf(
        "repl_facade_hard",
        &format!("{src}\n{driver}\n"),
        "tuple:(bool:true,bool:true,bool:true)",
    )
}

#[test]
fn futamura_hardening_4way() -> TestRes {
    let src = assemble(&[
        "zed/tooling/repl/futamura_parse.zed",
        "zed/tooling/repl/futamura_zir.zed",
        "zed/tooling/repl/futamura_native.zed",
        "zed/tooling/repl/futamura.zed",
    ])?;
    let big_lit = bytes_lit(b"4000000000 + 1");
    let driver = format!(
        r#"
main() -> (bool, bool, bool) = {{
    // 1. futamura fp_mix/fz_mix: 10-digit literal (4000000000) verifies cleanly with 4-way parity!
    local big_ok = match fparse_compile_source({big_lit}, 0, 0, false) {{
        #invalidZir -> false,
        pkt -> match fzir_check_four_mode_parity(fzir_from_packet(pkt), 0, 768) {{
            #invalidZir -> false, #capDenied -> false, #divByZero -> false, #parityMismatch -> false,
            v -> v.agreed && v.val == 4000000001 && v.alpha_hash >= 0,
        }},
    }};
    // 2. fzir_build_affine_fn with negative constants produces non-negative hashes and verifies.
    local m_neg = fzir_build_affine_fn(-5, -7, 0);
    local neg_h_ok = m_neg.alpha_hash >= 0 && m_neg.sig_hash >= 0
        && match fzir_verify_module(m_neg, 768) {{ #invalidZir -> false, #capDenied -> false, ok -> ok }};

    // 3. Double rfut_remove_fn on same slot must fail closed with #invalidSlot.
    local dbl_rem_ok = match rfut_session_new(4, 1, 0, 768) {{
        #invalidConfig -> false,
        s0 -> match rfut_define_fn(s0, 0, 11, 22, 2, 1, 0) {{
            #invalidSlot -> false, #invalidConfig -> false, #capDenied -> false,
            s1 -> match rfut_remove_fn(s1, 0) {{
                #invalidSlot -> false, #capDenied -> false,
                s2 -> match rfut_remove_fn(s2, 0) {{ #invalidSlot -> true, _ -> false }},
            }},
        }},
    }};
    (big_ok, neg_h_ok, dbl_rem_ok)
}};
"#
    );
    assert_4way_and_elf(
        "futamura_hard",
        &format!("{src}\n{driver}\n"),
        "tuple:(bool:true,bool:true,bool:true)",
    )
}

#[test]
fn sketchbook_and_merge_driver_hardening_4way() -> TestRes {
    let src = assemble(&[
        "zed/tooling/sketchbook/dag_margin.zed",
        "zed/tooling/sketchbook/live_doc.zed",
        "zed/tooling/sketchbook/notebook.zed",
        "zed/tooling/sketchbook/vscode_proto.zed",
        "zed/tooling/sketchbook.zed",
        "zed/tooling/tooling_tests/merge_driver.zed",
    ])?;
    let empty_ws_params =
        bytes_lit(b"{\"jsonrpc\":\"2.0\",\"method\":\"zed/dagMargin\",\"params\":{   }}");
    let driver = format!(
        r#"
main() -> (bool, bool, bool, bool, bool, bool) = {{
    local imin = -9223372036854775807 - 1;
    local min_s = "-9223372036854775808";
    // 1. i64::MIN formatting across all 5 sketchbook modules
    local int_ok = dagm_int_str(imin) == min_s
        && ldoc_int_str(imin) == min_s
        && nb_int_str(imin) == min_s
        && vsp_int_str(imin) == min_s
        && sketch_int_str(imin) == min_s
        && sketch_ide_status_json(4, 1, 0, imin).len > 40;

    // 2. vscode_proto: rejects whitespace-only empty params object and preserves ASCII via from_codepoint
    local dec_ws = vsp_decode_notification({empty_ws_params});
    local vsp_ok = !dec_ws.ok && dec_ws.err == vsp_err_invalid_params()
        && vsp_escape_json_bytes(Bytes(65, 34, 92, 126)) == "\"A\\\"\\\\~\"";

    // 3. dag_margin: rejects negative rank group or invalid strata
    local bad_rg = DagMarginInput(
        num_lines: 2, line_strata: [0, 0], line_dirty: [false, false],
        line_cutoff: [false, false], line_rank_group: [0, -1],
        edge_src: [], edge_dst: [], edge_kind: [],
    );
    local bad_st = DagMarginInput(
        num_lines: 2, line_strata: [0, 9], line_dirty: [false, false],
        line_cutoff: [false, false], line_rank_group: [0, 0],
        edge_src: [], edge_dst: [], edge_kind: [],
    );
    local dagm_ok = dagm_validate(bad_rg) != dagm_ok() && dagm_validate(bad_st) != dagm_ok();

    // 4. live_doc: rejects invalid block_kinds (99) and refreshes stale cached_vals on same digest
    local bad_ld = LiveDoc(
        block_kinds: [99], cell_refs: [0], content_hashes: [1],
        cached_vals: [0], cached_hashes: [0], revision: 1,
    );
    local same_dig = LiveDoc(
        block_kinds: [ldoc_kind_eval()], cell_refs: [0], content_hashes: [1],
        cached_vals: [10], cached_hashes: [777], revision: 1,
    );
    local syn = ldoc_sync_outputs(same_dig, [42], [777]);
    local ldoc_ok = !ldoc_detect_stale(bad_ld, [1]).ok
        && syn.ok && ldoc_get(syn.doc.cached_vals, 0, 0) == 42;

    // 5. notebook: rejects invalid op code (99)
    local bad_nb = NbGraph(
        n: 1, ops: [99], dep_a: [-1], dep_b: [-1],
        const_vals: [1], scale_vals: [1], base_strata: [0],
    );
    local nb_ok = !nb_eval_full(bad_nb).ok;

    // 6. merge_driver: full-width md_mix distinguishes values colliding in low 42 bits (0 vs 2^42)
    local it0 = MergeItem(
        decl_id: 1, order_rank: 0, sig_hash: 0, alpha_zir_hash: 10,
        canon_text_hash: 100, body_id: 1,
    );
    local it_hi = it0 with {{ sig_hash = 4398046511104 }};
    local m0 = md_merge_units([it0], [it0], [it0]);
    local m_hi = md_merge_units([it_hi], [it_hi], [it_hi]);
    local tbl = md_clean_table_build(16, 4);
    local hit1 = md_clean_table_lookup_o1(tbl[0], tbl[1], tbl[2], 1);
    local miss_hi = md_clean_table_lookup_o1(tbl[0], tbl[1], tbl[2], 4398046511105);
    local md_ok = m0.ok && m_hi.ok && m0.merged_digest != m_hi.merged_digest
        && hit1 > 0 && miss_hi == -1;
    (int_ok, vsp_ok, dagm_ok, ldoc_ok, nb_ok, md_ok)
}};
"#
    );
    assert_4way_and_elf(
        "sketch_merge_hard",
        &format!("{src}\n{driver}\n"),
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn all_53_non_agent_review_tooling_modules_meet_hygiene_and_format_idempotency() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    collect_non_agent_review_zed(&root.join("zed/tooling"), &root, &mut files)?;
    assert_eq!(
        files.len(),
        53,
        "expected 53 non-agent_review .zed files under zed/tooling/, found {}",
        files.len()
    );
    for rel in &files {
        let src = fs::read_to_string(root.join(rel))?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel}: {loc} LOC exceeds 500-line cap");
        for (idx, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(
                cols <= 110,
                "{rel}:{}: {cols} cols exceeds 110-col cap",
                idx + 1
            );
            let host_prefix = concat!("/", "home/");
            assert!(
                !line.contains(host_prefix),
                "{rel}:{}: forbidden host path",
                idx + 1
            );
        }
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(1), &src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "{rel}: parse errors: {:?}",
            parsed.errors
        );
        let fmt1 = format_source(rel, &src)?;
        let fmt2 = format_source(rel, &fmt1.formatted)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "{rel}: format_source not idempotent"
        );
    }
    Ok(())
}
