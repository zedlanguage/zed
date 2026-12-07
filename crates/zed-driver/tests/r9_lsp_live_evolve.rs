//! End-to-end verification suite for `R9-00b/lsp-live-evolve`:
//! Wires the self-hosted LSP server (`lsp_core.zed`, `lsp_core/{dag,unit_image}.zed`,
//! `lsp_handlers/hover_inlay.zed`) to live-evolving binaries (`repl/futamura_zir.zed`,
//! `lsp_core/live_evolve.zed`, and `lsp_core/live_evolve/{root_index,reconcile,stack_patch,slot_ops,telemetry}.zed`),
//! proving parse/format/check composition across all 23 modules, 4-way `< 1 MB` stripped AOT
//! ELF parity, regressions, mutation controls, and live JIT RFC-8259 JSON + hover/inlay telemetry.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    compile_source, format_source, format_word_surface, inspect_elf64, run_jit,
    verify_differential,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const LIVE_EVOLVE_CORE_BUNDLE: &[&str] = &[
    "zed/tooling/repl/futamura_zir.zed",
    "zed/tooling/lsp_core/dag.zed",
    "zed/tooling/lsp_core/unit_image.zed",
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_core/live_evolve/root_index.zed",
    "zed/tooling/lsp_core/live_evolve/reconcile.zed",
    "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
    "zed/tooling/lsp_core/live_evolve.zed",
    "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
];

const LIVE_EVOLVE_BUNDLE: &[&str] = &[
    "zed/tooling/repl/futamura_zir.zed",
    "zed/tooling/lsp_core/dag.zed",
    "zed/tooling/lsp_core/unit_image.zed",
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_handlers/hover_inlay.zed",
    "zed/tooling/lsp_core/live_evolve/root_index.zed",
    "zed/tooling/lsp_core/live_evolve/reconcile.zed",
    "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
    "zed/tooling/lsp_core/live_evolve.zed",
    "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
    "zed/tooling/lsp_core/live_evolve/telemetry.zed",
];

const ALL_23_LSP_MODULES: &[&str] = &[
    "zed/tooling/repl/futamura_zir.zed",
    "zed/tooling/lsp_core/dag.zed",
    "zed/tooling/lsp_core/unit_image.zed",
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_handlers/hover_inlay.zed",
    "zed/tooling/lsp_handlers/tokens_nav.zed",
    "zed/tooling/lsp_handlers/watch_probes.zed",
    "zed/tooling/lsp_handlers/semantic_query.zed",
    "zed/tooling/lsp_handlers.zed",
    "zed/tooling/agent_api/repair_rpc.zed",
    "zed/tooling/agent_api/mcp_stdio.zed",
    "zed/tooling/agent_api/semantic_diff.zed",
    "zed/tooling/agent_api/evals_harness.zed",
    "zed/tooling/agent_api.zed",
    "zed/tooling/lsp_tests/protocol_suite.zed",
    "zed/tooling/lsp_tests/agent_mcp_suite.zed",
    "zed/tooling/lsp_tests.zed",
    "zed/tooling/lsp_core/live_evolve/root_index.zed",
    "zed/tooling/lsp_core/live_evolve/reconcile.zed",
    "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
    "zed/tooling/lsp_core/live_evolve.zed",
    "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
    "zed/tooling/lsp_core/live_evolve/telemetry.zed",
];

const OWN_MODULES: &[&str] = &[
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_handlers/hover_inlay.zed",
    "zed/tooling/lsp_core/live_evolve/root_index.zed",
    "zed/tooling/lsp_core/live_evolve/reconcile.zed",
    "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
    "zed/tooling/lsp_core/live_evolve.zed",
    "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
    "zed/tooling/lsp_core/live_evolve/telemetry.zed",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_lsp_le_{tag_name}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn skip_ws(b: &[u8], p: &mut usize) {
    while matches!(b.get(*p), Some(b' ' | b'\t' | b'\r' | b'\n')) {
        *p += 1;
    }
}

fn json_str(b: &[u8], p: &mut usize) -> Result<(), String> {
    if b.get(*p) != Some(&b'"') {
        return Err(format!("expected '\"' at {}", *p));
    }
    *p += 1;
    while let Some(&c) = b.get(*p) {
        *p += 1;
        if c == b'"' {
            return Ok(());
        }
        if c == b'\\' {
            let e = *b.get(*p).ok_or("dangling escape")?;
            *p += 1;
            if e == b'u' {
                let sl = b.get(*p..*p + 4).ok_or("short \\u")?;
                if !sl.iter().all(u8::is_ascii_hexdigit) {
                    return Err("invalid hex digit in \\u".to_owned());
                }
                *p += 4;
            } else if !matches!(e, b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') {
                return Err(format!("invalid escape byte {e}"));
            }
        } else if c < 0x20 {
            return Err(format!("unescaped control byte {c}"));
        }
    }
    Err("unterminated JSON string".to_owned())
}

fn json_val(b: &[u8], p: &mut usize, d: usize) -> Result<(), String> {
    if d > 64 {
        return Err("JSON depth exceeded".to_owned());
    }
    skip_ws(b, p);
    for kw in [&b"true"[..], b"false", b"null"] {
        if b[*p..].starts_with(kw) {
            *p += kw.len();
            return Ok(());
        }
    }
    let ch = *b.get(*p).ok_or("eof")?;
    if ch == b'"' {
        return json_str(b, p);
    }
    if ch == b'{' || ch == b'[' {
        let (obj, close) = (ch == b'{', if ch == b'{' { b'}' } else { b']' });
        *p += 1;
        skip_ws(b, p);
        if b.get(*p) == Some(&close) {
            *p += 1;
            return Ok(());
        }
        loop {
            if obj {
                skip_ws(b, p);
                json_str(b, p)?;
                skip_ws(b, p);
                if b.get(*p) != Some(&b':') {
                    return Err("expected ':'".to_owned());
                }
                *p += 1;
            }
            json_val(b, p, d + 1)?;
            skip_ws(b, p);
            match b.get(*p) {
                Some(&b',') => *p += 1,
                Some(&c) if c == close => {
                    *p += 1;
                    return Ok(());
                }
                _ => return Err("bad delimiter".to_owned()),
            }
        }
    }
    if ch == b'-' {
        *p += 1;
    }
    match b.get(*p) {
        Some(&b'0') => *p += 1,
        Some(b'1'..=b'9') => {
            *p += 1;
            while matches!(b.get(*p), Some(b'0'..=b'9')) {
                *p += 1;
            }
        }
        _ => return Err(format!("invalid JSON number at {}", *p)),
    }
    Ok(())
}

fn validate_rfc8259_json(s: &str) -> Result<(), String> {
    let mut p = 0;
    json_val(s.as_bytes(), &mut p, 0)?;
    skip_ws(s.as_bytes(), &mut p);
    if p == s.len() {
        Ok(())
    } else {
        Err(format!("trailing bytes after JSON at {p}"))
    }
}

fn unescape_surface_string(surf: &str) -> Result<String, String> {
    let inner = surf
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or_else(|| format!("expected quoted Zed string, got `{surf}`"))?;
    let (mut out, mut chars) = (String::with_capacity(inner.len()), inner.chars());
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => return Err("dangling escape in Zed surface string".to_owned()),
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn assemble_modules(paths: &[&str]) -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for &rel in paths {
        out.push_str(&read_zed_file(rel)?);
        out.push('\n');
    }
    Ok(out)
}

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "zed-check errors in `{name}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn run_jit_canonical(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked_default(&format!("{tag}.zed"), src)?;
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] RtHeap leak");
    Ok(out.canonical)
}

fn assert_4way_and_elf_audit(tag: &str, full_src: &str, expected: &str) -> TestRes {
    let unit = compile_checked_default(&format!("{tag}.zed"), full_src)?;
    let rep = verify_differential(tag, full_src, &OracleConfig::default())?;
    assert!(
        rep.kernel_canonical == expected
            && rep.jit_pre_pe_canonical == expected
            && rep.jit_post_pe_canonical == expected
            && rep.aot_canonical == expected
    );
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(
        !extract_elf_symbol_records(&obj.bytes)?.is_empty()
            && extract_elf_rpaths(&obj.bytes)?.is_empty()
    );

    let tmp = TempDirGuard::new(tag)?;
    let mut link_cfg = LinkConfig::new(tmp.path().join(tag));
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    Ok(())
}

#[test]
fn r9_lsp_live_evolve_all_modules_parse_format_and_check_cleanly() -> TestRes {
    for (idx, &rel) in OWN_MODULES.iter().enumerate() {
        let src = read_zed_file(rel)?;
        assert!(!src.is_empty(), "empty module `{rel}`");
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

    let rec_src = assemble_modules(&[
        "zed/tooling/lsp_core/live_evolve/root_index.zed",
        "zed/tooling/lsp_core/live_evolve/reconcile.zed",
    ])?;
    let _ = compile_checked_default(
        "reconcile_standalone.zed",
        &format!("{rec_src}\nmain() -> int = 0;\n"),
    )?;

    let full = format!(
        "{}\nmain() -> int = 0;\n",
        assemble_modules(ALL_23_LSP_MODULES)?
    );
    let unit = compile_checked_default("r9_00b_all_lsp_modules", &full)?;
    assert!(unit.residual().is_some());
    Ok(())
}

const CHECKPOINTS_DRIVER: &str = r#"
mk_patch_req(p: [int], roots: [int]) -> LivePatchReq =
    LivePatchReq(
        slot_id: ler_get(p, 0, 0), new_alpha_hash: ler_get(p, 1, 0), new_sig_hash: ler_get(p, 2, 0),
        zir: fzir_build_affine_fn(3, 2, lsp_cap_live_patch()), is_untrusted: false, reads_secret: false,
        new_code_size: ler_get(p, 3, 48), force_native: true, dirty_root_ids: roots,
        has_schema_change: false, allow_rewind_on_incompat: false,
        old_schema: le_empty_schema(), new_schema: le_empty_schema(),
    );

chk_r2(r: LiveEvolveResult, ix: [int]) -> bool = {
    local p = r.report; local s = r.sess;
    local k0 = ler_get(ix, 0, 0); local k1 = ler_get(ix, 1, 0); local k4 = ler_get(ix, 3, 0);
    r.ok && p.checkpoint == le_cp_body_cutoff() && p.recompiled_count == 1 && p.swapped_count == 1
        && p.callers_recompiled == 0 && p.sig_cutoff_count == 1 && p.lld_invocations == 0
        && p.retired_code_pages == 0 && p.leaked_objects == 0
        && uimg_get(s.img.atom_size, k0, 0) == 52 && uimg_get(s.img.atom_hash, k0, 0) == 505
        && dag_lookup_dirty_flag(s.dag, k0) == 1 && dag_lookup_dirty_flag(s.dag, k1) == 0
        && ler_get(s.slots.version, k1, 0) == 1 && ler_get(s.slots.version, k4, 0) == 1
};
chk_r3(r: LiveEvolveResult, ix: [int]) -> bool = {
    local p = r.report; local s = r.sess;
    local k1 = ler_get(ix, 1, 0); local k3 = ler_get(ix, 2, 0); local k4 = ler_get(ix, 3, 0);
    r.ok && p.checkpoint == le_cp_iface_cone() && p.recompiled_count == 4 && p.swapped_count == 4
        && p.callers_recompiled == 3 && p.alpha_cutoff_count == 1 && p.pe_spec_invalidated == 4
        && p.lld_invocations == 0
        && ler_get(s.slots.version, k1, 0) == 2 && ler_get(s.slots.version, k3, 0) == 2
        && ler_get(s.slots.version, k4, 0) == 1 && dag_lookup_eval_count(s.dag, k4) == 0
        && dag_lookup_dirty_flag(s.dag, k3) == 1 && dag_lookup_dirty_flag(s.dag, k4) == 0
};
main() -> (bool, int, int, int) = {
    local idle = le_idle_snapshot(); local ix = [0, 1, 3, 4];
    local r1 = le_handle_did_change_live(le_build_session(16, lsp_cap_live_patch() + lsp_cap_eval(), true), 0, 2, 9001, 0, 0, mk_patch_req([0, 11, 101, 48], [0]), idle);
    local p1 = r1.report;
    local ok1 = r1.ok && p1.checkpoint == le_cp_alpha_cutoff() && p1.recompiled_count == 0 && p1.swapped_count == 0 && !p1.paused && p1.alpha_cutoff_count == 1;
    local r2 = le_handle_did_change_live(r1.sess, 0, 3, 9002, 0, 0, mk_patch_req([0, 505, 101, 52], [0, 16]), idle);
    local ok2 = ok1 && chk_r2(r2, ix);
    local rec2 = r2.report.recompiled_count;
    local r3 = le_handle_did_change_live(r2.sess, 0, 4, 9003, 1, 77, mk_patch_req([0, 606, 909, 56], [0, 1, 2, 3]), idle);
    (ok2 && chk_r3(r3, ix), rec2, r3.report.recompiled_count, r3.sess.ep.retired_code_pages)
};
"#;

const SLOT1_AND_STALE_CLOSURE_DRIVER: &str = r#"
mk_req_p0(sid: int, alpha: int, sig: int, sz: int, roots: [int]) -> LivePatchReq =
    LivePatchReq(
        slot_id: sid, new_alpha_hash: alpha, new_sig_hash: sig,
        zir: fzir_build_affine_fn(3, 2, lsp_cap_live_patch()), is_untrusted: false, reads_secret: false,
        new_code_size: sz, force_native: true, dirty_root_ids: roots,
        has_schema_change: false, allow_rewind_on_incompat: false,
        old_schema: le_empty_schema(), new_schema: le_empty_schema(),
    );

main() -> (bool, int, int) = {
    local s0 = le_build_session(16, lsp_cap_live_patch() + lsp_cap_eval(), true);
    local idle = le_idle_snapshot();
    local s1a = le_handle_live_patch(s0, mk_req_p0(1, 22, 202, 48, [1]), idle);
    local s1b = le_handle_live_patch(s1a.sess, mk_req_p0(1, 522, 202, 52, [1, 17]), idle);
    local s1i = le_handle_live_patch(s1b.sess, mk_req_p0(1, 622, 9202, 56, [1, 3]), idle);
    local s10i = le_handle_live_patch(s1i.sess, mk_req_p0(10, 733, 9311, 52, []), idle);
    local imm_stale = ler_get(s10i.sess.vals.state_tag, 10, 0) == ler_state_stale()
        && ler_get(s10i.sess.vals.rc_live, 10, 99) == 0 && ler_verify_table_conservation(s10i.sess.vals);
    local s10b = le_handle_live_patch(s10i.sess, mk_req_p0(10, 833, 9311, 52, [10]), idle);
    local ok = s1a.ok && s1a.report.checkpoint == le_cp_alpha_cutoff() && s1a.report.recompiled_count == 0
        && s1b.ok && s1b.report.checkpoint == le_cp_body_cutoff() && s1b.report.recompiled_count == 1 && s1b.report.callers_recompiled == 0 && s1b.report.swapped_count == 1 && ler_get(s1b.sess.slots.version, 3, 0) == 1
        && s1i.ok && s1i.report.checkpoint == le_cp_iface_cone() && s1i.report.recompiled_count == 2 && s1i.report.callers_recompiled == 1 && s1i.report.swapped_count == 2 && ler_get(s1i.sess.slots.version, 3, 0) == 2 && ler_get(s1i.sess.slots.version, 2, 0) == 1
        && s10i.ok && imm_stale && s10b.ok && s10b.report.checkpoint == le_cp_body_cutoff()
        && ler_get(s10b.sess.vals.state_tag, 10, 0) == ler_state_stale()
        && ler_get(s10b.sess.vals.rc_live, 10, 99) == 0 && s10b.report.leaked_objects == 0
        && ler_verify_table_conservation(s10b.sess.vals);
    (ok, s1b.report.recompiled_count, s1i.report.recompiled_count)
};
"#;

const SLOT_LIFECYCLE_DRIVER: &str = r#"
main() -> (bool, int, int, int) = {
    local cap = lsp_cap_live_patch() + lsp_cap_eval();
    local s0 = le_build_session(16, cap, true);
    local idle = le_idle_snapshot();
    local add_req = LiveAddReq(
        alpha_hash: 777, sig_hash: 888, zir: fzir_build_affine_fn(3, 2, lsp_cap_live_patch()),
        is_untrusted: false, reads_secret: false, code_size: 48, code_cap: 64,
        rt_sym_id: 2, jit_threshold: 3, force_native: false,
    );
    local r4 = le_handle_live_add_fn(s0, add_req);
    local new_sid = r4.report.slot_id;
    local e_inv_nocap = le_invoke_slot(le_with_srv(r4.sess, r4.sess.srv, 0), new_sid);
    local e_inv_uninit = le_invoke_slot(le_with_srv(r4.sess, lsp_server_new(0, 9, 0, 16), cap), new_sid);
    local e_inv_shut = le_invoke_slot(le_with_srv(r4.sess, lsp_handle_shutdown(r4.sess.srv).srv, cap), new_sid);
    local ev_only = le_with_srv(r4.sess, r4.sess.srv, lsp_cap_eval());
    local eo1 = le_invoke_slot(ev_only, new_sid);
    local eo2 = le_invoke_slot(eo1.sess, new_sid);
    local eo3 = le_invoke_slot(eo2.sess, new_sid);
    local inv1 = le_invoke_slot(r4.sess, new_sid);
    local inv2 = le_invoke_slot(inv1.sess, new_sid);
    local inv3 = le_invoke_slot(inv2.sess, new_sid);
    local active_snap = LiveStackSnapshot(
        depth: 1, sandbox_mode: false, wave_checkpoint_depth: 0, live_heap_objs: 4,
        frame_slot: [new_sid], frame_alpha: [777], frame_pc: [12], frame_local_rcs: [2],
        frame_must_consume: [0], frame_committed_ext_write: [0], frame_uncommitted_txn: [0],
        frame_port_log_cursor: [0], frame_osr_skeleton_ok: [1], frame_osr_slice_ok: [1],
        frame_osr_effects_ok: [1], frame_osr_handles_ok: [1], frame_schema_compat: [0],
        frame_has_stale_closure: [0], frame_port_reads_logged: [1],
    );
    local r5 = le_handle_live_remove_fn(inv3.sess, new_sid, [], active_snap);
    local premature_drain = le_drain_retired_epochs(r5.sess, r5.sess.ep.live_epoch + 10);
    local drained = le_complete_deferred_frame(premature_drain);
    local call_removed = le_invoke_slot(drained, new_sid);
    local double_remove = le_handle_live_remove_fn(drained, new_sid, [], idle);
    local ro_sess = le_with_srv(drained, drained.srv, 0);
    local st0 = le_handle_live_status(ro_sess, 0);
    local st16 = le_handle_live_status(ro_sess, new_sid);
    local e_add_nocap = le_handle_live_add_fn(ro_sess, add_req);
    local e_rem_nocap = le_handle_live_remove_fn(ro_sess, 0, [], idle);
    local e_st_uninit = le_handle_live_status(le_with_srv(s0, lsp_server_new(0, 9, 0, 16), cap), 0);
    local e_add_rt = le_handle_live_add_fn(s0, LiveAddReq(alpha_hash: 1, sig_hash: 2, zir: fzir_build_affine_fn(3, 2, 1), is_untrusted: false, reads_secret: false, code_size: 48, code_cap: 64, rt_sym_id: 99, jit_threshold: 4, force_native: false));
    local all_ok = r4.ok && new_sid == 16 && r4.report.tier == le_tier_interp()
        && unit_image_validate(r4.sess.img, r4.sess.host) == uimg_ok() && dag_validate(r4.sess.dag) == dag_ok()
        && !e_inv_nocap.ok && e_inv_nocap.err_code == lsp_err_cap_denied()
        && !e_inv_uninit.ok && e_inv_uninit.err_code == lsp_err_not_initialized()
        && !e_inv_shut.ok && e_inv_shut.err_code == jsonrpc_invalid_request()
        && eo1.ok && eo2.ok && eo3.ok && !eo3.promoted_to_native && eo3.tier == le_tier_interp()
        && inv1.ok && !inv1.promoted_to_native && inv2.ok && !inv2.promoted_to_native
        && inv3.ok && inv3.promoted_to_native && inv3.tier == le_tier_native()
        && r5.ok && r5.report.recovery_tier == ler_tier3_defer() && r5.sess.ep.retired_code_pages == 1 && r5.sess.ep.pinned_epoch_refs == 1
        && premature_drain.ep.retired_code_pages == 1 && drained.ep.retired_code_pages == 0 && drained.ep.pinned_epoch_refs == 0
        && !call_removed.ok && call_removed.err_code == lsp_err_fn_removed()
        && !double_remove.ok && double_remove.err_code == lsp_err_fn_removed()
        && st0.ok && st0.version == 1 && st0.active_slots == 16 && st0.tombstoned_slots == 1 && st16.ok && st16.tier == le_tier_tombstoned()
        && !e_add_nocap.ok && e_add_nocap.err_code == lsp_err_cap_denied()
        && !e_rem_nocap.ok && e_rem_nocap.err_code == lsp_err_cap_denied()
        && !e_st_uninit.ok && e_st_uninit.err_code == lsp_err_not_initialized()
        && !e_add_rt.ok && e_add_rt.err_code == lsp_err_invalid_zir();
    (all_ok, new_sid, st0.active_slots, drained.ep.retired_code_pages)
};
"#;

#[test]
fn r9_lsp_live_evolve_three_checkpoints_4way_parity() -> TestRes {
    let full = format!(
        "{}\n{CHECKPOINTS_DRIVER}\n",
        assemble_modules(&LIVE_EVOLVE_CORE_BUNDLE[..8])?
    );
    assert_4way_and_elf_audit(
        "r9_lsp_le_3checkpoints",
        &full,
        "tuple:(bool:true,int:1,int:4,int:0)",
    )
}

#[test]
fn r9_lsp_live_evolve_slot1_and_stale_closure_4way_parity() -> TestRes {
    let full = format!(
        "{}\n{SLOT1_AND_STALE_CLOSURE_DRIVER}\n",
        assemble_modules(&LIVE_EVOLVE_CORE_BUNDLE[..8])?
    );
    assert_4way_and_elf_audit(
        "r9_lsp_le_slot1_closure",
        &full,
        "tuple:(bool:true,int:1,int:2)",
    )
}

#[test]
fn r9_lsp_live_evolve_slot_add_remove_status_4way_parity() -> TestRes {
    let full = format!(
        "{}\n{SLOT_LIFECYCLE_DRIVER}\n",
        assemble_modules(LIVE_EVOLVE_CORE_BUNDLE)?
    );
    assert_4way_and_elf_audit(
        "r9_lsp_le_slot_lifecycle",
        &full,
        "tuple:(bool:true,int:16,int:16,int:0)",
    )
}

const RECONCILE_AND_LADDER_DRIVER: &str = r#"
mk_snap3(sb: bool, wcd: int, slots: [int], mc: [int], ext: [int], txn: [int], cur: [int], osr_sk: [int], sc: [int], logged: [int]) -> LiveStackSnapshot =
    LiveStackSnapshot(
        depth: slots.len, sandbox_mode: sb, wave_checkpoint_depth: wcd, live_heap_objs: 9,
        frame_slot: slots, frame_alpha: [1, 2, 3], frame_pc: [4, 8, 12], frame_local_rcs: [2, 3, 4],
        frame_must_consume: mc, frame_committed_ext_write: ext, frame_uncommitted_txn: txn,
        frame_port_log_cursor: cur, frame_osr_skeleton_ok: osr_sk, frame_osr_slice_ok: [1, 1, 1],
        frame_osr_effects_ok: [1, 1, 1], frame_osr_handles_ok: [1, 1, 1], frame_schema_compat: sc,
        frame_has_stale_closure: [0, 0, 0], frame_port_reads_logged: logged,
    );

main() -> (bool, int, int, int, int) = {
    local old_s = SchemaSpec(field_name_hash: [10, 20, 30], field_type_tag: [ler_ty_narrow_int(), ler_ty_union_v1(), ler_ty_bool()], field_has_default: [0, 0, 0]);
    local new_s = SchemaSpec(field_name_hash: [20, 10, 40], field_type_tag: [ler_ty_union_v2(), ler_ty_int(), ler_ty_str()], field_has_default: [0, 0, 1]);
    local mp_ok = ler_plan_record_migration(old_s, new_s);
    local bad_narrow = ler_plan_record_migration(SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_int()], field_has_default: [0]), SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_narrow_int()], field_has_default: [0]));
    local bad_union = ler_plan_record_migration(SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_union_v2()], field_has_default: [0]), SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_union_v1()], field_has_default: [0]));
    local bad_def = ler_plan_record_migration(SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_int()], field_has_default: [0]), SchemaSpec(field_name_hash: [10, 99], field_type_tag: [ler_ty_int(), ler_ty_int()], field_has_default: [0, 0]));
    local bad_dup = ler_plan_record_migration(SchemaSpec(field_name_hash: [10, 10], field_type_tag: [ler_ty_int(), ler_ty_int()], field_has_default: [0, 0]), new_s);

    local pslots = [0, 0, 1, 0, 1, 2, 3, 3];
    local ridx = ler_build_root_index(pslots, 4);
    local tbl = LiveValueTable(
        root_count: 8, live_root_count: 8, live_objects_total: 12, live_handles_total: 3,
        val_kind: [1, 2, 3, 4, 4, 4, 1, 2], producer_slot: pslots,
        producer_alpha: [11, 11, 12, 11, 12, 13, 14, 14],
        val_content_hash: [100, 200, 300, 400, 500, 600, 700, 800],
        next_content_hash: [100, 299, 300, 499, 599, 600, 700, 800],
        closure_sig_hash: [101, 101, 102, 101, 102, 103, 104, 104],
        schema_compat: [0, 0, 0, 1, 0, 0, -1, 0], handle_diffable: [0, 0, 0, 1, 0, 0, 0, 0],
        rc_live: [1, 2, 2, 2, 1, 1, 2, 1], state_tag: [0, 0, 0, 0, 0, 0, 0, 0], reconciled_epoch: [0, 0, 0, 0, 0, 0, 0, 0],
        slot_root_off: ridx.off, slot_root_ids: ridx.ids,
    );
    local rr = ler_reconcile_cone(tbl, [2, 2, 2, 0], [0, 0, 1, 0], [0, 1, 0, 0], [101, 999, 103, 104], [0, 1, 2], [6], 2, 1, 1, false);
    local rr_ep3 = ler_reconcile_cone(rr.tbl, [0, 0, 0, 3], [0, 0, 1, 0], [0, 0, 0, 0], [101, 999, 103, 104], [3], [3], 3, 1, 1, false);
    local cons_ok = ler_verify_table_conservation(tbl) && ler_verify_table_conservation(rr.tbl) && ler_verify_table_conservation(rr_ep3.tbl);
    local bad_idx = ler_build_root_index([0], 1);
    local bad_tbl = LiveValueTable(
        root_count: 1, live_root_count: 1, live_objects_total: 1, live_handles_total: 0,
        val_kind: [1], producer_slot: [0], producer_alpha: [11], val_content_hash: [1],
        next_content_hash: [2], closure_sig_hash: [101], schema_compat: [0], handle_diffable: [0],
        rc_live: [3], state_tag: [0], reconciled_epoch: [0],
        slot_root_off: bad_idx.off, slot_root_ids: bad_idx.ids,
    );
    local rr_bad = ler_reconcile_cone(bad_tbl, [2], [1], [0], [101], [0], [], 2, 0, 0, false);

    local dirty_s = [2, 2, 0, 0]; local tomb_s = [0, 0, 0, 0];
    local sb_mask = lsp_cap_eval() + lsp_cap_sandbox_replay();
    local snap_t0 = LiveStackSnapshot(
        depth: 2, sandbox_mode: false, wave_checkpoint_depth: 0, live_heap_objs: 5,
        frame_slot: [2, 3], frame_alpha: [1, 2], frame_pc: [4, 8], frame_local_rcs: [2, 3],
        frame_must_consume: [0, 1], frame_committed_ext_write: [0, 0], frame_uncommitted_txn: [0, 0],
        frame_port_log_cursor: [0, 2], frame_osr_skeleton_ok: [1, 1], frame_osr_slice_ok: [1, 1],
        frame_osr_effects_ok: [1, 1], frame_osr_handles_ok: [1, 1], frame_schema_compat: [0, 0],
        frame_has_stale_closure: [0, 0], frame_port_reads_logged: [1, 1],
    );
    local snap_t1 = mk_snap3(false, 0, [2, 0, 1], [0, 1, 1], [0, 0, 0], [0, 0, 0], [0, 2, 5], [1, 1, 1], [0, 1, 0], [1, 1, 1]);
    local snap_t2 = mk_snap3(false, 0, [2, 0, 1], [0, 1, 2], [0, 0, 0], [0, 1, 1], [1, 5, 9], [1, 1, 1], [0, -1, 0], [1, 1, 1]);
    local snap_t3a = mk_snap3(false, 1, [2, 0, 1], [0, 1, 0], [0, 0, 1], [0, 0, 0], [1, 4, 8], [1, 0, 1], [0, 0, 0], [1, 1, 1]);
    local snap_t3b = mk_snap3(true, 1, [2, 0, 1], [0, 1, 2], [0, 0, 1], [0, 1, 0], [1, 4, 8], [1, 0, 1], [0, 0, 0], [1, 1, 1]);
    local snap_t3b_unlog = mk_snap3(true, 0, [2, 0, 1], [0, 1, 2], [0, 0, 1], [0, 1, 0], [1, 4, 8], [1, 0, 1], [0, 0, 0], [0, 1, 1]);
    local p0 = ler_patch_stack(snap_t0, dirty_s, tomb_s, 2, 7, sb_mask, 1, 10);
    local p1 = ler_patch_stack(snap_t1, dirty_s, tomb_s, 2, 7, sb_mask, 1, 10);
    local p2 = ler_patch_stack(snap_t2, dirty_s, tomb_s, 2, 7, sb_mask, 1, 10);
    local p3a = ler_patch_stack(snap_t3a, dirty_s, tomb_s, 2, 7, sb_mask, 1, 10);
    local p3b = ler_patch_stack(snap_t3b, dirty_s, tomb_s, 2, 7, sb_mask, 1, 10);
    local p3b_no_eval = ler_patch_stack(snap_t3b, dirty_s, tomb_s, 2, lsp_cap_sandbox_replay(), sb_mask, 1, 10);
    local p3b_unlog = ler_patch_stack(snap_t3b_unlog, dirty_s, tomb_s, 2, 7, sb_mask, 1, 10);

    local all_ok = mp_ok.ok && mp_ok.moved_fields == 2 && mp_ok.reordered_fields == 2 && mp_ok.added_default_fields == 1 && mp_ok.dropped_fields == 1
        && !bad_narrow.ok && bad_narrow.err == ler_err_incompatible_schema()
        && !bad_union.ok && bad_union.err == ler_err_incompatible_schema()
        && !bad_def.ok && bad_def.err == ler_err_missing_default() && !bad_dup.ok && bad_dup.err == ler_err_dup_field()
        && rr.ok && rr.values_reused_o1 == 1 && rr.values_early_cutoff == 1 && rr.values_recomputed == 2
        && rr.values_migrated == 1 && rr.incompatible_migrations == 1 && ler_get(rr.tbl.schema_compat, 3, -1) == 0
        && rr_ep3.ok && rr_ep3.values_migrated == 0 && rr_ep3.values_dropped_perceus == 0
        && cons_ok && !rr_bad.ok && rr_bad.err == ler_err_bad_dims()
        && rr.retained_handles_patched == 1 && rr.retained_handles_released == 2 && rr.retained_handles_recreated == 1
        && rr.leaked_objects == 0 && rr.leaked_handles == 0 && rr.tbl.live_handles_total == 2 && rr.tbl.live_root_count == 5
        && p0.ok && p0.recovery_tier == ler_tier0_zero_rewind() && p0.frames_unwound == 0
        && p1.ok && p1.recovery_tier == ler_tier1_osr() && p1.overlap_k_star == 1 && p1.frames_osr_migrated == 2
        && p2.ok && p2.recovery_tier == ler_tier2_rewind_replay() && p2.frames_unwound == 2 && p2.rcs_dropped == 7 && p2.handles_released == 3 && p2.txns_rolled_back == 2 && p2.restored_port_cursor == 5 && p2.replay_memo_hits == 10 && p2.duplicated_external_writes == 0
        && p3a.ok && p3a.recovery_tier == ler_tier3_defer() && p3a.deferred_epochs == 1 && p3a.duplicated_external_writes == 0
        && p3b.ok && p3b.recovery_tier == ler_tier3_checkpoint() && p3b.frames_unwound == 2 && p3b.restored_port_cursor == 4 && p3b.duplicated_external_writes == 0
        && p3b_no_eval.ok && p3b_no_eval.recovery_tier == ler_tier3_defer() && p3b_unlog.ok && p3b_unlog.recovery_tier == ler_tier3_defer();
    (all_ok, rr.values_early_cutoff, p1.frames_osr_migrated, p2.rcs_dropped, p3a.duplicated_external_writes + p3b.duplicated_external_writes)
};
"#;

#[test]
fn r9_lsp_live_evolve_reconcile_and_4tier_stack_ladder_4way_parity() -> TestRes {
    let full = format!(
        "{}\n{RECONCILE_AND_LADDER_DRIVER}\n",
        assemble_modules(&[
            "zed/tooling/lsp_core.zed",
            "zed/tooling/lsp_core/live_evolve/root_index.zed",
            "zed/tooling/lsp_core/live_evolve/reconcile.zed",
            "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
        ])?
    );
    assert_4way_and_elf_audit(
        "r9_lsp_le_reconcile_ladder",
        &full,
        "tuple:(bool:true,int:1,int:2,int:7,int:0)",
    )
}

const FAIL_CLOSED_TAMPER_DRIVER: &str = r#"
mk_req(p: [int], z: FzirModule) -> LivePatchReq =
    LivePatchReq(
        slot_id: ler_get(p, 0, 0), new_alpha_hash: ler_get(p, 1, 500), new_sig_hash: ler_get(p, 2, 101), zir: z,
        is_untrusted: ler_get(p, 3, 0) != 0, reads_secret: ler_get(p, 4, 0) != 0, new_code_size: ler_get(p, 5, 48),
        force_native: true, dirty_root_ids: [0], has_schema_change: false, allow_rewind_on_incompat: false,
        old_schema: le_empty_schema(), new_schema: le_empty_schema(),
    );

chk_err(r: LiveEvolveResult, code: int) -> bool = !r.ok && r.err_code == code;

main() -> (bool, int) = {
    local cap = lsp_cap_live_patch() + lsp_cap_eval();
    local s_ok = le_build_session(8, cap, true);
    local idle = le_idle_snapshot();
    local gz = fzir_build_affine_fn(3, 2, lsp_cap_live_patch());
    local bp = [0, 500, 101, 0, 0, 48];
    local c1 = chk_err(le_handle_live_patch(le_with_srv(s_ok, s_ok.srv, lsp_cap_eval()), mk_req(bp, gz), idle), lsp_err_cap_denied());
    local c4 = chk_err(le_handle_live_patch(le_with_srv(s_ok, lsp_server_new(0, 9, 0, s_ok.slots.count + 8), cap), mk_req(bp, gz), idle), lsp_err_not_initialized());
    local c6 = chk_err(le_handle_live_patch(le_with_srv(s_ok, lsp_handle_shutdown(s_ok.srv).srv, cap), mk_req(bp, gz), idle), jsonrpc_invalid_request());
    local c7 = chk_err(le_handle_live_patch(s_ok, mk_req(bp, gz with { alpha_hash = gz.alpha_hash + 1 }), idle), lsp_err_invalid_zir());
    local c8 = chk_err(le_handle_live_patch(s_ok, mk_req(bp, gz with { rc_drops = 3 }), idle), lsp_err_invalid_zir());
    local c9 = chk_err(le_handle_live_patch(s_ok, mk_req(bp, gz with { node_ranks = [0, 1, 2, 3, 4, 2] }), idle), lsp_err_invalid_zir());
    local c10 = chk_err(le_handle_live_patch(s_ok, mk_req(bp, fzir_build_affine_fn(3, 2, 4)), idle), lsp_err_cap_denied());
    local c11 = chk_err(le_handle_live_patch(s_ok, mk_req([0, 500, 101, 1, 1, 48], gz), idle), lsp_err_cap_denied());
    local c12 = chk_err(le_handle_live_patch(s_ok, mk_req([0, 500, 101, 0, 0, 65], gz), idle), lsp_err_invalid_zir());
    local c13 = chk_err(le_handle_live_patch(s_ok, mk_req([0, 500, 101, 0, 0, 10], gz), idle), lsp_err_invalid_zir());
    local c14 = chk_err(le_handle_live_patch(s_ok, mk_req([99, 500, 101, 0, 0, 48], gz), idle), jsonrpc_invalid_params());
    local bad_mig = mk_req([0, 600, 999, 0, 0, 48], gz) with {
        has_schema_change = true,
        old_schema = SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_int()], field_has_default: [0]),
        new_schema = SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_narrow_int()], field_has_default: [0]),
    };
    local c15 = chk_err(le_handle_live_patch(s_ok, bad_mig, idle), lsp_err_migrate_incompat());
    local e16 = le_handle_did_change_live(s_ok, 0, 2, 9901, 0, 0, mk_req(bp, gz with { alpha_hash = gz.alpha_hash + 99 }), idle);
    local c16 = chk_err(e16, lsp_err_invalid_zir()) && lsp_get(e16.sess.srv.doc_version, 0, -1) == 1;
    local c17 = chk_err(le_handle_did_change_live(s_ok, 0, 1, 9902, 0, 0, mk_req(bp, gz), idle), lsp_err_stale_version());
    local rs = le_handle_did_change_live(s_ok, 0, 2, 11, 0, 0, mk_req([0, 11, 101, 0, 0, 48], gz), idle);
    local cs = rs.ok && rs.report.checkpoint == le_cp_none();
    (c1 && c4 && c6 && c7 && c8 && c9 && c10 && c11 && c12 && c13 && c14 && c15 && c16 && c17 && cs, 14)
};
"#;

#[test]
fn r9_lsp_live_evolve_fail_closed_authority_and_tamper_4way_parity() -> TestRes {
    let full = format!(
        "{}\n{FAIL_CLOSED_TAMPER_DRIVER}\n",
        assemble_modules(&LIVE_EVOLVE_CORE_BUNDLE[..8])?
    );
    assert_4way_and_elf_audit("r9_lsp_le_fail_closed", &full, "tuple:(bool:true,int:14)")
}

const P16_WPA_REGRESSIONS_DRIVER: &str = r#"
mk_r(sid: int, a: int, s: int, z: FzirModule, dr: [int]) -> LivePatchReq =
    LivePatchReq(
        slot_id: sid, new_alpha_hash: a, new_sig_hash: s, zir: z,
        is_untrusted: false, reads_secret: false, new_code_size: 48, force_native: true, dirty_root_ids: dr,
        has_schema_change: false, allow_rewind_on_incompat: false,
        old_schema: le_empty_schema(), new_schema: le_empty_schema(),
    );

main() -> (bool, int, int, int, int) = {
    local cap = lsp_cap_live_patch() + lsp_cap_eval();
    local s0 = le_build_session(16, cap, true);
    local idle = le_idle_snapshot();
    local gz = fzir_build_affine_fn(3, 2, lsp_cap_live_patch());

    // P0-1: bad opcode 99 with matching alpha_hash rejected; valid FzirModule accepted.
    local bad_ops = [1, 0, 99, 0, 2, 12];
    local bad_z = gz with { ops = bad_ops, alpha_hash = fzir_compute_alpha_hash(bad_ops, gz.arg_a, gz.arg_b, 1, 1) };
    local r_badz = le_handle_live_patch(s0, mk_r(0, 501, 101, bad_z, []), idle);
    local r_goodz = le_handle_live_patch(s0, mk_r(0, 501, 101, gz, []), idle);
    local p01_ok = !r_badz.ok && r_badz.err_code == lsp_err_invalid_zir() && r_goodz.ok;

    // P0-2: omitted closure roots 10 and 26 reconciled on slot 10 interface patch with dirty_root_ids: [].
    local r_p02 = le_handle_live_patch(s0, mk_r(10, 777, 9999, gz, []), idle);
    local p02_ok = r_p02.ok && ler_get(r_p02.sess.vals.state_tag, 10, 0) == ler_state_stale()
        && ler_get(r_p02.sess.vals.rc_live, 10, 9) == 0
        && ler_get(r_p02.sess.vals.state_tag, 26, 0) == ler_state_stale()
        && ler_get(r_p02.sess.vals.rc_live, 26, 9) == 0
        && ler_verify_table_conservation(r_p02.sess.vals);

    // P0-3: incompatible narrowing schema with allow_rewind_on_incompat=true marks root 0 stale, 0 migrated.
    local sc_s0 = s0 with { vals = s0.vals with { schema_compat = ler_set(s0.vals.schema_compat, 0, 1) } };
    local r_p03 = le_handle_live_patch(sc_s0, LivePatchReq(
        slot_id: 0, new_alpha_hash: 601, new_sig_hash: 999, zir: gz, is_untrusted: false, reads_secret: false,
        new_code_size: 48, force_native: true, dirty_root_ids: [0], has_schema_change: true, allow_rewind_on_incompat: true,
        old_schema: SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_int()], field_has_default: [0]),
        new_schema: SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_narrow_int()], field_has_default: [0]),
    ), idle);
    local p03_ok = r_p03.ok && ler_get(r_p03.sess.vals.state_tag, 0, 0) == ler_state_stale()
        && ler_get(r_p03.sess.vals.rc_live, 0, 9) == 0 && r_p03.report.values_migrated == 0
        && r_p03.report.incompatible_migrations >= 1 && ler_verify_table_conservation(r_p03.sess.vals);

    // NEW-P1-2: foreign root 5 with schema_compat=1 untouched by body-only patch on slot 0.
    local f_s0 = s0 with { vals = s0.vals with { schema_compat = ler_set(s0.vals.schema_compat, 5, 1) } };
    local r_np12 = le_handle_live_patch(f_s0, mk_r(0, 502, 101, gz, [5]), idle);
    local np12_ok = r_np12.ok && ler_get(r_np12.sess.vals.state_tag, 5, 9) == ler_state_clean()
        && ler_get(r_np12.sess.vals.schema_compat, 5, 0) == 1 && r_np12.report.values_migrated == 0;

    // P1-5: 4-node native diamond retires 4 pages while pinned; removing interp slot retires 0 pages.
    local pinned = s0 with { ep = s0.ep with { pinned_epoch_refs = 1, min_pinned_epoch = 1 } };
    local r_cone = le_handle_live_patch(pinned, mk_r(0, 606, 909, gz, []), idle);
    local r_add_i = le_handle_live_add_fn(s0, LiveAddReq(
        alpha_hash: 778, sig_hash: 889, zir: gz, is_untrusted: false, reads_secret: false,
        code_size: 48, code_cap: 64, rt_sym_id: 2, jit_threshold: 4, force_native: false,
    ));
    local r_rem_i = le_handle_live_remove_fn(r_add_i.sess with { ep = r_add_i.sess.ep with { pinned_epoch_refs = 1, min_pinned_epoch = 1 } }, r_add_i.report.slot_id, [], idle);
    local p15_ok = r_cone.ok && r_cone.sess.ep.retired_code_pages == 4 && r_cone.sess.ep.retired_epochs.len == 4
        && r_rem_i.ok && r_rem_i.sess.ep.retired_code_pages == 0;

    (p01_ok && p02_ok && p03_ok && np12_ok && p15_ok, r_cone.sess.ep.retired_code_pages, r_rem_i.sess.ep.retired_code_pages, r_p03.report.values_migrated, le_bench_interface_migration_linear(16))
};
"#;

#[test]
fn r9_lsp_live_evolve_p16_regressions_and_mutation_controls() -> TestRes {
    let full = format!(
        "{}\n{P16_WPA_REGRESSIONS_DRIVER}\n",
        assemble_modules(LIVE_EVOLVE_BUNDLE)?
    );
    let out = run_jit_canonical("r9_lsp_le_p16_regs", &full)?;
    assert!(
        out.starts_with("tuple:(bool:true,int:4,int:0,int:0,int:"),
        "unexpected P16 reg output: {out}"
    );
    assert!(
        !read_zed_file("zed/tooling/lsp_core/live_evolve/telemetry.zed")?
            .contains("ler_reconcile_full_sweep")
    );

    // P1-1 mutation control A: broken RC accounting in reconcile.zed must fail closed via leaked_objects > 0.
    let mut mut_bundle = assemble_modules(&LIVE_EVOLVE_CORE_BUNDLE[..8])?;
    let leak_needle = "local next_objs = tbl.live_objects_total + (d.next_rc - cur_rc);";
    assert!(mut_bundle.contains(leak_needle), "missing reconcile needle");
    mut_bundle = mut_bundle.replacen(
        leak_needle,
        "local next_objs = tbl.live_objects_total + (d.next_rc - cur_rc) + 1;",
        1,
    );
    let leak_drv = "main() -> bool = { local s = le_build_session(8, lsp_cap_live_patch() + lsp_cap_eval(), true); local r = le_handle_live_patch(s, LivePatchReq(slot_id: 0, new_alpha_hash: 505, new_sig_hash: 101, zir: fzir_build_affine_fn(3, 2, lsp_cap_live_patch()), is_untrusted: false, reads_secret: false, new_code_size: 48, force_native: true, dirty_root_ids: [], has_schema_change: false, allow_rewind_on_incompat: false, old_schema: le_empty_schema(), new_schema: le_empty_schema()), le_idle_snapshot()); !r.ok };\n";
    assert_eq!(
        run_jit_canonical("r9_lsp_le_mut_leak", &format!("{mut_bundle}\n{leak_drv}"))?,
        "bool:true"
    );

    // P1-1 mutation control B: removing `!suf.any_ext && ` in stack_patch.zed must report duplicated_external_writes == 1.
    let mut mut_stk = assemble_modules(&[
        "zed/tooling/lsp_core.zed",
        "zed/tooling/lsp_core/live_evolve/root_index.zed",
        "zed/tooling/lsp_core/live_evolve/reconcile.zed",
        "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
    ])?;
    assert!(mut_stk.contains("!suf.any_ext && "));
    mut_stk = mut_stk.replacen("!suf.any_ext && ", "", 1);
    let dup_drv = "main() -> int = { local s = LiveStackSnapshot(depth: 1, sandbox_mode: false, wave_checkpoint_depth: 0, live_heap_objs: 1, frame_slot: [0], frame_alpha: [1], frame_pc: [4], frame_local_rcs: [1], frame_must_consume: [0], frame_committed_ext_write: [1], frame_uncommitted_txn: [0], frame_port_log_cursor: [0], frame_osr_skeleton_ok: [0], frame_osr_slice_ok: [1], frame_osr_effects_ok: [1], frame_osr_handles_ok: [1], frame_schema_compat: [0], frame_has_stale_closure: [0], frame_port_reads_logged: [1]); ler_patch_stack(s, [2], [0], 2, 7, 1, 1, 0).duplicated_external_writes };\n";
    assert_eq!(
        run_jit_canonical("r9_lsp_le_mut_dup", &format!("{mut_stk}\n{dup_drv}"))?,
        "int:1"
    );
    Ok(())
}

const JSON_AND_HOVER_EMITTER: &str = r#"
mk_jreq(alpha: int, sig: int, sz: int, roots: [int]) -> LivePatchReq =
    LivePatchReq(
        slot_id: 0, new_alpha_hash: alpha, new_sig_hash: sig,
        zir: fzir_build_affine_fn(3, 2, lsp_cap_live_patch()), is_untrusted: false, reads_secret: false,
        new_code_size: sz, force_native: true, dirty_root_ids: roots,
        has_schema_change: false, allow_rewind_on_incompat: false,
        old_schema: le_empty_schema(), new_schema: le_empty_schema(),
    );

emit_live_envelope(kind: int) -> Utf8String = {
    local cap = lsp_cap_live_patch() + lsp_cap_eval() + lsp_cap_sandbox_replay();
    local s0 = le_build_session(16, cap, true);
    local idle = le_idle_snapshot();
    local r_a = le_handle_live_patch(s0, mk_jreq(11, 101, 48, [0]), idle);
    local r_b = le_handle_did_change_live(s0, 0, 2, 9101, 0, 0, mk_jreq(505, 101, 52, [0, 16]), idle);
    local r_i = le_handle_did_change_live(r_b.sess, 0, 3, 9102, 1, 42, mk_jreq(606, 909, 56, [0, 1, 2, 3]), idle);
    local r_add = le_handle_live_add_fn(r_i.sess, LiveAddReq(alpha_hash: 777, sig_hash: 888, zir: fzir_build_affine_fn(3, 2, lsp_cap_live_patch()), is_untrusted: false, reads_secret: false, code_size: 48, code_cap: 64, rt_sym_id: 0, jit_threshold: 4, force_native: false));
    local r_rem = le_handle_live_remove_fn(r_add.sess, 16, [], idle);
    local inv_ok = unit_image_validate(r_b.sess.img, r_b.sess.host) == uimg_ok() && dag_validate(r_b.sess.dag) == dag_ok() && ler_verify_table_conservation(r_b.sess.vals)
        && unit_image_validate(r_i.sess.img, r_i.sess.host) == uimg_ok() && dag_validate(r_i.sess.dag) == dag_ok() && ler_verify_table_conservation(r_i.sess.vals)
        && unit_image_validate(r_rem.sess.img, r_rem.sess.host) == uimg_ok() && dag_validate(r_rem.sess.dag) == dag_ok() && ler_verify_table_conservation(r_rem.sess.vals);
    if !inv_ok { "{\"invariant_failed\":true}" }
    else if kind == 0 { le_format_live_patch_report_json(r_a.report) }
    else if kind == 1 { le_format_live_patch_report_json(r_b.report) }
    else if kind == 2 { le_format_live_patch_report_json(r_i.report) }
    else if kind == 3 { le_format_live_patch_report_json(r_add.report) }
    else if kind == 4 { le_format_live_patch_report_json(r_rem.report) }
    else if kind == 5 { le_format_live_status_json(42, le_handle_live_status(r_rem.sess, 0)) }
    else if kind == 6 { le_format_live_status_json(43, le_handle_live_status(r_rem.sess, 999)) }
    else if kind == 7 { le_format_slot_hover_card(r_b.sess, 0) }
    else { le_format_slot_inlay_label(r_b.sess, 0) }
};
main() -> int = 0;
"#;

#[test]
fn r9_lsp_live_evolve_rfc8259_json_and_hover_inlay_live_jit() -> TestRes {
    let full = format!(
        "{}\n{JSON_AND_HOVER_EMITTER}\n",
        assemble_modules(LIVE_EVOLVE_BUNDLE)?
    );
    let unit = compile_checked_default("r9_lsp_live_evolve_json", &full)?;
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit
        .interner
        .get("emit_live_envelope")
        .ok_or("missing emit_live_envelope")?;
    let json_cases: &[(i64, &[&str])] = &[
        (
            0,
            &[
                "\"method\":\"zed/livePatchReport\"",
                "\"checkpoint\":\"AlphaCutoff\"",
                "\"recompiled_count\":0",
                "\"paused\":false",
            ],
        ),
        (
            1,
            &[
                "\"method\":\"zed/livePatchReport\"",
                "\"checkpoint\":\"BodyOnlyCutoff\"",
                "\"recompiled_count\":1",
                "\"callers_recompiled\":0",
                "\"lld_invocations\":0",
                "\"retired_code_pages\":0",
                "\"leaked_objects\":0",
                "\"duplicated_external_writes\":0",
            ],
        ),
        (
            2,
            &[
                "\"checkpoint\":\"InterfaceDirtyCone\"",
                "\"recompiled_count\":4",
                "\"callers_recompiled\":3",
                "\"pe_spec_invalidated\":4",
            ],
        ),
        (
            3,
            &[
                "\"checkpoint\":\"LiveAddFn\"",
                "\"slot_id\":16",
                "\"tier\":\"InterpretedZir\"",
            ],
        ),
        (
            4,
            &[
                "\"checkpoint\":\"LiveRemoveFn\"",
                "\"slot_id\":16",
                "\"tier\":\"Tombstoned\"",
                "\"retired_code_pages\":0",
            ],
        ),
        (
            5,
            &[
                "\"id\":42",
                "\"slot_id\":0",
                "\"version\":3",
                "\"tier\":\"NativeCodePage\"",
                "\"active_slots\":16",
                "\"tombstoned_slots\":1",
            ],
        ),
        (6, &["\"id\":43", "\"error\":{\"code\":-32602}"]),
    ];

    let mut ctx = RtContext::default();
    for &(kind, needles) in json_cases {
        let out = jit.call_by_name_owned(sym, &mut ctx, &[&OwnedWord::int(kind)])?;
        let raw_json = unescape_surface_string(&format_word_surface(
            &ctx,
            out.as_ref(&ctx.heap)?,
            &unit.interner,
        ))?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak at case {kind}");
        validate_rfc8259_json(&raw_json)
            .map_err(|e| format!("invalid JSON case {kind}: {e}: {raw_json}"))?;
        for &needle in needles {
            assert!(
                raw_json.contains(needle),
                "case {kind} missing `{needle}` in `{raw_json}`"
            );
        }
    }
    let h_out = jit.call_by_name_owned(sym, &mut ctx, &[&OwnedWord::int(7)])?;
    let hover = unescape_surface_string(&format_word_surface(
        &ctx,
        h_out.as_ref(&ctx.heap)?,
        &unit.interner,
    ))?;
    ctx.heap.release(h_out)?;
    assert!(
        ctx.heap.live_objects() == 0
            && hover.contains("tier=NativeCodePage v2 last_patch=Tier0ZeroRewind reuse_bps=")
    );
    let i_out = jit.call_by_name_owned(sym, &mut ctx, &[&OwnedWord::int(8)])?;
    let inlay = unescape_surface_string(&format_word_surface(
        &ctx,
        i_out.as_ref(&ctx.heap)?,
        &unit.interner,
    ))?;
    ctx.heap.release(i_out)?;
    assert!(ctx.heap.live_objects() == 0 && inlay == "[live:NativeCodePage v2 T0]");
    assert!(
        validate_rfc8259_json("{\"bad\":}").is_err()
            && validate_rfc8259_json("{\"a\":1} junk").is_err()
    );
    Ok(())
}
