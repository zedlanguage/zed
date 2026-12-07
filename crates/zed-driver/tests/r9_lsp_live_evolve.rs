//! End-to-end verification suite for `R9-00b/lsp-live-evolve`:
//! Wires the self-hosted LSP server (`lsp_core.zed`, `lsp_core/{dag,unit_image}.zed`,
//! `lsp_handlers/hover_inlay.zed`) to live-evolving binaries (`lsp_core/live_evolve.zed`
//! and `lsp_core/live_evolve/{reconcile,stack_patch,slot_ops,telemetry}.zed`), proving
//! parse/format/check composition across all 21 LSP modules, 4-way `< 1 MB` stripped AOT
//! ELF parity across checkpoints/slot-lifecycle/reconciliation/4-tier ladder/fail-closed
//! tamper cases, and live JIT RFC-8259 JSON + hover/inlay telemetry (`live_objects() == 0`).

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
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source, format_source, format_word_surface, inspect_elf64, verify_differential,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const LIVE_EVOLVE_CORE_BUNDLE: &[&str] = &[
    "zed/tooling/lsp_core/dag.zed",
    "zed/tooling/lsp_core/unit_image.zed",
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_core/live_evolve/reconcile.zed",
    "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
    "zed/tooling/lsp_core/live_evolve.zed",
    "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
];

const LIVE_EVOLVE_BUNDLE: &[&str] = &[
    "zed/tooling/lsp_core/dag.zed",
    "zed/tooling/lsp_core/unit_image.zed",
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_handlers/hover_inlay.zed",
    "zed/tooling/lsp_core/live_evolve/reconcile.zed",
    "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
    "zed/tooling/lsp_core/live_evolve.zed",
    "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
    "zed/tooling/lsp_core/live_evolve/telemetry.zed",
];

const ALL_21_LSP_MODULES: &[&str] = &[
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
    "zed/tooling/lsp_core/live_evolve/reconcile.zed",
    "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
    "zed/tooling/lsp_core/live_evolve.zed",
    "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
    "zed/tooling/lsp_core/live_evolve/telemetry.zed",
];

const OWN_MODULES: &[&str] = &[
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_handlers/hover_inlay.zed",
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

// --- Zero-dependency strict RFC-8259 JSON parser in pure Rust ---
struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while matches!(self.bytes.get(self.pos), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }

    fn parse_string(&mut self) -> Result<(), String> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(format!("expected '\"' at {}", self.pos));
        }
        self.pos += 1;
        while let Some(&b) = self.bytes.get(self.pos) {
            self.pos += 1;
            if b == b'"' {
                return Ok(());
            }
            if b == b'\\' {
                let esc = *self.bytes.get(self.pos).ok_or("dangling escape")?;
                self.pos += 1;
                match esc {
                    b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {}
                    b'u' => {
                        for _ in 0..4 {
                            let h = *self.bytes.get(self.pos).ok_or("short \\u escape")?;
                            if !h.is_ascii_hexdigit() {
                                return Err("invalid hex digit in \\u".to_owned());
                            }
                            self.pos += 1;
                        }
                    }
                    _ => return Err(format!("invalid escape byte {esc}")),
                }
            } else if b < 0x20 {
                return Err(format!("unescaped control byte {b}"));
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_number(&mut self) -> Result<(), String> {
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        match self.bytes.get(self.pos) {
            Some(&b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid JSON number at {}", self.pos)),
        }
        if self.bytes.get(self.pos) == Some(&b'.') {
            self.pos += 1;
            if !matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                return Err("missing fraction".to_owned());
            }
            while matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(())
    }

    fn parse_value(&mut self, depth: usize) -> Result<(), String> {
        if depth > 64 {
            return Err("JSON depth exceeded".to_owned());
        }
        self.skip_ws();
        match self.bytes.get(self.pos) {
            Some(&b'"') => self.parse_string(),
            Some(&b'{') => self.parse_object(depth + 1),
            Some(&b'[') => self.parse_array(depth + 1),
            Some(&b't') if self.bytes[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(())
            }
            Some(&b'f') if self.bytes[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(())
            }
            Some(&b'n') if self.bytes[self.pos..].starts_with(b"null") => {
                self.pos += 4;
                Ok(())
            }
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            _ => Err(format!("unexpected JSON token at {}", self.pos)),
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<(), String> {
        self.pos += 1;
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(());
        }
        loop {
            self.skip_ws();
            self.parse_string()?;
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                return Err(format!("expected ':' at {}", self.pos));
            }
            self.pos += 1;
            self.parse_value(depth)?;
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return Err(format!("expected ',' or '}}' at {}", self.pos)),
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<(), String> {
        self.pos += 1;
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Ok(());
        }
        loop {
            self.parse_value(depth)?;
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b']') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return Err(format!("expected ',' or ']' at {}", self.pos)),
            }
        }
    }
}

fn validate_rfc8259_json(s: &str) -> Result<(), String> {
    let mut p = JsonParser {
        bytes: s.as_bytes(),
        pos: 0,
    };
    p.parse_value(0)?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing bytes after JSON at {}", p.pos));
    }
    Ok(())
}

fn unescape_surface_string(surf: &str) -> Result<String, String> {
    let inner = surf
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or_else(|| format!("expected quoted Zed string, got `{surf}`"))?;
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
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

fn assert_4way_and_elf_audit(tag: &str, full_src: &str, expected: &str) -> TestRes {
    let unit = compile_checked_default(&format!("{tag}.zed"), full_src)?;
    let rep = verify_differential(tag, full_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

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
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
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
    eprintln!(
        "[r9_lsp_live_evolve] {tag}: 4-way + ELF audit PASS canonical={} aot_bytes={}",
        rep.aot_canonical, linked.size_bytes
    );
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

    let rec_src = read_zed_file("zed/tooling/lsp_core/live_evolve/reconcile.zed")?;
    let _ = compile_checked_default(
        "reconcile_standalone.zed",
        &format!("{rec_src}\nmain() -> int = 0;\n"),
    )?;

    let full = format!(
        "{}\nmain() -> int = 0;\n",
        assemble_modules(ALL_21_LSP_MODULES)?
    );
    let unit = compile_checked_default("r9_00b_all_lsp_modules", &full)?;
    assert!(unit.residual().is_some());
    Ok(())
}

const CHECKPOINTS_DRIVER: &str = r#"
mk_patch_req(sid: int, alpha: int, sig: int, grants: int, sz: int, roots: [int]) -> LivePatchReq =
    LivePatchReq(
        slot_id: sid, new_alpha_hash: alpha, new_sig_hash: sig,
        new_zir_hash: le_expected_zir_hash(alpha, sig, grants), zir_grants: grants,
        rc_verified: true, trace_order_ok: true, is_untrusted: false, reads_secret: false,
        new_code_size: sz, force_native: true, dirty_root_ids: roots,
        has_schema_change: false, allow_rewind_on_incompat: false,
        old_schema: le_empty_schema(), new_schema: le_empty_schema(),
    );

main() -> (bool, int, int, int) = {
    local cap = lsp_cap_live_patch() + lsp_cap_eval();
    local s0 = le_build_session(16, cap, true);
    local idle = le_idle_snapshot();

    // Checkpoint 1 (AlphaCutoff): comment edit (new_text=9001 != 11) hits AlphaCutoff!
    local r1 = le_handle_did_change_live(s0, 0, 2, 9001, 0, 0, mk_patch_req(0, 11, 101, lsp_cap_live_patch(), 48, [0]), idle);

    // Checkpoint 2 (BodyOnlyCutoff) on slot 0 -> 1 recompiled, 0 callers, 0 LLD, 0 retired after drain.
    local r2 = le_handle_did_change_live(r1.sess, 0, 3, 9002, 0, 0, mk_patch_req(0, 505, 101, lsp_cap_live_patch(), 52, [0, 16]), idle);
    local img_ok_2 = uimg_get(r2.sess.img.atom_size, 0, 0) == 52 && uimg_get(r2.sess.img.atom_hash, 0, 0) == 505;
    local dag_ok_2 = dag_lookup_dirty_flag(r2.sess.dag, 0) == 1 && dag_lookup_dirty_flag(r2.sess.dag, 1) == 0;
    local unrel_v2 = ler_get(r2.sess.slots.version, 1, 0) == 1 && ler_get(r2.sess.slots.version, 4, 0) == 1;

    // Checkpoint 3 (InterfaceDirtyCone) on slot 0 -> propagates diamond {0,1,2,3}, node 3 cuts off early, {4..15} untouched.
    local r3 = le_handle_did_change_live(r2.sess, 0, 4, 9003, 1, 77, mk_patch_req(0, 606, 909, lsp_cap_live_patch(), 56, [0, 1, 2, 3]), idle);
    local cone_ok = r3.ok && r3.report.checkpoint == le_cp_iface_cone()
        && r3.report.recompiled_count == 4 && r3.report.swapped_count == 4
        && r3.report.callers_recompiled == 3 && r3.report.alpha_cutoff_count == 1
        && r3.report.pe_spec_invalidated == 4 && r3.report.lld_invocations == 0
        && ler_get(r3.sess.slots.version, 1, 0) == 2 && ler_get(r3.sess.slots.version, 3, 0) == 2
        && ler_get(r3.sess.slots.version, 4, 0) == 1 && dag_lookup_eval_count(r3.sess.dag, 4) == 0
        && dag_lookup_dirty_flag(r3.sess.dag, 3) == 1 && dag_lookup_dirty_flag(r3.sess.dag, 4) == 0;

    local all_ok = r1.ok && r1.report.checkpoint == le_cp_alpha_cutoff() && r1.report.recompiled_count == 0 && r1.report.swapped_count == 0 && !r1.report.paused && r1.report.alpha_cutoff_count == 1
        && r2.ok && r2.report.checkpoint == le_cp_body_cutoff() && r2.report.recompiled_count == 1 && r2.report.swapped_count == 1 && r2.report.callers_recompiled == 0 && r2.report.sig_cutoff_count == 1 && r2.report.lld_invocations == 0 && r2.report.retired_code_pages == 0 && r2.report.leaked_objects == 0
        && img_ok_2 && dag_ok_2 && unrel_v2 && cone_ok;
    (all_ok, r2.report.recompiled_count, r3.report.recompiled_count, r3.sess.ep.retired_code_pages)
};
"#;

const SLOT1_AND_STALE_CLOSURE_DRIVER: &str = r#"
mk_req_p0(sid: int, alpha: int, sig: int, sz: int, roots: [int]) -> LivePatchReq =
    LivePatchReq(
        slot_id: sid, new_alpha_hash: alpha, new_sig_hash: sig,
        new_zir_hash: le_expected_zir_hash(alpha, sig, lsp_cap_live_patch()), zir_grants: lsp_cap_live_patch(),
        rc_verified: true, trace_order_ok: true, is_untrusted: false, reads_secret: false,
        new_code_size: sz, force_native: true, dirty_root_ids: roots,
        has_schema_change: false, allow_rewind_on_incompat: false,
        old_schema: le_empty_schema(), new_schema: le_empty_schema(),
    );

main() -> (bool, int, int) = {
    local s0 = le_build_session(16, lsp_cap_live_patch() + lsp_cap_eval(), true);
    local idle = le_idle_snapshot();
    // P0-1: non-(i % 4 == 0) slot 1 (b=0, alpha=22, sig=202) alpha-cutoff, body-only cutoff, and interface cone (1 -> 3)!
    local s1a = le_handle_live_patch(s0, mk_req_p0(1, 22, 202, 48, [1]), idle);
    local s1b = le_handle_live_patch(s1a.sess, mk_req_p0(1, 522, 202, 52, [1, 17]), idle);
    local s1i = le_handle_live_patch(s1b.sess, mk_req_p0(1, 622, 9202, 56, [1, 3]), idle);
    // P0-3b: closure root 10 (kind=3=Closure, producer=10, sig=311) stays stale after an intervening body-only edit on slot 10!
    local s10i = le_handle_live_patch(s1i.sess, mk_req_p0(10, 733, 9311, 52, []), idle);
    local s10b = le_handle_live_patch(s10i.sess, mk_req_p0(10, 833, 9311, 52, [10]), idle);
    local ok = s1a.ok && s1a.report.checkpoint == le_cp_alpha_cutoff() && s1a.report.recompiled_count == 0
        && s1b.ok && s1b.report.checkpoint == le_cp_body_cutoff() && s1b.report.recompiled_count == 1 && s1b.report.callers_recompiled == 0 && s1b.report.swapped_count == 1 && ler_get(s1b.sess.slots.version, 3, 0) == 1
        && s1i.ok && s1i.report.checkpoint == le_cp_iface_cone() && s1i.report.recompiled_count == 2 && s1i.report.callers_recompiled == 1 && s1i.report.swapped_count == 2 && ler_get(s1i.sess.slots.version, 3, 0) == 2 && ler_get(s1i.sess.slots.version, 2, 0) == 1
        && s10i.ok && s10b.ok && s10b.report.checkpoint == le_cp_body_cutoff()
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

    // 1. zed/liveAddFn + P0-2 capability/lifecycle gating on le_invoke_slot:
    //    EvalCap-only executes in InterpretedZir WITHOUT promoting to NativeCodePage; EvalCap|LivePatchCap promotes at N_jit*=3!
    local add_req = LiveAddReq(
        alpha_hash: 777, sig_hash: 888, zir_hash: le_expected_zir_hash(777, 888, lsp_cap_live_patch()),
        zir_grants: lsp_cap_live_patch(), rc_verified: true, trace_order_ok: true,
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

    // 2. zed/liveRemoveFn while slot 16 is active on stack -> Tier 3A Defer keeps code page pinned until frame returns!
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

    // 3. zed/liveStatus works read-only even with cap_mask = 0; missing cap / uninit / bad rt_sym_id fail closed!
    local ro_sess = le_with_srv(drained, drained.srv, 0);
    local st0 = le_handle_live_status(ro_sess, 0);
    local st16 = le_handle_live_status(ro_sess, new_sid);
    local e_add_nocap = le_handle_live_add_fn(ro_sess, add_req);
    local e_rem_nocap = le_handle_live_remove_fn(ro_sess, 0, [], idle);
    local e_st_uninit = le_handle_live_status(le_with_srv(s0, lsp_server_new(0, 9, 0, 16), cap), 0);
    local e_add_rt = le_handle_live_add_fn(s0, LiveAddReq(alpha_hash: 1, sig_hash: 2, zir_hash: le_expected_zir_hash(1, 2, 1), zir_grants: 1, rc_verified: true, trace_order_ok: true, is_untrusted: false, reads_secret: false, code_size: 48, code_cap: 64, rt_sym_id: 99, jit_threshold: 4, force_native: false));

    local all_ok = r4.ok && new_sid == 16 && r4.report.tier == le_tier_interp()
        && unit_image_validate(r4.sess.img, r4.sess.host) == uimg_ok()
        && dag_validate(r4.sess.dag) == dag_ok()
        && !e_inv_nocap.ok && e_inv_nocap.err_code == lsp_err_cap_denied()
        && !e_inv_uninit.ok && e_inv_uninit.err_code == lsp_err_not_initialized()
        && !e_inv_shut.ok && e_inv_shut.err_code == jsonrpc_invalid_request()
        && eo1.ok && eo2.ok && eo3.ok && !eo3.promoted_to_native && eo3.tier == le_tier_interp()
        && inv1.ok && !inv1.promoted_to_native && inv1.tier == le_tier_interp()
        && inv2.ok && !inv2.promoted_to_native && inv2.tier == le_tier_interp()
        && inv3.ok && inv3.promoted_to_native && inv3.tier == le_tier_native()
        && r5.ok && r5.report.recovery_tier == ler_tier3_defer() && r5.sess.ep.retired_code_pages == 1 && r5.sess.ep.pinned_epoch_refs == 1
        && premature_drain.ep.retired_code_pages == 1 && drained.ep.retired_code_pages == 0 && drained.ep.pinned_epoch_refs == 0
        && !call_removed.ok && call_removed.err_code == lsp_err_fn_removed()
        && !double_remove.ok && double_remove.err_code == lsp_err_fn_removed()
        && st0.ok && st0.version == 1 && st0.active_slots == 16 && st0.tombstoned_slots == 1
        && st16.ok && st16.tier == le_tier_tombstoned()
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
        assemble_modules(&LIVE_EVOLVE_CORE_BUNDLE[..6])?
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
        assemble_modules(&LIVE_EVOLVE_CORE_BUNDLE[..6])?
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
    // 1. Structural MigratePlan: reorder + widen + add default + drop old vs narrowing/missing-default/dup rejection.
    local old_s = SchemaSpec(field_name_hash: [10, 20, 30], field_type_tag: [ler_ty_narrow_int(), ler_ty_union_v1(), ler_ty_bool()], field_has_default: [0, 0, 0]);
    local new_s = SchemaSpec(field_name_hash: [20, 10, 40], field_type_tag: [ler_ty_union_v2(), ler_ty_int(), ler_ty_str()], field_has_default: [0, 0, 1]);
    local mp_ok = ler_plan_record_migration(old_s, new_s);
    local bad_narrow = ler_plan_record_migration(
        SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_int()], field_has_default: [0]),
        SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_narrow_int()], field_has_default: [0]),
    );
    local bad_union = ler_plan_record_migration(
        SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_union_v2()], field_has_default: [0]),
        SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_union_v1()], field_has_default: [0]),
    );
    local bad_def = ler_plan_record_migration(
        SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_int()], field_has_default: [0]),
        SchemaSpec(field_name_hash: [10, 99], field_type_tag: [ler_ty_int(), ler_ty_int()], field_has_default: [0, 0]),
    );
    local bad_dup = ler_plan_record_migration(
        SchemaSpec(field_name_hash: [10, 10], field_type_tag: [ler_ty_int(), ler_ty_int()], field_has_default: [0, 0]),
        new_s,
    );

    // 2. ReconcileState across all 4 partitions + P0-3a multi-epoch no-remigration + P0-3c global conservation + underflow check.
    local tbl = LiveValueTable(
        root_count: 8, live_root_count: 8, live_objects_total: 12, live_handles_total: 3,
        val_kind: [1, 2, 3, 4, 4, 4, 1, 2], producer_slot: [0, 0, 1, 0, 1, 2, 3, 3],
        producer_alpha: [11, 11, 12, 11, 12, 13, 14, 14],
        val_content_hash: [100, 200, 300, 400, 500, 600, 700, 800],
        next_content_hash: [100, 299, 300, 499, 599, 600, 700, 800],
        closure_sig_hash: [101, 101, 102, 101, 102, 103, 104, 104],
        schema_compat: [0, 0, 0, 1, 0, 0, -1, 0], handle_diffable: [0, 0, 0, 1, 0, 0, 0, 0],
        rc_live: [1, 2, 2, 2, 1, 1, 2, 1], state_tag: [0, 0, 0, 0, 0, 0, 0, 0], reconciled_epoch: [0, 0, 0, 0, 0, 0, 0, 0],
    );
    local rr = ler_reconcile_cone(tbl, [2, 2, 2, 0], [0, 0, 1, 0], [0, 1, 0, 0], [101, 999, 103, 104], [0, 0, 1, 2, 3, 4, 5, 6], 2, 1, 1);
    // P0-3a: Subsequent epoch 3 on root 3 must NOT re-migrate (schema_compat[3] cleared to 0)!
    local rr_ep3 = ler_reconcile_cone(rr.tbl, [0, 0, 0, 3], [0, 0, 1, 0], [0, 0, 0, 0], [101, 999, 103, 104], [3], 3, 1, 1);
    local cons_ok = ler_verify_table_conservation(tbl) && ler_verify_table_conservation(rr.tbl) && ler_verify_table_conservation(rr_ep3.tbl);
    // P0-3c: Underflowing live_objects_total fails closed!
    local bad_tbl = LiveValueTable(
        root_count: 1, live_root_count: 1, live_objects_total: 1, live_handles_total: 0,
        val_kind: [1], producer_slot: [0], producer_alpha: [11], val_content_hash: [1],
        next_content_hash: [2], closure_sig_hash: [101], schema_compat: [0], handle_diffable: [0],
        rc_live: [3], state_tag: [0], reconciled_epoch: [0],
    );
    local rr_bad = ler_reconcile_cone(bad_tbl, [2], [1], [0], [101], [0], 2, 0, 0);

    // 3. Deterministic 4-Tier Stack Patching Ladder + P1 Tier 3B [wcd..depth) port_reads_logged & EvalCap gates!
    local dirty_s = [2, 2, 0, 0];
    local tomb_s = [0, 0, 0, 0];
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
        && !bad_def.ok && bad_def.err == ler_err_missing_default()
        && !bad_dup.ok && bad_dup.err == ler_err_dup_field()
        && rr.ok && rr.values_reused_o1 == 1 && rr.values_early_cutoff == 1 && rr.values_recomputed == 2
        && rr.values_migrated == 1 && rr.incompatible_migrations == 1 && ler_get(rr.tbl.schema_compat, 3, -1) == 0
        && rr_ep3.ok && rr_ep3.values_migrated == 0 && rr_ep3.values_dropped_perceus == 0
        && cons_ok && !rr_bad.ok && rr_bad.err == ler_err_bad_dims()
        && rr.retained_handles_patched == 1 && rr.retained_handles_released == 2 && rr.retained_handles_recreated == 1
        && rr.leaked_objects == 0 && rr.leaked_handles == 0 && rr.tbl.live_handles_total == 2 && rr.tbl.live_root_count == 5
        && p0.ok && p0.recovery_tier == ler_tier0_zero_rewind() && p0.frames_unwound == 0
        && p1.ok && p1.recovery_tier == ler_tier1_osr() && p1.overlap_k_star == 1 && p1.frames_osr_migrated == 2 && p1.frames_unwound == 0
        && p2.ok && p2.recovery_tier == ler_tier2_rewind_replay() && p2.frames_unwound == 2 && p2.rcs_dropped == 7 && p2.handles_released == 3 && p2.txns_rolled_back == 2 && p2.restored_port_cursor == 5 && p2.replay_memo_hits == 10 && p2.duplicated_external_writes == 0
        && p3a.ok && p3a.recovery_tier == ler_tier3_defer() && p3a.deferred_epochs == 1 && p3a.duplicated_external_writes == 0
        && p3b.ok && p3b.recovery_tier == ler_tier3_checkpoint() && p3b.frames_unwound == 2 && p3b.restored_port_cursor == 4 && p3b.duplicated_external_writes == 0
        && p3b_no_eval.ok && p3b_no_eval.recovery_tier == ler_tier3_defer()
        && p3b_unlog.ok && p3b_unlog.recovery_tier == ler_tier3_defer();
    (all_ok, rr.values_early_cutoff, p1.frames_osr_migrated, p2.rcs_dropped, p3a.duplicated_external_writes + p3b.duplicated_external_writes)
};
"#;

#[test]
fn r9_lsp_live_evolve_reconcile_and_4tier_stack_ladder_4way_parity() -> TestRes {
    let full = format!(
        "{}\n{RECONCILE_AND_LADDER_DRIVER}\n",
        assemble_modules(&[
            "zed/tooling/lsp_core.zed",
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
mk_req(sid: int, alpha: int, sig: int, zh: int, grants: int, rc_ok: bool, to_ok: bool, untr: bool, sec: bool, sz: int) -> LivePatchReq =
    LivePatchReq(
        slot_id: sid, new_alpha_hash: alpha, new_sig_hash: sig, new_zir_hash: zh, zir_grants: grants,
        rc_verified: rc_ok, trace_order_ok: to_ok, is_untrusted: untr, reads_secret: sec,
        new_code_size: sz, force_native: true, dirty_root_ids: [0],
        has_schema_change: false, allow_rewind_on_incompat: false,
        old_schema: le_empty_schema(), new_schema: le_empty_schema(),
    );

main() -> (bool, int) = {
    local cap = lsp_cap_live_patch() + lsp_cap_eval();
    local s_ok = le_build_session(8, cap, true);
    local s_nocap = le_build_session(8, lsp_cap_eval(), true);
    local idle = le_idle_snapshot();
    local good_zh = le_expected_zir_hash(500, 101, lsp_cap_live_patch());

    local e1 = le_handle_live_patch(s_nocap, mk_req(0, 500, 101, good_zh, lsp_cap_live_patch(), true, true, false, false, 48), idle);
    local s_uninit = le_with_srv(s_ok, lsp_server_new(0, 9, 0, 16), cap);
    local s_shut = le_with_srv(s_ok, lsp_handle_shutdown(s_ok.srv).srv, cap);
    local e4 = le_handle_live_patch(s_uninit, mk_req(0, 500, 101, good_zh, lsp_cap_live_patch(), true, true, false, false, 48), idle);
    local e6 = le_handle_live_patch(s_shut, mk_req(0, 500, 101, good_zh, lsp_cap_live_patch(), true, true, false, false, 48), idle);
    local e7 = le_handle_live_patch(s_ok, mk_req(0, 500, 101, good_zh + 1, lsp_cap_live_patch(), true, true, false, false, 48), idle);
    local e8 = le_handle_live_patch(s_ok, mk_req(0, 500, 101, good_zh, lsp_cap_live_patch(), false, true, false, false, 48), idle);
    local e9 = le_handle_live_patch(s_ok, mk_req(0, 500, 101, good_zh, lsp_cap_live_patch(), true, false, false, false, 48), idle);
    local e10 = le_handle_live_patch(s_ok, mk_req(0, 500, 101, le_expected_zir_hash(500, 101, 4), 4, true, true, false, false, 48), idle);
    local e11 = le_handle_live_patch(s_ok, mk_req(0, 500, 101, good_zh, lsp_cap_live_patch(), true, true, true, true, 48), idle);
    local e12 = le_handle_live_patch(s_ok, mk_req(0, 500, 101, good_zh, lsp_cap_live_patch(), true, true, false, false, 65), idle);
    local e13 = le_handle_live_patch(s_ok, mk_req(0, 500, 101, good_zh, lsp_cap_live_patch(), true, true, false, false, 10), idle);
    local e14 = le_handle_live_patch(s_ok, mk_req(99, 500, 101, good_zh, lsp_cap_live_patch(), true, true, false, false, 48), idle);
    local bad_mig_req = LivePatchReq(
        slot_id: 0, new_alpha_hash: 600, new_sig_hash: 999, new_zir_hash: le_expected_zir_hash(600, 999, lsp_cap_live_patch()),
        zir_grants: lsp_cap_live_patch(), rc_verified: true, trace_order_ok: true, is_untrusted: false, reads_secret: false,
        new_code_size: 48, force_native: true, dirty_root_ids: [0], has_schema_change: true, allow_rewind_on_incompat: false,
        old_schema: SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_int()], field_has_default: [0]),
        new_schema: SchemaSpec(field_name_hash: [10], field_type_tag: [ler_ty_narrow_int()], field_has_default: [0]),
    );
    local e15 = le_handle_live_patch(s_ok, bad_mig_req, idle);
    local e16 = le_handle_did_change_live(s_ok, 0, 2, 9901, 0, 0, mk_req(0, 500, 101, good_zh + 99, lsp_cap_live_patch(), true, true, false, false, 48), idle);
    local e17 = le_handle_did_change_live(s_ok, 0, 1, 9902, 0, 0, mk_req(0, 500, 101, good_zh, lsp_cap_live_patch(), true, true, false, false, 48), idle);
    local r_same_txt = le_handle_did_change_live(s_ok, 0, 2, 11, 0, 0, mk_req(0, 11, 101, le_expected_zir_hash(11, 101, lsp_cap_live_patch()), lsp_cap_live_patch(), true, true, false, false, 48), idle);
    local rolled_back_ver = lsp_get(e16.sess.srv.doc_version, 0, -1) == 1 && r_same_txt.ok && r_same_txt.report.checkpoint == le_cp_none();

    local checks = (!e1.ok && e1.err_code == lsp_err_cap_denied())
        && (!e4.ok && e4.err_code == lsp_err_not_initialized())
        && (!e6.ok && e6.err_code == jsonrpc_invalid_request())
        && (!e7.ok && e7.err_code == lsp_err_invalid_zir())
        && (!e8.ok && e8.err_code == lsp_err_invalid_zir())
        && (!e9.ok && e9.err_code == lsp_err_invalid_zir())
        && (!e10.ok && e10.err_code == lsp_err_cap_denied())
        && (!e11.ok && e11.err_code == lsp_err_cap_denied())
        && (!e12.ok && e12.err_code == lsp_err_invalid_zir())
        && (!e13.ok && e13.err_code == lsp_err_invalid_zir())
        && (!e14.ok && e14.err_code == jsonrpc_invalid_params())
        && (!e15.ok && e15.err_code == lsp_err_migrate_incompat())
        && (!e16.ok && e16.err_code == lsp_err_invalid_zir() && rolled_back_ver)
        && (!e17.ok && e17.err_code == lsp_err_stale_version());
    (checks, 14)
};
"#;

#[test]
fn r9_lsp_live_evolve_fail_closed_authority_and_tamper_4way_parity() -> TestRes {
    let full = format!(
        "{}\n{FAIL_CLOSED_TAMPER_DRIVER}\n",
        assemble_modules(&LIVE_EVOLVE_CORE_BUNDLE[..6])?
    );
    assert_4way_and_elf_audit("r9_lsp_le_fail_closed", &full, "tuple:(bool:true,int:14)")
}

const JSON_AND_HOVER_EMITTER: &str = r#"
mk_jreq(alpha: int, sig: int, sz: int, roots: [int]) -> LivePatchReq =
    LivePatchReq(
        slot_id: 0, new_alpha_hash: alpha, new_sig_hash: sig,
        new_zir_hash: le_expected_zir_hash(alpha, sig, lsp_cap_live_patch()), zir_grants: lsp_cap_live_patch(),
        rc_verified: true, trace_order_ok: true, is_untrusted: false, reads_secret: false,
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
    local r_add = le_handle_live_add_fn(r_i.sess, LiveAddReq(alpha_hash: 777, sig_hash: 888, zir_hash: le_expected_zir_hash(777, 888, lsp_cap_live_patch()), zir_grants: lsp_cap_live_patch(), rc_verified: true, trace_order_ok: true, is_untrusted: false, reads_secret: false, code_size: 48, code_cap: 64, rt_sym_id: 0, jit_threshold: 4, force_native: false));
    local r_rem = le_handle_live_remove_fn(r_add.sess, 16, [], idle);
    local inv_ok = unit_image_validate(r_b.sess.img, r_b.sess.host) == uimg_ok()
        && dag_validate(r_b.sess.dag) == dag_ok()
        && ler_verify_table_conservation(r_b.sess.vals)
        && unit_image_validate(r_i.sess.img, r_i.sess.host) == uimg_ok()
        && dag_validate(r_i.sess.dag) == dag_ok()
        && ler_verify_table_conservation(r_i.sess.vals)
        && unit_image_validate(r_rem.sess.img, r_rem.sess.host) == uimg_ok()
        && dag_validate(r_rem.sess.dag) == dag_ok()
        && ler_verify_table_conservation(r_rem.sess.vals);
    if !inv_ok {
        "{\"invariant_failed\":true}"
    } else if kind == 0 {
        le_format_live_patch_report_json(r_a.report)
    } else if kind == 1 {
        le_format_live_patch_report_json(r_b.report)
    } else if kind == 2 {
        le_format_live_patch_report_json(r_i.report)
    } else if kind == 3 {
        le_format_live_patch_report_json(r_add.report)
    } else if kind == 4 {
        le_format_live_patch_report_json(r_rem.report)
    } else if kind == 5 {
        le_format_live_status_json(42, le_handle_live_status(r_rem.sess, 0))
    } else if kind == 6 {
        le_format_live_status_json(43, le_handle_live_status(r_rem.sess, 999))
    } else if kind == 7 {
        le_format_slot_hover_card(r_b.sess, 0)
    } else {
        le_format_slot_inlay_label(r_b.sess, 0)
    }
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
                "\"swapped_count\":0",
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
        let arg = OwnedWord::int(kind);
        let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg])?;
        let surf = format_word_surface(&ctx, out.as_ref(&ctx.heap)?, &unit.interner);
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak at case {kind}");
        let raw_json = unescape_surface_string(&surf)?;
        validate_rfc8259_json(&raw_json)
            .map_err(|e| format!("invalid RFC-8259 JSON for case {kind}: {e}: {raw_json}"))?;
        for &needle in needles {
            assert!(
                raw_json.contains(needle),
                "case {kind} missing `{needle}` in `{raw_json}`"
            );
        }
    }

    let hover_out = jit.call_by_name_owned(sym, &mut ctx, &[&OwnedWord::int(7)])?;
    let hover_str = unescape_surface_string(&format_word_surface(
        &ctx,
        hover_out.as_ref(&ctx.heap)?,
        &unit.interner,
    ))?;
    ctx.heap.release(hover_out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert!(
        hover_str.contains("tier=NativeCodePage v2 last_patch=Tier0ZeroRewind reuse_bps="),
        "unexpected hover card: {hover_str}"
    );

    let inlay_out = jit.call_by_name_owned(sym, &mut ctx, &[&OwnedWord::int(8)])?;
    let inlay_str = unescape_surface_string(&format_word_surface(
        &ctx,
        inlay_out.as_ref(&ctx.heap)?,
        &unit.interner,
    ))?;
    ctx.heap.release(inlay_out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(inlay_str, "[live:NativeCodePage v2 T0]");
    assert!(validate_rfc8259_json("{\"bad\":}").is_err());
    assert!(validate_rfc8259_json("{\"a\":1} junk").is_err());
    Ok(())
}
