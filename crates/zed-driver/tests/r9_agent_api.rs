//! End-to-end verification suite for `R9-01a/agent-api`:
//! Self-hosted Agent API modules (`zed/tooling/agent_api.zed` +
//! `zed/tooling/agent_api/{repair_rpc,mcp_stdio,semantic_diff,evals_harness}.zed`):
//!
//! 1. All 5 `.zed` modules parse cleanly, format idempotently, and pass `zed-check`
//!    under default uniform four-form blocks;
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE Residual JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols across defined and undefined ELF
//!    symbols, `0` host rpaths, `live_objects() == 0`) on every module and their full
//!    end-to-end composition;
//! 3. Strict pure-Rust RFC-8259 JSON parser validating every JSON payload emitted by
//!    Zed (`DiagDoc`, MCP `tools/list` / `tools/call` / errors, and 31-program `zed-evals`
//!    scorecard), plus live native JIT 1-to-1 verification of all 7 `zed_diag::RepairSafety`
//!    variants and all 31 falsification corpus task entries.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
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
use zed_diag::RepairSafety;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, format_source_with_mode, format_word_surface, inspect_elf64,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

const AGENT_MODULES: &[&str] = &[
    "zed/tooling/agent_api/repair_rpc.zed",
    "zed/tooling/agent_api/mcp_stdio.zed",
    "zed/tooling/agent_api/semantic_diff.zed",
    "zed/tooling/agent_api/evals_harness.zed",
    "zed/tooling/agent_api.zed",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_agent_api_{tag_name}_{}_{}",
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

// --- Zero-dependency strict RFC-8259 JSON validator in Rust ---
struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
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
                return Err("missing fraction digits".to_owned());
            }
            while matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(())
    }

    fn parse_value(&mut self, depth: usize) -> Result<(), String> {
        if depth > 64 {
            return Err("JSON nesting depth exceeded".to_owned());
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

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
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

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "zed-check errors in `{name}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn assert_4way_and_elf_audit(tag: &str, full_src: &str, expected: &str) -> TestRes {
    let unit = compile_checked_default(&format!("{tag}.zed"), full_src)?;
    let rep = verify_differential_with_mode(
        tag,
        full_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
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
        "[r9_agent_api] {tag}: 4-way + ELF audit PASS canonical={} aot_bytes={}",
        rep.aot_canonical, linked.size_bytes
    );
    Ok(())
}

#[test]
fn r9_agent_api_all_5_modules_parse_format_and_check_cleanly() -> TestRes {
    for (idx, &rel) in AGENT_MODULES.iter().enumerate() {
        let src = read_zed_file(rel)?;
        assert!(!src.is_empty(), "empty module {rel}");
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(
            FileId(idx as u32 + 1),
            &src,
            &mut interner,
            SyntaxMode::DotAssign,
        );
        assert!(
            parsed.errors.is_empty(),
            "parse errors in `{rel}`: {:?}",
            parsed.errors
        );
        let fmt1 = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        let fmt2 = format_source_with_mode(rel, &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "formatter not idempotent on `{rel}`"
        );
        let with_stub = format!("{src}\n\nmain() -> int = 0;\n");
        let _ = compile_checked_default(rel, &with_stub)?;
    }
    Ok(())
}

const REPAIR_RPC_DRIVER: &str = r#"
main() -> (int, bool, Utf8String, Utf8String) = {
    doc = AgentDiagDoc(
        code_id: diag_code_div_by_zero(),
        severity: diag_sev_error(),
        file_id: 1,
        span_start: 10,
        span_end: 24,
        constraints: [1, 2],
        repairs: [
            RepairMenuEntry(repair_id: 1, safety: repair_behavior_preserving(), expect_hash: 4242, verified: true, edit_start: 10, edit_end: 24),
            RepairMenuEntry(repair_id: 2, safety: repair_semantic_choice(), expect_hash: 4242, verified: true, edit_start: 10, edit_end: 24),
        ],
    );
    diag_js = emit_diag_doc_json(doc);
    esc_js = rpc_escape_json_bytes(Bytes(97, 34, 92, 10, 1, 122));

    // Unsorted non-overlapping valid edits succeed atomically.
    ok_rpc = apply_verified_patch_rpc(
        100, 4242, 4242, true, repair_behavior_preserving(), true,
        [EditSpan(start: 30, end_pos: 40, new_hash: 9), EditSpan(start: 10, end_pos: 20, new_hash: 7)],
    );
    // Fail-closed refusals: stale expect_hash, unverified, strict draft, span OOB, overlapping, duplicate point.
    r_stale = apply_verified_patch_rpc(100, 4242, 9999, true, repair_behavior_preserving(), true, [EditSpan(start: 0, end_pos: 4, new_hash: 1)]);
    r_unver = apply_verified_patch_rpc(100, 4242, 4242, false, repair_behavior_preserving(), true, [EditSpan(start: 0, end_pos: 4, new_hash: 1)]);
    r_draft = apply_verified_patch_rpc(100, 4242, 4242, true, repair_draft(), true, [EditSpan(start: 0, end_pos: 4, new_hash: 1)]);
    r_oob = apply_verified_patch_rpc(100, 4242, 4242, true, repair_behavior_preserving(), true, [EditSpan(start: 90, end_pos: 105, new_hash: 1)]);
    r_ovl = apply_verified_patch_rpc(
        100, 4242, 4242, true, repair_behavior_preserving(), true,
        [EditSpan(start: 20, end_pos: 30, new_hash: 2), EditSpan(start: 15, end_pos: 25, new_hash: 1)],
    );
    r_dup_pt = apply_verified_patch_rpc(
        100, 4242, 4242, true, repair_behavior_preserving(), true,
        [EditSpan(start: 5, end_pos: 5, new_hash: 1), EditSpan(start: 5, end_pos: 5, new_hash: 2)],
    );
    flags = ok_rpc.ok && ok_rpc.applied_count == 2 && ok_rpc.new_hash != 4242
        && !r_stale.ok && r_stale.err_code == rpc_err_stale_hash()
        && !r_unver.ok && r_unver.err_code == rpc_err_unverified()
        && !r_draft.ok && r_draft.err_code == rpc_err_strict_draft()
        && !r_oob.ok && r_oob.err_code == rpc_err_span_oob()
        && !r_ovl.ok && r_ovl.err_code == rpc_err_overlap()
        && !r_dup_pt.ok && r_dup_pt.err_code == rpc_err_overlap();
    (ok_rpc.applied_count, flags, diag_js, esc_js)
};
"#;

#[test]
fn r9_agent_api_repair_rpc_json_and_fail_closed_4way_parity() -> TestRes {
    let src = read_zed_file("zed/tooling/agent_api/repair_rpc.zed")?;
    let want_diag = "{\"code\":\"E_DIV_BY_ZERO\",\"severity\":\"error\",\"span\":{\"file\":1,\"start\":10,\"end\":24},\"active_constraints\":[\"denom != 0\",\"x in [0..=100]\"],\"repairs\":[{\"id\":1,\"safety\":\"BehaviorPreserving\",\"expect_hash\":\"00001092\",\"verified\":true,\"span\":{\"start\":10,\"end\":24}},{\"id\":2,\"safety\":\"SemanticChoice\",\"expect_hash\":\"00001092\",\"verified\":true,\"span\":{\"start\":10,\"end\":24}}]}";
    let want_esc = "\"a\\\"\\\\\\n\\u0001z\"";
    validate_rfc8259_json(want_diag)?;
    validate_rfc8259_json(want_esc)?;
    let full = format!("{src}\n\n{REPAIR_RPC_DRIVER}\n");
    let expected = format!(
        "tuple:(int:2,bool:true,str:\"{}\",str:\"{}\")",
        want_diag.replace('\\', "\\\\").replace('"', "\\\""),
        want_esc.replace('\\', "\\\\").replace('"', "\\\"")
    );
    assert_4way_and_elf_audit("r9_agent_repair_rpc", &full, &expected)
}

#[test]
fn r9_agent_api_mcp_stdio_framing_and_dispatch_4way_parity() -> TestRes {
    let src = read_zed_file("zed/tooling/agent_api/mcp_stdio.zed")?;
    let cl_ok = bytes_lit(b"Content-Length: 17\r\n\r\n{\"jsonrpc\":\"2.0\"}");
    let nd_ok = bytes_lit(b"{\"jsonrpc\":\"2.0\",\"id\":1}\n");
    let bad_brace = bytes_lit(b"{\"a\":1}{\"b\":2}\n");
    let bad_unclosed = bytes_lit(b"{\"a\":\"unclosed}\n");
    let bad_trunc = bytes_lit(b"Content-Length: 25\r\n\r\n{\"id\":1}");

    let driver = format!(
        r#"
main() -> (int, bool, Utf8String, Utf8String) = {{
    f_cl = mcp_parse_stdio_frame({cl_ok});
    f_nd = mcp_parse_stdio_frame({nd_ok});
    f_two = mcp_parse_stdio_frame({bad_brace});
    f_str = mcp_parse_stdio_frame({bad_unclosed});
    f_tr = mcp_parse_stdio_frame({bad_trunc});

    s0 = mcp_server_new(10);
    pre = mcp_handle_request(s0, 1, mcp_m_tools_list(), 0, 0, 0);
    init = mcp_handle_request(s0, 2, mcp_m_initialize(), 0, 0, 0);
    list = mcp_handle_request(init.srv, 3, mcp_m_tools_list(), 0, 0, 0);
    unk_m = mcp_handle_request(list.srv, 4, 99, 0, 0, 0);
    bad_p = mcp_handle_request(list.srv, 5, mcp_m_tools_call(), mcp_tool_repair_apply(), 1, 0);
    call_ok = mcp_handle_request(list.srv, 6, mcp_m_tools_call(), mcp_tool_diff_impact(), 2, 777);
    shut = mcp_handle_request(call_ok.srv, 7, mcp_m_shutdown(), 0, 0, 0);
    post = mcp_handle_request(shut.srv, 8, mcp_m_tools_list(), 0, 0, 0);

    flags = f_cl.ok && f_cl.mode == mcp_frame_content_length()
        && f_nd.ok && f_nd.mode == mcp_frame_ndjson()
        && !f_two.ok && f_two.err_code == mcp_err_parse()
        && !f_str.ok && f_str.err_code == mcp_err_parse()
        && !f_tr.ok && f_tr.err_code == mcp_err_parse()
        && !pre.ok && pre.err_code == mcp_err_not_initialized()
        && init.ok && list.ok && list.result_code == 6
        && !unk_m.ok && unk_m.err_code == mcp_err_method_not_found()
        && !bad_p.ok && bad_p.err_code == mcp_err_invalid_params()
        && call_ok.ok && call_ok.srv.total_calls == 1
        && shut.ok && !post.ok && post.err_code == mcp_err_invalid_request();
    (call_ok.srv.workspace_epoch, flags, list.response_json, call_ok.response_json)
}};
"#
    );
    let want_list = "{\"jsonrpc\":\"2.0\",\"id\":3,\"result\":{\"tools\":[{\"name\":\"zed_check\"},{\"name\":\"zed_query_type\"},{\"name\":\"zed_explain\"},{\"name\":\"zed_repair_apply\"},{\"name\":\"zed_diff_impact\"},{\"name\":\"zed_evals_run\"}]}}";
    let want_call = "{\"jsonrpc\":\"2.0\",\"id\":6,\"result\":{\"tool\":\"zed_diff_impact\",\"epoch\":11,\"digest\":777}}";
    validate_rfc8259_json(want_list)?;
    validate_rfc8259_json(want_call)?;
    let full = format!("{src}\n\n{driver}\n");
    let expected = format!(
        "tuple:(int:11,bool:true,str:\"{}\",str:\"{}\")",
        want_list.replace('"', "\\\""),
        want_call.replace('"', "\\\"")
    );
    assert_4way_and_elf_audit("r9_agent_mcp_stdio", &full, &expected)
}

const SDIFF_DRIVER: &str = r#"
main() -> (int, int, int, int, bool) = {
    // Alpha-invariance under dead-node insertion AND arbitrary node permutation:
    // G1: n0=param, n1=const(7), n2=add(n0, n1) [root=2]
    // G2: n0=add(n2, n1), n1=const(7), n2=param, n3=dead_const(999) [root=0] -> IDENTICAL alpha digest!
    g1 = [
        AlphaIrNode(kind: 2, op: 0, imm: 0, in0: -1, in1: -1),
        AlphaIrNode(kind: 1, op: 0, imm: 7, in0: -1, in1: -1),
        AlphaIrNode(kind: 3, op: 1, imm: 0, in0: 0, in1: 1),
    ];
    g2 = [
        AlphaIrNode(kind: 3, op: 1, imm: 0, in0: 2, in1: 1),
        AlphaIrNode(kind: 1, op: 0, imm: 7, in0: -1, in1: -1),
        AlphaIrNode(kind: 2, op: 0, imm: 0, in0: -1, in1: -1),
        AlphaIrNode(kind: 1, op: 0, imm: 999, in0: -1, in1: -1),
    ];
    g3 = [
        AlphaIrNode(kind: 2, op: 0, imm: 0, in0: -1, in1: -1),
        AlphaIrNode(kind: 1, op: 0, imm: 8, in0: -1, in1: -1),
        AlphaIrNode(kind: 3, op: 1, imm: 0, in0: 0, in1: 1),
    ];
    h1 = sdiff_alpha_unit_digest(g1, 2, 1);
    h2 = sdiff_alpha_unit_digest(g2, 0, 1);
    h3 = sdiff_alpha_unit_digest(g3, 2, 1);

    // Zero semantic changes on alpha-equivalent snapshots:
    snap_a = UnitSnapshot(unit_ids: [0, 1, 2, 3, 4], sig_hashes: [10, 20, 30, 40, 50], body_hashes: [h1, 2, 3, 4, 5]);
    snap_alpha = UnitSnapshot(unit_ids: [0, 1, 2, 3, 4], sig_hashes: [10, 20, 30, 40, 50], body_hashes: [h2, 2, 3, 4, 5]);
    d_zero = sdiff_compare_snapshots(snap_a, snap_alpha);

    // Real semantic diff: unit 0 sig changed, unit 4 body changed, unit 5 added.
    snap_b = UnitSnapshot(unit_ids: [0, 1, 2, 3, 4, 5], sig_hashes: [99, 20, 30, 40, 50, 60], body_hashes: [h3, 2, 3, 4, 55, 66]);
    d_real = sdiff_compare_snapshots(snap_a, snap_b);

    // Reverse-dep diamond 0 -> {1, 2} -> 3, unrelated 4, 5: seed=[0] -> exact topological order [0, 1, 2, 3].
    dep_g = ImpactGraph(node_count: 6, edge_count: 4, rev_off: [0, 2, 3, 4, 4, 4, 4], rev_dst: [1, 2, 3, 3]);
    wl = sdiff_compute_impact_worklist(dep_g, [0]);
    // Cycle fail-closed: 0 -> 1 -> 2 -> 1 AND self-loop 0 -> 0.
    cyc_g = ImpactGraph(node_count: 3, edge_count: 3, rev_off: [0, 1, 2, 3], rev_dst: [1, 2, 1]);
    self_g = ImpactGraph(node_count: 1, edge_count: 1, rev_off: [0, 1], rev_dst: [0]);
    wl_cyc = sdiff_compute_impact_worklist(cyc_g, [0]);
    wl_self = sdiff_compute_impact_worklist(self_g, [0]);

    topo_ok = wl.ok && wl.cone_size == 4
        && sdiff_get(wl.order, 0, -1) == 0 && sdiff_get(wl.order, 3, -1) == 3;
    flags = h1 == h2 && h1 != h3
        && sdiff_alpha_unchanged_fast(snap_a, snap_alpha, 0) == 1
        && d_zero.ok && d_zero.sig_changed_count == 0 && d_zero.body_changed_count == 0 && d_zero.unchanged_count == 5
        && d_real.ok && d_real.added_count == 1 && d_real.sig_changed_count == 1 && d_real.body_changed_count == 1 && d_real.unchanged_count == 3
        && topo_ok
        && !wl_cyc.ok && wl_cyc.err == sdiff_err_cycle()
        && !wl_self.ok && wl_self.err == sdiff_err_cycle();
    (d_zero.unchanged_count, d_real.sig_changed_count, d_real.body_changed_count, wl.cone_size, flags)
};
"#;

#[test]
fn r9_agent_api_semantic_diff_alpha_and_impact_worklist_4way_parity() -> TestRes {
    let src = read_zed_file("zed/tooling/agent_api/semantic_diff.zed")?;
    let full = format!("{src}\n\n{SDIFF_DRIVER}\n");
    assert_4way_and_elf_audit(
        "r9_agent_semantic_diff",
        &full,
        "tuple:(int:5,int:1,int:1,int:4,bool:true)",
    )
}

const COMPOSED_AGENT_DRIVER: &str = r#"
main() -> (int, int, int, bool, Utf8String) = {
    sc31 = evals_score_corpus(evals_build_31_corpus_run(28), 2);
    sc_js = evals_scorecard_json(sc31);
    // Negative evals controls: duplicate task ID & inconsistent (oracle without check).
    dup_sc = evals_score_corpus([
        EvalTaskOutcome(task_id: 1, parsed: true, checked: true, oracle_matched: true, repair_rounds: 0, converged: true),
        EvalTaskOutcome(task_id: 1, parsed: true, checked: true, oracle_matched: true, repair_rounds: 0, converged: true),
    ], 2);
    inc_sc = evals_score_corpus([
        EvalTaskOutcome(task_id: 2, parsed: true, checked: false, oracle_matched: true, repair_rounds: 0, converged: false),
    ], 2);
    s0 = mcp_server_new(0);
    s1 = mcp_handle_request(s0, 1, mcp_m_initialize(), 0, 0, 0);
    s2 = mcp_handle_request(s1.srv, 2, mcp_m_tools_call(), mcp_tool_evals_run(), 1, sc31.digest);
    pr = apply_verified_patch_rpc(
        64, 100, 100, true, agent_safety_to_rpc_tier(1), true,
        [EditSpan(start: 4, end_pos: 12, new_hash: 55)],
    );
    facade_ok = agent_api_self_check() > 0;
    flags = sc31.ok && sc31.total_tasks == 31 && sc31.oracle_pass == 31 && sc31.repair_converged == 31
        && sc31.pass_at_1_bps == 9032 && sc31.repair_conv_bps == 10000
        && !dup_sc.ok && dup_sc.err == evals_err_duplicate_task()
        && !inc_sc.ok && inc_sc.err == evals_err_inconsistent()
        && s1.ok && s2.ok && pr.ok && facade_ok;
    (sc31.total_tasks, sc31.pass_at_1_bps, sc31.repair_conv_bps, flags, sc_js)
};
"#;

#[test]
fn r9_agent_api_evals_31_corpus_and_composed_session_4way_parity() -> TestRes {
    let mut composed = String::new();
    for &rel in AGENT_MODULES {
        composed.push_str(&read_zed_file(rel)?);
        composed.push_str("\n\n");
    }
    composed.push_str(COMPOSED_AGENT_DRIVER);
    let unit = compile_checked_default("r9_agent_composed.zed", &composed)?;
    let rep = verify_differential_with_mode(
        "r9_agent_composed",
        &composed,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_canonical
            .starts_with("tuple:(int:31,int:9032,int:10000,bool:true,str:\"")
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_4way_and_elf_audit("r9_agent_composed_elf", &composed, &rep.aot_canonical)?;

    // Parse the emitted 31-program scorecard JSON directly in Rust & verify live JIT tables.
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
    let mut ctx = RtContext::default();
    let sym_safety = unit
        .interner
        .get("agent_diag_safety_name")
        .ok_or("missing agent_diag_safety_name")?;
    for (idx, variant) in RepairSafety::ALL.iter().enumerate() {
        let arg = OwnedWord::int(idx as i64);
        let out = jit.call_by_name_owned(sym_safety, &mut ctx, &[&arg])?;
        let got = format_word_surface(&ctx, out.as_ref(&ctx.heap)?, &unit.interner);
        ctx.heap.release(out)?;
        assert_eq!(got, format!("\"{}\"", variant.as_str()));
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    let sym_task = unit
        .interner
        .get("evals_corpus_task_name")
        .ok_or("missing evals_corpus_task_name")?;
    let mut seen_names = BTreeSet::new();
    for tid in 1..=31i64 {
        let arg = OwnedWord::int(tid);
        let out = jit.call_by_name_owned(sym_task, &mut ctx, &[&arg])?;
        let got = format_word_surface(&ctx, out.as_ref(&ctx.heap)?, &unit.interner);
        ctx.heap.release(out)?;
        assert!(got.len() > 4, "empty task name for id {tid}");
        assert!(
            seen_names.insert(got),
            "duplicate corpus task name at {tid}"
        );
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    assert_eq!(seen_names.len(), 31);
    let prefix = "tuple:(int:31,int:9032,int:10000,bool:true,str:\"";
    let inner = rep
        .aot_canonical
        .strip_prefix(prefix)
        .and_then(|s| s.strip_suffix("\")"))
        .ok_or("missing scorecard JSON in canonical output")?
        .replace("\\\"", "\"");
    validate_rfc8259_json(&inner)?;
    Ok(())
}
