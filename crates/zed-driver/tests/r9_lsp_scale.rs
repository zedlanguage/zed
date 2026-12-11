//! End-to-end verification suite for `R9-01a/lsp-scale`:
//! Full 16-module self-hosted LSP + Agent API + MCP protocol verification
//! (`zed/tooling/lsp_tests/{protocol_suite,agent_mcp_suite}.zed` and
//! `zed/tooling/lsp_tests.zed` composed cleanly on top of all 13 sealed `R9-01a`
//! modules under `zed/tooling/{lsp_core,lsp_handlers,agent_api}*`):
//!
//! 1. Parses `zed/tooling/lsp_tests/{protocol_suite,agent_mcp_suite}.zed` and
//!    `zed/tooling/lsp_tests.zed` (`0` errors, `<= 500` LOC each, idempotent
//!    `format_source`) and compiles all 16 `R9-01a` pure-Zed modules together
//!    with `0` errors and `0` symbol collisions;
//! 2. Proves full 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//!    Post-PE Residual JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols
//!    across defined and undefined ELF symbols, `0` host rpaths,
//!    `max_check_executions <= 1`) on:
//!    - Full LSP JSON-RPC 2.0 lifecycle (`initialize` + manifest pin, `didOpen`,
//!      unrelated-unit body edit early cutoff + single-atom hot patch,
//!      interface-changing dirty-cone propagation + monotonic `publishDiagnostics`,
//!      comment/alpha-only content-hash preservation, stale version refusal,
//!      hover/definition/semanticTokens/inlayHint/diag-diff, `didClose` eviction,
//!      `shutdown` + post-shutdown refusal);
//!    - End-to-end watch probes (`//> expr` purity & `promote_watch_to_test_row`),
//!      semantic query (`--type`, `--by-hash`, `--duplicates`), verified repair RPC,
//!      semantic diff + topological `--impact`, 31-program `zed-evals` scorecard,
//!      and `zedc mcp` stdio framing + JSON-RPC 2.0 session lifecycle;
//! 3. Validates every JSON envelope emitted across LSP, MCP, `DiagDoc`, Agent CLI
//!    status, and `zed-evals` live via `JitModule` through a strict zero-dependency
//!    RFC-8259 JSON parser while asserting `ctx.heap.live_objects() == 0`.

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
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, format_source_with_mode, format_word_surface, inspect_elf64,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

const PROTOCOL_SUITE_MODULES: &[&str] = &[
    "zed/tooling/lsp_core/dag.zed",
    "zed/tooling/lsp_core/unit_image.zed",
    "zed/tooling/lsp_core.zed",
    "zed/tooling/lsp_handlers/hover_inlay.zed",
    "zed/tooling/lsp_handlers/tokens_nav.zed",
    "zed/tooling/lsp_handlers/semantic_query.zed",
    "zed/tooling/lsp_tests/protocol_suite.zed",
];

const AGENT_MCP_SUITE_MODULES: &[&str] = &[
    "zed/tooling/lsp_handlers/watch_probes.zed",
    "zed/tooling/lsp_handlers/semantic_query.zed",
    "zed/tooling/agent_api/repair_rpc.zed",
    "zed/tooling/agent_api/mcp_stdio.zed",
    "zed/tooling/agent_api/semantic_diff.zed",
    "zed/tooling/agent_api/evals_harness.zed",
    "zed/tooling/agent_api.zed",
    "zed/tooling/lsp_tests/agent_mcp_suite.zed",
];

const ALL_R9_01A_MODULES: &[&str] = &[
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
];

const NEW_LSP_TEST_MODULES: &[&str] = &[
    "zed/tooling/lsp_tests/protocol_suite.zed",
    "zed/tooling/lsp_tests/agent_mcp_suite.zed",
    "zed/tooling/lsp_tests.zed",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_lsp_scale_{tag_name}_{}_{}",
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
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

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
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] linked ELF {} >= {}",
        linked.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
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
        "[r9_lsp_scale] {tag}: 4-way + ELF audit PASS canonical={} aot_bytes={}",
        rep.aot_canonical, linked.size_bytes
    );
    Ok(())
}

#[test]
fn r9_lsp_scale_all_16_modules_parse_format_and_check_cleanly() -> TestRes {
    for (idx, &rel) in NEW_LSP_TEST_MODULES.iter().enumerate() {
        let src = read_zed_file(rel)?;
        assert!(!src.is_empty(), "empty module `{rel}`");
        let loc = src.lines().count();
        assert!(loc <= 500, "`{rel}` has {loc} LOC (> 500 limit)");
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
    }

    let full = format!(
        "{}\nmain() -> int = 0;\n",
        assemble_modules(ALL_R9_01A_MODULES)?
    );
    let unit = compile_checked_default("r9_01a_all_16_modules", &full)?;
    assert!(unit.residual().is_some());
    Ok(())
}

#[test]
fn r9_lsp_scale_protocol_lifecycle_and_dirty_cone_4way_parity() -> TestRes {
    let full = format!(
        "{}\nmain() -> (bool, int, int, int, int) = lspt_verify_lsp_lifecycle_and_dirty_cone();\n",
        assemble_modules(PROTOCOL_SUITE_MODULES)?
    );
    assert_4way_and_elf_audit(
        "r9_lsp_protocol_dirty_cone",
        &full,
        "tuple:(bool:true,int:1,int:4,int:1,int:16)",
    )
}

#[test]
fn r9_lsp_scale_features_and_alpha_noop_4way_parity() -> TestRes {
    let full = format!(
        "{}\nmain() -> (bool, int, int, int) = lspt_verify_lsp_features_and_alpha_noop();\n",
        assemble_modules(PROTOCOL_SUITE_MODULES)?
    );
    assert_4way_and_elf_audit(
        "r9_lsp_features_alpha_noop",
        &full,
        "tuple:(bool:true,int:29,int:3,int:16)",
    )
}

#[test]
fn r9_lsp_scale_watch_query_and_mcp_lifecycle_4way_parity() -> TestRes {
    let full = format!(
        "{}\nmain() -> (bool, int, int, int, int) = lspt_verify_watch_query_and_mcp_lifecycle();\n",
        assemble_modules(AGENT_MCP_SUITE_MODULES)?
    );
    assert_4way_and_elf_audit(
        "r9_lsp_watch_query_mcp",
        &full,
        "tuple:(bool:true,int:42,int:4,int:31,int:3)",
    )
}

#[test]
fn r9_lsp_scale_rfc8259_json_envelopes_live_jit_verified() -> TestRes {
    let full = format!(
        "{}\nmain() -> int = 0;\n",
        assemble_modules(ALL_R9_01A_MODULES)?
    );
    let unit = compile_checked_default("r9_lsp_json_envelopes", &full)?;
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
    let sym_emit = unit
        .interner
        .get("lspt_emit_json_envelope")
        .ok_or("missing lspt_emit_json_envelope")?;
    let expected_substrings: &[(i64, &[&str])] = &[
        (
            0,
            &["\"jsonrpc\":\"2.0\"", "\"published\":2", "\"patched\":1"],
        ),
        (1, &["\"jsonrpc\":\"2.0\"", "\"code\":-32011"]),
        (2, &["\"protocolVersion\":\"2025-06-18\"", "\"zedc-mcp\""]),
        (3, &["\"tools\":", "\"zed_check\"", "\"zed_evals_run\""]),
        (4, &["\"tool\":\"zed_repair_apply\"", "\"digest\":777"]),
        (
            5,
            &[
                "\"E_DIV_BY_ZERO\"",
                "\"active_constraints\":",
                "\"repairs\":",
            ],
        ),
        (
            6,
            &[
                "\"schema_version\":1",
                "\"command\":\"mcp\"",
                "\"items\":31",
            ],
        ),
        (
            7,
            &[
                "\"corpus_size\":31",
                "\"total_tasks\":31",
                "\"pass_at_1_bps\":9032",
            ],
        ),
    ];
    let mut ctx = RtContext::default();
    for &(kind, needles) in expected_substrings {
        let arg = OwnedWord::int(kind);
        let out = jit.call_by_name_owned(sym_emit, &mut ctx, &[&arg])?;
        let surf = format_word_surface(&ctx, out.as_ref(&ctx.heap)?, &unit.interner);
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak at envelope {kind}");
        let raw_json = unescape_surface_string(&surf)?;
        validate_rfc8259_json(&raw_json)
            .map_err(|e| format!("invalid RFC-8259 JSON for envelope {kind}: {e}: {raw_json}"))?;
        for &needle in needles {
            assert!(
                raw_json.contains(needle),
                "envelope {kind} missing `{needle}` in `{raw_json}`"
            );
        }
    }
    assert!(validate_rfc8259_json("{\"a\":}").is_err());
    assert!(validate_rfc8259_json("{\"a\":1} trailing").is_err());
    Ok(())
}
