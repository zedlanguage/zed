//! End-to-end verification suite for `R9-01b/live-debug`:
//! `timeline.zed`, `replay_edit.zed`, `provenance.zed`, `nan_origin.zed`, `live_debug.zed`.
//! Verifies parse/format/check, 4-way differential parity (`< 1 MB` stripped AOT ELFs, `0`
//! compiler symbols, `0` host rpaths, `live_objects() == 0`), `ZEDRLOG1` Rust `ReplayLog`
//! decode interop, BLAKE3-256 parity, IEEE-754 bit parity, and strict RFC-8259 JSON output.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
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
use zed_driver::port_replay::{ContinueTier, classify_continue_tier};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source, format_source, format_word_surface, inspect_elf64, verify_differential,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_kernel::{OriginKind, Value as KernelValue};
use zed_rt::{OwnedWord, ReplayEvent, ReplayFormatVersion, ReplayLog, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const LIVE_DEBUG_MODULES: &[&str] = &[
    "zed/tooling/live_debug/timeline.zed",
    "zed/tooling/live_debug/replay_edit.zed",
    "zed/tooling/live_debug/provenance.zed",
    "zed/tooling/live_debug/nan_origin.zed",
    "zed/tooling/live_debug.zed",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_live_debug_{tag_name}_{}_{}",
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

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn compile_checked(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "zed-check errors in `{name}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn run_jit_surface(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked(name, src)?;
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let mut ctx = RtContext::default();
    let owned: OwnedWord = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let surface = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
    let _ = ctx.heap.release(owned);
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "JIT `{name}` leaked RtHeap objects"
    );
    Ok(surface)
}

fn unquote_zed_string(surface: &str) -> Result<String, Box<dyn Error>> {
    let bytes = surface.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'"' || bytes[bytes.len() - 1] != b'"' {
        return Err(format!("expected quoted Zed string, got: {surface}").into());
    }
    let mut out = String::new();
    let mut i = 1;
    while i + 1 < bytes.len() {
        if bytes[i] == b'\\' && i + 2 < bytes.len() {
            i += 1;
            match bytes[i] {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                other => out.push(char::from(other)),
            }
        } else {
            out.push(char::from(bytes[i]));
        }
        i += 1;
    }
    Ok(out)
}

// --- Zero-Dependency Strict RFC-8259 JSON Validator ---

#[derive(Debug, Clone, PartialEq)]
enum JVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

struct JsonParser<'a> {
    bs: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bs.len() && matches!(self.bs[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.bs.get(self.pos) != Some(&b'"') {
            return Err(format!("expected `\"` at {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bs.len() {
            let b = self.bs[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err(format!("unescaped control byte 0x{b:02x} at {}", self.pos));
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bs.get(self.pos).ok_or("truncated escape")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hex = self
                            .bs
                            .get(self.pos..self.pos + 4)
                            .ok_or("truncated \\uXXXX")?;
                        let s = std::str::from_utf8(hex).map_err(|_| "bad utf8 in \\u")?;
                        let cp = u32::from_str_radix(s, 16).map_err(|_| "bad hex in \\u")?;
                        self.pos += 4;
                        let ch = char::from_u32(cp).ok_or("invalid scalar in \\u")?;
                        out.push(ch);
                    }
                    other => return Err(format!("invalid escape `\\{}`", char::from(other))),
                }
            } else {
                out.push(char::from(b));
                self.pos += 1;
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_int(&mut self) -> Result<i64, String> {
        let start = self.pos;
        if self.bs.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let d_start = self.pos;
        while self.pos < self.bs.len() && self.bs[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos == d_start {
            return Err(format!("expected number at {start}"));
        }
        if self.pos - d_start > 1 && self.bs[d_start] == b'0' {
            return Err(format!("leading zero at {start}"));
        }
        let s = std::str::from_utf8(&self.bs[start..self.pos]).map_err(|_| "utf8 num")?;
        s.parse::<i64>().map_err(|e| format!("bad int `{s}`: {e}"))
    }

    fn parse_val(&mut self, depth: usize) -> Result<JVal, String> {
        if depth > 64 {
            return Err("JSON nesting depth exceeded".to_owned());
        }
        self.skip_ws();
        let b = *self.bs.get(self.pos).ok_or("unexpected EOF")?;
        match b {
            b'"' => Ok(JVal::Str(self.parse_str()?)),
            b'{' => self.parse_obj(depth + 1),
            b'[' => self.parse_arr(depth + 1),
            b't' if self.bs[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(JVal::Bool(true))
            }
            b'f' if self.bs[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(JVal::Bool(false))
            }
            b'n' if self.bs[self.pos..].starts_with(b"null") => {
                self.pos += 4;
                Ok(JVal::Null)
            }
            b'-' | b'0'..=b'9' => Ok(JVal::Int(self.parse_int()?)),
            other => Err(format!(
                "unexpected `{}` at {}",
                char::from(other),
                self.pos
            )),
        }
    }

    fn parse_arr(&mut self, depth: usize) -> Result<JVal, String> {
        self.pos += 1;
        self.skip_ws();
        let mut items = Vec::new();
        if self.bs.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Ok(JVal::Arr(items));
        }
        loop {
            items.push(self.parse_val(depth)?);
            self.skip_ws();
            match self.bs.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b']') => {
                    self.pos += 1;
                    return Ok(JVal::Arr(items));
                }
                _ => return Err(format!("expected `,` or `]` at {}", self.pos)),
            }
        }
    }

    fn parse_obj(&mut self, depth: usize) -> Result<JVal, String> {
        self.pos += 1;
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.bs.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(JVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            if self.bs.get(self.pos) != Some(&b':') {
                return Err(format!("expected `:` at {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_val(depth)?;
            let _ = map.insert(key, val);
            self.skip_ws();
            match self.bs.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    return Ok(JVal::Obj(map));
                }
                _ => return Err(format!("expected `,` or `}}` at {}", self.pos)),
            }
        }
    }
}

fn assert_jstr(obj: &BTreeMap<String, JVal>, key: &str, want: &str) {
    assert_eq!(obj.get(key), Some(&JVal::Str(want.to_owned())));
}

fn parse_rfc8259(input: &str) -> Result<JVal, Box<dyn Error>> {
    let mut p = JsonParser {
        bs: input.as_bytes(),
        pos: 0,
    };
    let val = p
        .parse_val(0)
        .map_err(|e| format!("RFC-8259 error ({e}) on: {input}"))?;
    p.skip_ws();
    if p.pos != p.bs.len() {
        return Err(format!("trailing JSON bytes at {} in: {input}", p.pos).into());
    }
    Ok(val)
}

fn assert_4way_and_elf_audit(tag: &str, full_src: &str, expected: &str) -> TestRes {
    let unit = compile_checked(&format!("{tag}.zed"), full_src)?;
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
        "[r9_live_debug] {tag}: 4-way + ELF audit PASS canonical={} aot_bytes={}",
        rep.aot_canonical, linked.size_bytes
    );
    Ok(())
}

// --- Test 1: Parse, Idempotent Format, and Type-Check All 5 Modules ---

#[test]
fn live_debug_all_5_modules_parse_format_and_check_cleanly() -> TestRes {
    let mut composed = String::new();
    for (idx, &rel) in LIVE_DEBUG_MODULES.iter().enumerate() {
        let src = read_zed_file(rel)?;
        assert!(!src.is_empty(), "empty module {rel}");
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
        let _ = compile_checked(rel, &format!("{src}\n\nmain() -> int = 0;\n"))?;
        composed.push_str(&src);
        composed.push_str("\n\n");
    }
    composed.push_str("main() -> int = live_debug_facade_self_check();\n");
    let _ = compile_checked("r9_live_debug_composed.zed", &composed)?;
    Ok(())
}

// --- Test 2: Timeline ZEDRLOG1 Rust Interop, BLAKE3-256 Parity, and O(1) Seek ---

const TIMELINE_PARITY_MAIN: &str = r#"
main() -> (bool, int, int, int, int, int, int, int, int) = {
    local empty_b: [int] = [];
    local evs = [
        TlPortEvent(tag: tl_tag_stdin(), path: empty_b, has_payload: true, payload: [104, 105], wall_ns: 0, mono_ns: 0),
        TlPortEvent(tag: tl_tag_stdin(), path: empty_b, has_payload: false, payload: empty_b, wall_ns: 0, mono_ns: 0),
        TlPortEvent(tag: tl_tag_file_read(), path: [97, 46, 116, 120, 116], has_payload: true, payload: [49, 50], wall_ns: 0, mono_ns: 0),
        TlPortEvent(tag: tl_tag_clock(), path: empty_b, has_payload: false, payload: empty_b, wall_ns: 1700000000, mono_ns: 42000),
        TlPortEvent(tag: tl_tag_stdout(), path: empty_b, has_payload: true, payload: [111, 107], wall_ns: 0, mono_ns: 0),
        TlPortEvent(tag: tl_tag_file_write(), path: [98, 46, 108, 111, 103], has_payload: true, payload: [65], wall_ns: 0, mono_ns: 0),
    ];
    local wire = tl_encode_zedrlog1(evs);
    local dec = tl_decode_zedrlog1(wire);
    // Negative controls: bad magic, truncated, unknown tag, trailing byte.
    local bad_magic = tl_decode_zedrlog1(tl_set(wire, 7, 57));
    local trunc_log = tl_decode_zedrlog1([90, 69, 68, 82, 76, 79, 71, 49, 1, 0, 0, 0, 0, 0, 0, 0]);
    local bad_tag = tl_decode_zedrlog1([90, 69, 68, 82, 76, 79, 71, 49, 1, 0, 0, 0, 0, 0, 0, 0, 99]);
    local trailing = tl_decode_zedrlog1(wire.push(0));
    local tl = tl_build_fixture_timeline(12);
    local tl_oob_cur = TlTimeline(
        tick_count: tl.tick_count, cursor: 12, log_digest_lo: tl.log_digest_lo, log_digest_hi: tl.log_digest_hi,
        port_inputs: tl.port_inputs, cp_unit_hash: tl.cp_unit_hash, cp_port_idx: tl.cp_port_idx,
        cp_state: tl.cp_state, cp_output: tl.cp_output, cp_digest_lo: tl.cp_digest_lo, cp_digest_hi: tl.cp_digest_hi,
    );
    local seek_ok = tl_seek_checkpoint_o1(tl, 5);
    local seek_oob = tl_seek_checkpoint_o1(tl, 12);
    local div_port = tl_verify_port_match(10, 11);
    (
        dec.ok && dec.events.len == 6 && seek_ok > 0 && tl_step_back_tick(tl) == 10 && tl_step_back_tick(tl_oob_cur) == -1,
        dec.events.len,
        bad_magic.err,
        trunc_log.err,
        bad_tag.err,
        trailing.err,
        seek_oob,
        div_port,
        tl_step_forward_tick(tl),
    )
};
"#;

fn verify_zedrlog1_rust_decode(tl_src: &str) -> TestRes {
    let wire_driver = format!(
        "{tl_src}\n\nmain() -> [int] = {{\n\
         local e: [int] = [];\n\
         tl_encode_zedrlog1([\n\
           TlPortEvent(tag: tl_tag_stdin(), path: e, has_payload: true, payload: [104, 105], wall_ns: 0, mono_ns: 0),\n\
           TlPortEvent(tag: tl_tag_file_read(), path: [102, 46, 116], has_payload: false, payload: e, wall_ns: 0, mono_ns: 0),\n\
           TlPortEvent(tag: tl_tag_clock(), path: e, has_payload: false, payload: e, wall_ns: 1000, mono_ns: 2000),\n\
           TlPortEvent(tag: tl_tag_stdout(), path: e, has_payload: true, payload: [111, 107], wall_ns: 0, mono_ns: 0),\n\
           TlPortEvent(tag: tl_tag_stderr(), path: e, has_payload: true, payload: [101], wall_ns: 0, mono_ns: 0),\n\
           TlPortEvent(tag: tl_tag_file_write(), path: [111, 46, 98], has_payload: true, payload: [65, 66], wall_ns: 0, mono_ns: 0),\n\
         ])\n}};\n"
    );
    let wire_surface = run_jit_surface("zedrlog1_wire", &wire_driver)?;
    let trimmed = wire_surface
        .trim()
        .trim_start_matches('[')
        .trim_end_matches(']');
    let mut raw_bytes = Vec::new();
    for tok in trimmed.split(',') {
        raw_bytes.push(tok.trim().parse::<u8>()?);
    }
    let (decoded_log, ver) = ReplayLog::decode_with_version(&raw_bytes)?;
    assert_eq!(ver, ReplayFormatVersion::V1);
    assert_eq!(decoded_log.len(), 6);
    assert!(
        matches!(
            &decoded_log.events()[0],
            ReplayEvent::StdinRead { line: Some(s) } if s == "hi"
        ) && matches!(
            &decoded_log.events()[1],
            ReplayEvent::FileRead { path, content: None } if path == "f.t"
        ) && matches!(
            &decoded_log.events()[2],
            ReplayEvent::ClockNow(c) if c.wall_ns == 1000 && c.monotonic_ns == 2000
        ) && matches!(
            &decoded_log.events()[5],
            ReplayEvent::FileWrite { path, bytes } if path == "o.b" && bytes == b"AB"
        )
    );
    Ok(())
}

fn verify_blake3_rust_parity(tl_src: &str) -> TestRes {
    let mut expected_snap = Hasher::with_domain("zed.live_debug.snap.v1");
    expected_snap.write_u64(7);
    expected_snap.write_u64(4099);
    expected_snap.write_u64(12345);
    expected_snap.write_u64(67890);
    expected_snap.write_u64(42);
    let expected_snap_hex = expected_snap.finish().to_hex();
    let snap_driver = format!(
        "{tl_src}\n\nmain() -> Utf8String = tl_blake3_hex(tl_snapshot_blake3(7, 4099, 12345, 67890, 42));\n"
    );
    assert_eq!(
        unquote_zed_string(&run_jit_surface("b3_snap", &snap_driver)?)?,
        expected_snap_hex
    );

    let payload_str: String = (0..2500)
        .map(|i| char::from(b'a' + (i % 26) as u8))
        .collect();
    let expected_multi_hex = Hasher::with_domain(&payload_str).finish().to_hex();
    let multi_driver = format!(
        "{tl_src}\n\nmain() -> Utf8String = {{\n\
         local hdr = tl_push_u64_le([0], 2500);\n\
         local full = loop {{\n\
           initial i = 0; initial out = hdr; while i < 2500;\n\
           out' = out.push(97 + (i mod 26)); i' = i + 1;\n\
         }}.out;\n\
         tl_blake3_hex(tl_blake3_words(full))\n}};\n"
    );
    assert_eq!(
        unquote_zed_string(&run_jit_surface("b3_multi", &multi_driver)?)?,
        expected_multi_hex
    );
    Ok(())
}

#[test]
fn live_debug_timeline_zedrlog1_blake3_and_rust_interop() -> TestRes {
    let tl_src = read_zed_file("zed/tooling/live_debug/timeline.zed")?;
    assert_4way_and_elf_audit(
        "r9_live_debug_timeline",
        &format!("{tl_src}\n\n{TIMELINE_PARITY_MAIN}\n"),
        "tuple:(bool:true,int:6,int:-2,int:-2,int:-2,int:-2,int:-1,int:-3,int:-1)",
    )?;
    verify_zedrlog1_rust_decode(&tl_src)?;
    verify_blake3_rust_parity(&tl_src)
}

// --- Test 3: Time-Travel Replay/Continue Edit Reuse & Bit-Exact Fresh Parity ---

const REPLAY_PARITY_MAIN: &str = r#"
main() -> (bool, bool, bool, int, int, int, int, int) = {
    local g = re_default_pipeline_graph();
    local ports = loop {
        initial t = 0; initial out: [int] = []; while t < 24;
        out' = out.push((t * 31 + 17) mod 199); t' = t + 1;
    }.out;
    local base = re_run_fresh(g, ports, 9);

    // 1. Midpoint live code edit at tick 12 on unit 2 -> bit-exact parity with fresh execution.
    local req_mid = ReEditRequest(
        edit_tick: 12, edit_unit: 2, new_op: re_op_affine(),
        new_a: 7, new_b: 29, new_unit_hash: 8802, edit_is_deterministic: true,
    );
    local rep_mid = re_replay_continue(g, base, ports, req_mid);
    local fresh_mid = re_run_fresh_with_edit(g, ports, 9, req_mid);
    local mid_exact = rep_mid.ok && re_sessions_equal(rep_mid.session, fresh_mid)
        && rep_mid.reused_checkpoints == 12
        && rep_mid.reused_unit_evals > 0
        && rep_mid.recomputed_unit_evals < 24 * 6;

    // 2. Adapton early-cutoff edit on clamped unit 1 (saturates at ceiling 50 -> identical outputs!).
    local req_cut = ReEditRequest(
        edit_tick: 8, edit_unit: 1, new_op: re_op_clamp(),
        new_a: 200, new_b: 50, new_unit_hash: 8801, edit_is_deterministic: true,
    );
    local g_sat = ReUnitGraph(
        unit_count: g.unit_count, carry_unit: g.carry_unit,
        succ_off: g.succ_off, succ_dst: g.succ_dst, pred_off: g.pred_off, pred_src: g.pred_src,
        op_kind: g.op_kind, param_a: [2, 100, 3, 11, 1, 2], param_b: g.param_b,
        unit_hash: g.unit_hash, deterministic: g.deterministic,
    );
    local base_sat = re_run_fresh(g_sat, ports, 9);
    local rep_cut = re_replay_continue(g_sat, base_sat, ports, req_cut);
    local fresh_cut = re_run_fresh_with_edit(g_sat, ports, 9, req_cut);
    local cut_exact = rep_cut.ok && re_sessions_equal(rep_cut.session, fresh_cut)
        && rep_cut.early_cutoffs >= 16 && rep_cut.recomputed_unit_evals == 16;

    // 3. Unrelated-branch edit on unit 3 (dirty_cone = {3, 4, 5}, size 3 of 6) at tick 0.
    local req_u3 = ReEditRequest(
        edit_tick: 0, edit_unit: 3, new_op: re_op_fold(),
        new_a: 19, new_b: 23, new_unit_hash: 8803, edit_is_deterministic: true,
    );
    local rep_u3 = re_replay_continue(g, base, ports, req_u3);
    local fresh_u3 = re_run_fresh_with_edit(g, ports, 9, req_u3);
    local u3_exact = rep_u3.ok && re_sessions_equal(rep_u3.session, fresh_u3)
        && rep_u3.dirty_cone_size == 3 && rep_u3.reused_unit_evals >= 72;

    // 4. Fail-closed controls: invalidTick, corruptReplayLog, divergentPortReplay, nonDeterministicEdit, cyclicDag.
    local err_tick = re_replay_continue(g, base, ports, ReEditRequest(
        edit_tick: 24, edit_unit: 2, new_op: 0, new_a: 1, new_b: 1, new_unit_hash: 9, edit_is_deterministic: true,
    )).err;
    local bad_sess = ReSession(
        ok: base.ok, err: base.err, tick_count: base.tick_count, unit_count: base.unit_count,
        init_carry: base.init_carry, log_checksum: base.log_checksum + 1,
        port_inputs: base.port_inputs, tick_carry: base.tick_carry, tick_out: base.tick_out,
        tick_digest: base.tick_digest, unit_memo: base.unit_memo,
    );
    local err_corrupt = re_replay_continue(g, bad_sess, ports, req_mid).err;
    local err_div_suffix = re_replay_continue(g, base, re_set(ports, 15, 99999), req_mid).err;
    local err_div_prefix = re_replay_continue(g, base, re_set(ports, 0, 99999), req_mid).err;
    local err_div = if err_div_suffix == -3 && err_div_prefix == -3 { -3 } else { 0 };
    local err_nondet = re_replay_continue(g, base, ports, ReEditRequest(
        edit_tick: 12, edit_unit: 2, new_op: 0, new_a: 1, new_b: 1, new_unit_hash: 9, edit_is_deterministic: false,
    )).err;
    local cyc_g = ReUnitGraph(unit_count: 2, carry_unit: 1, succ_off: [0, 1, 2], succ_dst: [1, 0], pred_off: [0, 1, 2], pred_src: [1, 0], op_kind: [0, 0], param_a: [1, 1], param_b: [0, 0], unit_hash: [1, 2], deterministic: [1, 1]);
    local asym_g = ReUnitGraph(unit_count: 3, carry_unit: 2, succ_off: [0, 2, 2, 2], succ_dst: [1, 2], pred_off: [0, 0, 2, 2], pred_src: [0, 0], op_kind: [0, 0, 0], param_a: [1, 1, 1], param_b: [0, 0, 0], unit_hash: [1, 2, 3], deterministic: [1, 1, 1]);
    local dup_succ_g = ReUnitGraph(unit_count: 3, carry_unit: 2, succ_off: [0, 2, 2, 2], succ_dst: [1, 1], pred_off: [0, 0, 2, 2], pred_src: [0, 0], op_kind: [0, 0, 0], param_a: [1, 1, 1], param_b: [0, 0, 0], unit_hash: [1, 2, 3], deterministic: [1, 1, 1]);
    local bad_op_g = ReUnitGraph(unit_count: 1, carry_unit: 0, succ_off: [0, 0], succ_dst: [], pred_off: [0, 0], pred_src: [], op_kind: [99], param_a: [1], param_b: [0], unit_hash: [1], deterministic: [1]);
    local bad_req_op = re_replay_continue(g, base, ports, ReEditRequest(edit_tick: 12, edit_unit: 2, new_op: 99, new_a: 1, new_b: 1, new_unit_hash: 9, edit_is_deterministic: true)).err;
    local extra_memo = ReSession(ok: base.ok, err: base.err, tick_count: base.tick_count, unit_count: base.unit_count, init_carry: base.init_carry, log_checksum: base.log_checksum, port_inputs: base.port_inputs, tick_carry: base.tick_carry, tick_out: base.tick_out, tick_digest: base.tick_digest, unit_memo: base.unit_memo.push(0));
    local err_cyc = if re_validate_graph(cyc_g) == -5 && re_validate_graph(asym_g) == -5 && re_validate_graph(dup_succ_g) == -5 && re_validate_graph(bad_op_g) == -5 && bad_req_op == -1 && !re_sessions_equal(base, extra_memo) { -5 } else { 0 };
    (mid_exact, cut_exact, u3_exact, err_tick, err_corrupt, err_div, err_nondet, err_cyc)
};
"#;

#[test]
fn live_debug_replay_continue_edit_reuse_and_fresh_parity() -> TestRes {
    let re_src = read_zed_file("zed/tooling/live_debug/replay_edit.zed")?;
    assert_4way_and_elf_audit(
        "r9_live_debug_replay_edit",
        &format!("{re_src}\n\n{REPLAY_PARITY_MAIN}\n"),
        "tuple:(bool:true,bool:true,bool:true,int:-1,int:-2,int:-3,int:-4,int:-5)",
    )
}

// --- Test 4: KeyPath Provenance Inspector, OriginKind Parity, and Strict RFC-8259 JSON ---

const PROV_PARITY_MAIN: &str = r#"
main() -> (bool, int, int, int, int, int) = {
    local hex_b = [97, 49, 98, 50, 99, 51, 100, 52, 101, 53, 102, 54];
    local empty_b: [int] = [];
    local n0 = ProvNode(id: 0, static_hex_bytes: hex_b, origin_kind: 1, span_line: 10, span_col: 2, witness_id: 101, value_bytes: [114, 111, 119, 48],
        steps: [ProvStep(kind: ks_key(), int_arg: 0, aux_arg: 0, label_bytes: [117, 115, 101, 114]), ProvStep(kind: ks_rank(), int_arg: 0, aux_arg: 0, label_bytes: empty_b)]);
    local n1 = ProvNode(id: 1, static_hex_bytes: hex_b, origin_kind: 1, span_line: 11, span_col: 2, witness_id: 102, value_bytes: [114, 111, 119, 49],
        steps: [ProvStep(kind: ks_gen(), int_arg: 3, aux_arg: 0, label_bytes: empty_b), ProvStep(kind: ks_wave(), int_arg: 2, aux_arg: 1, label_bytes: empty_b)]);
    local n2 = ProvNode(id: 2, static_hex_bytes: hex_b, origin_kind: 3, span_line: 18, span_col: 4, witness_id: 201, value_bytes: [103, 114, 112],
        steps: [ProvStep(kind: ks_field(), int_arg: 0, aux_arg: 0, label_bytes: [115, 117, 109]), ProvStep(kind: ks_site_rank(), int_arg: 4, aux_arg: 0, label_bytes: empty_b)]);
    local n3 = ProvNode(id: 3, static_hex_bytes: hex_b, origin_kind: 6, span_line: 25, span_col: 8, witness_id: 301, value_bytes: [52, 50],
        steps: [ProvStep(kind: ks_seq_key(), int_arg: 9, aux_arg: 0, label_bytes: empty_b)]);
    // Diamond: 3 -> (2, 1), 2 -> (0, 1).
    local g = ProvGraph(
        nodes: [n0, n1, n2, n3],
        parent_off: [0, 0, 0, 2, 4],
        parent_src: [0, 1, 2, 1],
        parent_kind: [1, 2, 3, 4],
        parent_witness: [201, 202, 301, 302],
    );
    local tr = prov_trace_backward(g, 3);
    // Cycle negative control: 1 -> 0, 0 -> 1.
    local cyc = ProvGraph(nodes: [n0, n1], parent_off: [0, 1, 2], parent_src: [1, 0], parent_kind: [0, 0], parent_witness: [1, 2]);
    local tr_cyc = prov_trace_backward(cyc, 1);
    // Self-loop negative control: 0 -> 0.
    local sloop = ProvGraph(nodes: [n0], parent_off: [0, 1], parent_src: [0], parent_kind: [0], parent_witness: [1]);
    local tr_self = prov_trace_backward(sloop, 0);
    local tr_oob = prov_trace_backward(g, 9);
    (
        tr.ok && tr.acyclic && tr.ordered_nodes.len == 4 && tr.source_ids.len == 2
            && !tr_cyc.ok && !tr_cyc.acyclic && !tr_self.ok,
        tr.edge_dst.len,
        tr_cyc.err,
        tr_self.err,
        tr_oob.err,
        len(prov_trace_to_json(g, tr)),
    )
};
"#;

fn verify_prov_json_escaping(prov_src: &str) -> TestRes {
    let json_driver = format!(
        "{prov_src}\n\nmain() -> Utf8String = {{\n\
         local hex_b = [97, 49, 98, 50, 99, 51, 100, 52, 101, 53, 102, 54];\n\
         local empty_b: [int] = [];\n\
         local tricky = [97, 34, 98, 92, 99, 10, 9, 13, 0, 8, 12, 31];\n\
         local n0 = ProvNode(id: 0, static_hex_bytes: hex_b, origin_kind: 1, span_line: 10, span_col: 2, witness_id: 101, value_bytes: tricky,\n\
           steps: [ProvStep(kind: ks_field(), int_arg: 0, aux_arg: 0, label_bytes: [105, 110]), ProvStep(kind: ks_rank(), int_arg: 0, aux_arg: 0, label_bytes: empty_b)]);\n\
         local n1 = ProvNode(id: 1, static_hex_bytes: hex_b, origin_kind: 6, span_line: 22, span_col: 6, witness_id: 202, value_bytes: [52, 50],\n\
           steps: [ProvStep(kind: ks_wave(), int_arg: 1, aux_arg: 2, label_bytes: empty_b)]);\n\
         local g = ProvGraph(nodes: [n0, n1], parent_off: [0, 0, 1], parent_src: [0], parent_kind: [1], parent_witness: [202]);\n\
         prov_trace_to_json(g, prov_trace_backward(g, 1))\n}};\n"
    );
    let raw_json = unquote_zed_string(&run_jit_surface("prov_json", &json_driver)?)?;
    let JVal::Obj(root) = parse_rfc8259(&raw_json)? else {
        return Err("expected JSON object".into());
    };
    assert_jstr(&root, "schema", "zed.provenance.v1");
    assert_eq!(root.get("ok"), Some(&JVal::Bool(true)));
    assert_eq!(root.get("acyclic"), Some(&JVal::Bool(true)));
    assert_jstr(&root, "target_fact_addr", "a1b2c3d4e5f6@[wave(1,2)]");
    let Some(JVal::Arr(nodes)) = root.get("nodes") else {
        return Err("expected nodes array".into());
    };
    assert_eq!(nodes.len(), 2);
    let JVal::Obj(n0_obj) = &nodes[0] else {
        return Err("expected node[0] object".into());
    };
    assert_jstr(
        n0_obj,
        "value",
        "a\"b\\c\n\t\r\u{0000}\u{0008}\u{000c}\u{001f}",
    );
    Ok(())
}

#[test]
fn live_debug_keypath_provenance_and_rfc8259_json() -> TestRes {
    let prov_src = read_zed_file("zed/tooling/live_debug/provenance.zed")?;
    let expected_len_surf =
        run_jit_surface("prov_probe", &format!("{prov_src}\n\n{PROV_PARITY_MAIN}\n"))?;
    let len_str = expected_len_surf
        .strip_prefix("(true, 4, -4, -4, -1, ")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| format!("unexpected provenance parity tuple: {expected_len_surf}"))?;
    let json_len: i64 = len_str.trim().parse()?;
    assert!(
        json_len > 300,
        "unexpectedly short provenance JSON: {json_len}"
    );
    let expected_canon = format!("tuple:(bool:true,int:4,int:-4,int:-4,int:-1,int:{json_len})");
    assert_4way_and_elf_audit(
        "r9_live_debug_provenance",
        &format!("{prov_src}\n\n{PROV_PARITY_MAIN}\n"),
        &expected_canon,
    )?;

    let expected_origins = [
        OriginKind::Root,
        OriginKind::FamEntry,
        OriginKind::MapEntry,
        OriginKind::ReindexEntry,
        OriginKind::DiscardEntry,
        OriginKind::GenFrame,
        OriginKind::FoldResult,
        OriginKind::FixEntry,
        OriginKind::FailureAtom,
    ];
    let origin_driver = format!(
        "{prov_src}\n\nmain() -> Utf8String = prov_origin_label(0) ++ \",\" ++ prov_origin_label(1) ++ \",\" ++ prov_origin_label(2) ++ \",\" ++ prov_origin_label(3) ++ \",\" ++ prov_origin_label(4) ++ \",\" ++ prov_origin_label(5) ++ \",\" ++ prov_origin_label(6) ++ \",\" ++ prov_origin_label(7) ++ \",\" ++ prov_origin_label(8);\n"
    );
    let actual_origins = unquote_zed_string(&run_jit_surface("origin_labels", &origin_driver)?)?;
    let expected_csv = expected_origins
        .iter()
        .map(|k| k.label())
        .collect::<Vec<_>>()
        .join(",");
    assert_eq!(actual_origins, expected_csv);

    verify_prov_json_escaping(&prov_src)?;
    let kv = KernelValue::Int(zed_num::Int::from(42));
    assert!(!kv.is_atom());
    Ok(())
}

// --- Test 5: --debug-nan-origin Exact Bit Parity, First-Origin Attribution & Composed ELF ---

const NAN_ORIGIN_PARITY_MAIN: &str = r#"
main() -> (bool, bool, bool, bool, bool, int, int, int, int, int) = {
    // Scenario A: 0.0 / 0.0 at stage 1 -> downstream propagation at stage 2.
    local st_a = [
        NanStage(stage_id: 0, op_kind: nan_op_add(), span_line: 10, span_col: 4, reg_a: 0, reg_b: 2, reg_c: 0, stage_label_bytes: [115, 48]),
        NanStage(stage_id: 1, op_kind: nan_op_div(), span_line: 11, span_col: 4, reg_a: 1, reg_b: 1, reg_c: 0, stage_label_bytes: [122, 100, 105, 118]),
        NanStage(stage_id: 2, op_kind: nan_op_add(), span_line: 12, span_col: 4, reg_a: 4, reg_b: 2, reg_c: 0, stage_label_bytes: [112, 114, 111, 112]),
    ];
    local rel_a = nan_run_pipeline(st_a, [3.0, 0.0, 7.0], false);
    local dbg_a = nan_run_pipeline(st_a, [3.0, 0.0, 7.0], true);
    local ok_a = nan_bits_eq(rel_a.final_bits, dbg_a.final_bits)
        && !rel_a.first_nan.recorded && dbg_a.first_nan.recorded
        && dbg_a.first_nan.stage_id == 1 && dbg_a.first_nan.op_kind == nan_op_div()
        && dbg_a.first_nan.in_a_bits.hi == 0 && dbg_a.first_nan.in_b_bits.hi == 0;

    // Scenario B: 1.0/0.0 (+Inf at stage 0) -> inf - inf (NaN at stage 1) -> prop at stage 2.
    local st_b = [
        NanStage(stage_id: 0, op_kind: nan_op_div(), span_line: 20, span_col: 4, reg_a: 0, reg_b: 1, reg_c: 0, stage_label_bytes: [105, 110, 102]),
        NanStage(stage_id: 1, op_kind: nan_op_sub(), span_line: 21, span_col: 4, reg_a: 3, reg_b: 3, reg_c: 0, stage_label_bytes: [105, 115, 117, 98]),
        NanStage(stage_id: 2, op_kind: nan_op_add(), span_line: 22, span_col: 4, reg_a: 4, reg_b: 2, reg_c: 0, stage_label_bytes: [112, 50]),
    ];
    local rel_b = nan_run_pipeline(st_b, [1.0, 0.0, 9.0], false);
    local dbg_b = nan_run_pipeline(st_b, [1.0, 0.0, 9.0], true);
    local ok_b = nan_bits_eq(rel_b.final_bits, dbg_b.final_bits)
        && dbg_b.first_anomaly.stage_id == 0 && dbg_b.first_anomaly.event_class == nan_class_inf()
        && dbg_b.first_nan.stage_id == 1 && dbg_b.first_nan.op_kind == nan_op_sub()
        && dbg_b.first_nan.in_a_bits.hi == 2146435072 && dbg_b.first_nan.in_b_bits.hi == 2146435072;

    // Scenario C: sqrt(-1.0) at stage 1 -> downstream mul at stage 2.
    local st_c = [
        NanStage(stage_id: 0, op_kind: nan_op_sqrt(), span_line: 30, span_col: 4, reg_a: 0, reg_b: 0, reg_c: 0, stage_label_bytes: [115, 113, 48]),
        NanStage(stage_id: 1, op_kind: nan_op_sqrt(), span_line: 31, span_col: 4, reg_a: 1, reg_b: 0, reg_c: 0, stage_label_bytes: [115, 113, 49]),
        NanStage(stage_id: 2, op_kind: nan_op_mul(), span_line: 32, span_col: 4, reg_a: 4, reg_b: 2, reg_c: 0, stage_label_bytes: [112, 51]),
    ];
    local rel_c = nan_run_pipeline(st_c, [4.0, -1.0, 2.0], false);
    local dbg_c = nan_run_pipeline(st_c, [4.0, -1.0, 2.0], true);
    local ok_c = nan_bits_eq(rel_c.final_bits, dbg_c.final_bits)
        && dbg_c.first_nan.stage_id == 1 && dbg_c.first_nan.op_kind == nan_op_sqrt()
        && dbg_c.first_nan.in_a_bits.hi == 3220176896 && dbg_c.first_nan.in_a_bits.lo == 0;

    // Scenario D: overflow 1e308 * 1e308 -> +Inf at stage 1 + unknown op fail-closed to NaN.
    local st_d = [
        NanStage(stage_id: 0, op_kind: nan_op_add(), span_line: 40, span_col: 4, reg_a: 1, reg_b: 1, reg_c: 0, stage_label_bytes: [111, 48]),
        NanStage(stage_id: 1, op_kind: nan_op_mul(), span_line: 41, span_col: 4, reg_a: 0, reg_b: 0, reg_c: 0, stage_label_bytes: [111, 118, 102]),
    ];
    local rel_d = nan_run_pipeline(st_d, [1e308, 1.0], false);
    local dbg_d = nan_run_pipeline(st_d, [1e308, 1.0], true);
    local bad_op = nan_run_pipeline([NanStage(stage_id: 7, op_kind: 99, span_line: 45, span_col: 1, reg_a: 0, reg_b: 1, reg_c: 0, stage_label_bytes: [98, 97, 100])], [2.0, 3.0], true);
    local ok_d = nan_bits_eq(rel_d.final_bits, dbg_d.final_bits)
        && dbg_d.first_anomaly.stage_id == 1 && dbg_d.first_anomaly.event_class == nan_class_inf()
        && !dbg_d.first_nan.recorded && bad_op.first_nan.recorded && bad_op.first_nan.stage_id == 7;

    // Scenario E: subnormal 2.2250738585072014e-308 * 0.25 at stage 1.
    local st_e = [
        NanStage(stage_id: 0, op_kind: nan_op_add(), span_line: 50, span_col: 4, reg_a: 1, reg_b: 1, reg_c: 0, stage_label_bytes: [100, 48]),
        NanStage(stage_id: 1, op_kind: nan_op_mul(), span_line: 51, span_col: 4, reg_a: 0, reg_b: 1, reg_c: 0, stage_label_bytes: [100, 101, 110]),
    ];
    local rel_e = nan_run_pipeline(st_e, [2.2250738585072014e-308, 0.25], false);
    local dbg_e = nan_run_pipeline(st_e, [2.2250738585072014e-308, 0.25], true);
    local ok_e = nan_bits_eq(rel_e.final_bits, dbg_e.final_bits)
        && dbg_e.first_anomaly.stage_id == 1 && dbg_e.first_anomaly.event_class == nan_class_subnormal()
        && !dbg_e.first_nan.recorded && nan_disabled_bypass_o1(false, 4096, 100) == 1;
    (
        ok_a, ok_b, ok_c, ok_d, ok_e,
        dbg_a.first_nan.stage_id, dbg_b.first_anomaly.stage_id,
        dbg_b.first_nan.stage_id, dbg_c.first_nan.stage_id, dbg_e.first_anomaly.event_class,
    )
};
"#;

const COMPOSED_PARITY_MAIN: &str = r#"
main() -> (bool, int, int, int) = {
    local empty_b: [int] = [];
    local tl = tl_build_fixture_timeline(8);
    local g = re_default_pipeline_graph();
    local base = re_run_fresh(g, tl.port_inputs, 5);
    local rep = re_replay_continue(g, base, tl.port_inputs, ReEditRequest(
        edit_tick: 4, edit_unit: 2, new_op: 0, new_a: 4, new_b: 11, new_unit_hash: 77, edit_is_deterministic: true,
    ));
    local st_b = [
        NanStage(stage_id: 0, op_kind: nan_op_div(), span_line: 20, span_col: 4, reg_a: 0, reg_b: 1, reg_c: 0, stage_label_bytes: [100, 105, 118, 95, 122, 101, 114, 111]),
        NanStage(stage_id: 1, op_kind: nan_op_sub(), span_line: 21, span_col: 4, reg_a: 2, reg_b: 2, reg_c: 0, stage_label_bytes: [105, 110, 102, 95, 115, 117, 98]),
    ];
    local rel_b = nan_run_pipeline(st_b, [1.0, 0.0], false);
    local dbg_b = nan_run_pipeline(st_b, [1.0, 0.0], true);
    local hex_b = [97, 49, 98, 50, 99, 51, 100, 52, 101, 53, 102, 54];
    local p0 = ProvNode(id: 0, static_hex_bytes: hex_b, origin_kind: 1, span_line: 20, span_col: 4, witness_id: 10, value_bytes: [73, 110, 102], steps: [ProvStep(kind: ks_rank(), int_arg: 0, aux_arg: 0, label_bytes: empty_b)]);
    local p1 = ProvNode(id: 1, static_hex_bytes: hex_b, origin_kind: 8, span_line: 21, span_col: 4, witness_id: 11, value_bytes: [78, 97, 78], steps: [ProvStep(kind: ks_rank(), int_arg: 1, aux_arg: 0, label_bytes: empty_b)]);
    local pg = ProvGraph(nodes: [p0, p1], parent_off: [0, 0, 1], parent_src: [0], parent_kind: [5], parent_witness: [11]);
    local ptr = prov_trace_backward(pg, 1);
    local env = ld_session_envelope_json(rep.ok, rep.err, ld_classify_continue_tier(1, 2, 5, 5), rep.reused_checkpoints, rep.early_cutoffs, prov_trace_to_json(pg, ptr), nan_origin_to_json(dbg_b));
    (
        rep.ok && ptr.ok && ld_verify_release_bit_invariance(rel_b.final_bits.hi, rel_b.final_bits.lo, dbg_b.final_bits.hi, dbg_b.final_bits.lo) && len(env) > 200,
        rep.reused_checkpoints,
        dbg_b.first_nan.stage_id,
        if tl_seek_checkpoint_o1(tl, 4) > 0 && live_debug_facade_self_check() > 80 && nan_disabled_bypass_o1(false, 4096, 100) == 1 { 1 } else { 0 },
    )
};
"#;

fn verify_ieee_bits_14(nan_src: &str) -> TestRes {
    let cases: &[(&str, f64)] = &[
        ("0.0", 0.0_f64),
        ("-0.0", -0.0_f64),
        ("1.0", 1.0_f64),
        ("-1.0", -1.0_f64),
        ("3.141592653589793", std::f64::consts::PI),
        ("-42.5", -42.5_f64),
        ("2.2250738585072014e-308", f64::MIN_POSITIVE),
        ("1.7976931348623157e308", f64::MAX),
        ("1.1125369292536007e-308", f64::MIN_POSITIVE * 0.5),
        ("5e-324", f64::from_bits(1)),
        ("-5e-324", f64::from_bits(0x8000_0000_0000_0001)),
        ("(1.0 / 0.0)", f64::INFINITY),
        ("(-1.0 / 0.0)", f64::NEG_INFINITY),
        ("(0.0 / 0.0)", f64::from_bits(0x7ff8_0000_0000_0000)),
    ];
    let mut expr = String::new();
    let mut expected_hexes = Vec::new();
    for (idx, &(zed_lit, rust_val)) in cases.iter().enumerate() {
        if idx > 0 {
            expr.push_str(" ++ \",\" ++ ");
        }
        expr.push_str(&format!("nan_bits_to_hex(nan_f64_to_bits({zed_lit}))"));
        expected_hexes.push(format!("0x{:016x}", rust_val.to_bits()));
    }
    let bits_surf = run_jit_surface(
        "ieee_bits_14",
        &format!("{nan_src}\n\nmain() -> Utf8String = {expr};\n"),
    )?;
    assert_eq!(unquote_zed_string(&bits_surf)?, expected_hexes.join(","));
    Ok(())
}

fn verify_composed_envelope_json(composed: &str) -> TestRes {
    let env_driver = format!(
        "{composed}\n\nmain() -> Utf8String = {{\n\
         local regs_b = [1.0, 0.0, 9.0];\n\
         local st_b = [\n\
           NanStage(stage_id: 0, op_kind: nan_op_div(), span_line: 20, span_col: 4, reg_a: 0, reg_b: 1, reg_c: 0, stage_label_bytes: [100, 105, 118, 95, 122, 101, 114, 111]),\n\
           NanStage(stage_id: 1, op_kind: nan_op_sub(), span_line: 21, span_col: 4, reg_a: 3, reg_b: 3, reg_c: 0, stage_label_bytes: [105, 110, 102, 34, 92, 10, 0]),\n\
         ];\n\
         local dbg_b = nan_run_pipeline(st_b, regs_b, true);\n\
         local hex_b = [97, 49, 98, 50, 99, 51, 100, 52, 101, 53, 102, 54];\n\
         local empty_b: [int] = [];\n\
         local p0 = ProvNode(id: 0, static_hex_bytes: hex_b, origin_kind: 1, span_line: 20, span_col: 4, witness_id: 10, value_bytes: [73, 110, 102], steps: [ProvStep(kind: ks_rank(), int_arg: 0, aux_arg: 0, label_bytes: empty_b)]);\n\
         local p1 = ProvNode(id: 1, static_hex_bytes: hex_b, origin_kind: 8, span_line: 21, span_col: 4, witness_id: 11, value_bytes: [78, 97, 78], steps: [ProvStep(kind: ks_rank(), int_arg: 1, aux_arg: 0, label_bytes: empty_b)]);\n\
         local pg = ProvGraph(nodes: [p0, p1], parent_off: [0, 0, 1], parent_src: [0], parent_kind: [5], parent_witness: [11]);\n\
         ld_session_envelope_json(true, 0, ld_classify_continue_tier(1, 2, 5, 5), 4, 2, prov_trace_to_json(pg, prov_trace_backward(pg, 1)), nan_origin_to_json(dbg_b))\n}};\n"
    );
    let env_json = unquote_zed_string(&run_jit_surface("ld_envelope", &env_driver)?)?;
    let JVal::Obj(root) = parse_rfc8259(&env_json)? else {
        return Err("expected envelope JSON object".into());
    };
    assert_jstr(&root, "schema", "zed.live_debug.v1");
    assert_jstr(&root, "replay_format", "ZEDRLOG1");
    assert_jstr(&root, "continue_tier", "recompute-downstream");
    let Some(JVal::Obj(nan_obj)) = root.get("nan_origin") else {
        return Err("missing nan_origin object".into());
    };
    let Some(JVal::Obj(fnan)) = nan_obj.get("first_nan") else {
        return Err("missing first_nan object".into());
    };
    assert_eq!(nan_obj.get("debug_enabled"), Some(&JVal::Bool(true)));
    assert_jstr(nan_obj, "final_class", "nan");
    assert_eq!(fnan.get("stage_id"), Some(&JVal::Int(1)));
    assert_jstr(fnan, "op_kind", "sub");
    assert_jstr(fnan, "stage_label", "inf\"\\\n\u{0000}");
    Ok(())
}

#[test]
fn live_debug_nan_origin_release_invariance_and_composed_elf() -> TestRes {
    let nan_src = read_zed_file("zed/tooling/live_debug/nan_origin.zed")?;
    assert_4way_and_elf_audit(
        "r9_live_debug_nan_origin",
        &format!("{nan_src}\n\n{NAN_ORIGIN_PARITY_MAIN}\n"),
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,int:1,int:0,int:1,int:1,int:2)",
    )?;
    let mut composed = String::new();
    for &rel in LIVE_DEBUG_MODULES {
        composed.push_str(&read_zed_file(rel)?);
        composed.push_str("\n\n");
    }
    assert_4way_and_elf_audit(
        "r9_live_debug_composed",
        &format!("{composed}\n{COMPOSED_PARITY_MAIN}\n"),
        "tuple:(bool:true,int:4,int:1,int:1)",
    )?;
    verify_ieee_bits_14(&nan_src)?;
    verify_composed_envelope_json(&composed)?;
    assert_eq!(
        classify_continue_tier(10, 10, 20, 20),
        ContinueTier::ExactReuse
    );
    assert_eq!(
        classify_continue_tier(10, 11, 20, 20),
        ContinueTier::RecomputeDownstream
    );
    assert_eq!(
        classify_continue_tier(10, 10, 20, 21),
        ContinueTier::RequiresMigration
    );
    Ok(())
}
