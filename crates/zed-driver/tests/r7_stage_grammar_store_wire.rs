//! End-to-end integration, 4-way differential parity (`zed-kernel == Pre-PE JIT
//! == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`), dual syntax mode (`Legacy` + `DotAssign`), and
//! fail-closed negative control suite for:
//! - `R7-01/rt-compile`: in-language `.zed` `compile(...)` expressions + live `RtJitEngine`;
//! - `R7-03b/user-grammar`: embedded PEG `struct ... grammar { ... }` & `matching grammar`
//!   parse/print round-trips (Corpus #7 JSON, Corpus #30 RPC, guarded LR, binary wire) & recovery;
//! - `R7-03b/persist-store`: typed `with store(...)`, WAL/snapshot open/read/write/commit/rollback/
//!   checkpoint/migration, crash-safe torn-WAL recovery, and linear `StoreTxn` enforcement.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::store_schema::{
    E_STORE_BINDING_CONTRACT, E_STORE_MIGRATION_BREAKING, E_STORE_MIGRATION_LOSSY,
    E_STORE_SCHEMA_INVALID,
};
use zed_check::{E_RT_COMPILE_REFUSED, E_UNCONSUMED_RESOURCE, E_USER_GRAMMAR_INVALID};
use zed_codegen::{
    AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel, RuntimeArchiveConfig, check_standalone_elf,
    ensure_runtime_archive,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RtJitEngine,
    RunConfig, SyntaxMode, compile_source_with_mode, emit_aot_object, inspect_elf64,
    link_aot_object, run_jit, verify_differential_with_mode,
};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, EvictionPolicy, FallbackPolicy, RtCompileCache, RtCompileConfig,
};
use zed_stage::{MixResidualCache, StageLimits};

type TestRes = Result<(), Box<dyn Error>>;

static WIRE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_wire_{tag}_{}_{}",
            std::process::id(),
            WIRE_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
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

fn warm_aot_runtime_archive() -> TestRes {
    static ARCHIVE_READY: OnceLock<Result<(), String>> = OnceLock::new();
    let res = ARCHIVE_READY.get_or_init(|| {
        ensure_runtime_archive(&RuntimeArchiveConfig::default())
            .map(|_| ())
            .map_err(|e| e.to_string())
    });
    match res {
        Ok(()) => Ok(()),
        Err(msg) => Err(msg.clone().into()),
    }
}

fn verify_four_way_and_stripped_elf(
    tag: &str,
    src: &str,
    mode: SyntaxMode,
    expected_canonical: &str,
) -> TestRes {
    warm_aot_runtime_archive()?;
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
    assert_eq!(rep.kernel_canonical, expected_canonical, "[{tag}] kernel");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected_canonical,
        "[{tag}] Pre-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected_canonical,
        "[{tag}] Post-PE JIT"
    );
    assert_eq!(rep.aot_canonical, expected_canonical, "[{tag}] AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit =
        compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    assert!(linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.binary.path)?;
    let _sum = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym}` leaked into stripped ELF"
            );
        }
    }
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    assert_eq!(
        String::from_utf8(out.stdout)?.trim_end_matches('\n'),
        expected_canonical
    );
    Ok(())
}

fn assert_compile_rejected_with_code(
    tag: &str,
    src: &str,
    mode: SyntaxMode,
    expected_code: &str,
) -> TestRes {
    let unit =
        compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
    assert!(
        unit.has_errors(),
        "[{tag}] expected compile error `{expected_code}` but unit compiled cleanly"
    );
    let codes: Vec<&str> = unit
        .diagnostics
        .as_slice()
        .iter()
        .map(|d| d.code.0)
        .collect();
    assert!(
        codes.contains(&expected_code),
        "[{tag}] expected `{expected_code}`, got diagnostics: {codes:?}\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

// ============================================================================
// 1. R7-01/rt-compile: In-Language `.zed` `compile(...)` Expressions
// ============================================================================

#[test]
fn rt_compile_in_language_legacy_and_dot_assign_four_way_and_live_jit() -> TestRes {
    let src_legacy = r#"
scale(k: int, x: int) -> int = x * k + 1;
main() -> int = {
    local f = compile(scale, 3);
    local g = compile((y: int) -> y * 2 + 5);
    local h = compile(scale, 3, workLimit: 100000, memLimit: 1048576);
    f(10) + g(4) + h(2)
};
"#;
    let src_dot = r#"
scale(k: int, x: int) -> int = x * k + 1;
main() -> int {
    f = compile(scale, 3);
    g = compile((y: int) -> y * 2 + 5);
    h = compile(scale, 3, workLimit: 100000, memLimit: 1048576);
    f(10) + g(4) + h(2)
}
"#;
    verify_four_way_and_stripped_elf(
        "rt_compile_legacy",
        src_legacy,
        SyntaxMode::Legacy,
        "int:51",
    )?;
    verify_four_way_and_stripped_elf("rt_compile_dot", src_dot, SyntaxMode::DotAssign, "int:51")?;

    // Live RtJitEngine execution: verifies real specialization + RtCompileCache hit + 0 leaks!
    let src_live = r#"
scale(k: int, x: int) -> int = x * k + 1;
main() -> int {
    f1 = compile(scale, 3);
    f2 = compile(scale, 3);
    f1(10) + f2(4)
}
"#;
    let mut unit = compile_source_with_mode(
        "rt_compile_live.zed",
        src_live,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let cap = CompileCapabilityGrant::new(7, "host-jit", StageLimits::default());
    let mut engine = RtJitEngine::new(
        RtCompileCache::new(8, 1 << 20, EvictionPolicy::Lru)?,
        MixResidualCache::default(),
        unit.atoms,
    );
    let out = engine.run_unit_with_rt_compile(
        &mut unit,
        Some(cap),
        RtCompileConfig::default(),
        &RunConfig::default(),
    )?;
    assert_eq!(out.canonical, "int:44");
    assert_eq!(out.live_objects, 0);
    assert_eq!(engine.telemetry().jit_compiles, 1);
    assert_eq!(engine.telemetry().rt_cache_hits, 1);
    assert_eq!(engine.telemetry().jit_cache_hits, 1);

    // Graceful StageLimits fallback inside live RtJitEngine produces identical result (`int:44`).
    let src_tight = r#"
scale(k: int, x: int) -> int = x * k + 1;
main() -> int = {
    local f = compile(scale, 3, workLimit: 1, memLimit: 1048576);
    f(10) + f(4)
};
"#;
    let mut tight_unit = compile_source_with_mode(
        "rt_compile_tight.zed",
        src_tight,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let mut fb_engine = RtJitEngine::new(
        RtCompileCache::new(4, 1 << 20, EvictionPolicy::Fifo)?,
        MixResidualCache::default(),
        tight_unit.atoms,
    );
    let fb_cfg = RtCompileConfig {
        fallback_policy: FallbackPolicy::AllowInterpreterFallback,
        ..RtCompileConfig::default()
    };
    let fb_cap = CompileCapabilityGrant::new(8, "host-fb", StageLimits::default());
    let fb_out = fb_engine.run_unit_with_rt_compile(
        &mut tight_unit,
        Some(fb_cap),
        fb_cfg,
        &RunConfig::default(),
    )?;
    assert_eq!(fb_out.canonical, "int:44");
    assert_eq!(fb_out.live_objects, 0);

    // Missing capability grant fails closed at runtime with `#permissionDenied` (`jit_compiles == 0`).
    let src_denied = r#"
scale(k: int, x: int) -> int = x * k + 1;
main() -> Any {
    f = compile(scale, 3);
    f(10)
}
"#;
    let mut denied_unit = compile_source_with_mode(
        "rt_compile_denied.zed",
        src_denied,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let mut denied_engine = RtJitEngine::new(
        RtCompileCache::new(4, 1 << 20, EvictionPolicy::Fifo)?,
        MixResidualCache::default(),
        denied_unit.atoms,
    );
    let denied_out = denied_engine.run_unit_with_rt_compile(
        &mut denied_unit,
        None,
        RtCompileConfig::default(),
        &RunConfig::default(),
    )?;
    assert_eq!(denied_out.surface, "#permissionDenied");
    assert_eq!(denied_out.live_objects, 0);
    assert_eq!(denied_engine.telemetry().jit_compiles, 0);
    Ok(())
}

#[test]
fn rt_compile_fail_closed_security_taint_cryptosafe_and_limits_negative_controls() -> TestRes {
    let cases = [
        (
            "secret_arg",
            SyntaxMode::Legacy,
            r#"
scale(k: int, x: int) -> int = x * k;
main() -> int = {
    local k = 3 with secret();
    local f = compile(scale, k);
    f(10)
};
"#,
        ),
        (
            "untrusted_arg",
            SyntaxMode::DotAssign,
            r#"
scale(k: int, x: int) -> int = x * k;
main() -> int {
    u = 3 with taint(#untrusted);
    f = compile(scale, u);
    f(10)
}
"#,
        ),
        (
            "cryptosafe_target",
            SyntaxMode::Legacy,
            r#"
@cryptosafe
secret_step(k: int, x: int) -> int = k + x;
main() -> int = {
    local f = compile(secret_step, 3);
    f(10)
};
"#,
        ),
        (
            "impure_store_target",
            SyntaxMode::DotAssign,
            r#"
impure_fn(k: int, x: int) -> int {
    s = store_open("v1:t:file:transactional:id=i64!pk", ":memory:") else _ -> -1;
    c = store_close(s) else _ -> 0;
    k + x + c
}
main() -> int {
    f = compile(impure_fn, 1);
    f(2)
}
"#,
        ),
        (
            "zero_work_limit",
            SyntaxMode::Legacy,
            r#"
scale(k: int, x: int) -> int = x * k;
main() -> int = {
    local f = compile(scale, 3, workLimit: 0);
    f(10)
};
"#,
        ),
        (
            "arity_overflow",
            SyntaxMode::DotAssign,
            r#"
scale(k: int, x: int) -> int = x * k;
main() -> int {
    f = compile(scale, 1, 2, 3);
    f()
}
"#,
        ),
    ];
    for (tag, mode, src) in cases {
        assert_compile_rejected_with_code(tag, src, mode, E_RT_COMPILE_REFUSED)?;
    }
    Ok(())
}

// ============================================================================
// 2. R7-03b/user-grammar: Embedded PEG Grammars End-to-End
// ============================================================================

#[test]
fn user_grammar_corpus07_json_roundtrip_and_recovery_both_modes_four_way() -> TestRes {
    let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus");
    let expected_lines: Vec<String> = fs::read_to_string(corpus_dir.join("07-json-parser.out"))?
        .lines()
        .map(str::to_owned)
        .collect();
    assert_eq!(expected_lines.len(), 7);

    let grammar_decls = r#"
struct KeyVal  grammar { key: JsonStr ":" value: Json }
struct JsonObj grammar { "{" entries: KeyVal* sep "," "}" }
struct JsonArr grammar { "[" items: Json* sep "," "]" }
type JsonStr = Utf8String matching grammar { "\"" (alpha | digit | " ")* "\"" };
type JsonNum = Utf8String matching grammar { "-"? digit+ ("." digit+)? };
type JsonLit = Utf8String matching grammar { "true" | "false" | "null" };
type Json    = JsonObj | JsonArr | JsonStr | JsonNum | JsonLit;
"#;

    let src_legacy = format!(
        r#"{grammar_decls}
format_line(line: Utf8String) -> Utf8String = match Json.parseText(line) {{
    #syntaxError(pos:) -> "error at ${{pos}}",
    doc -> doc.serializeText,
}};

count_ok(batch_src: Utf8String) -> (int, int) = {{
    local recs = Json.parseTextRecovering(batch_src, "\n");
    local st = loop {{
        initial i = 0;
        initial ok_c = 0;
        initial err_c = 0;
        while i < recs.len;
        local item = recs[i] else #outOfBounds -> "null";
        local bad = match item {{
            #syntaxError(_) -> true,
            _ -> false,
        }};
        ok_c' = if bad {{ ok_c }} else {{ ok_c + 1 }};
        err_c' = if bad {{ err_c + 1 }} else {{ err_c }};
        i' = i + 1;
    }};
    (st.ok_c, st.err_c)
}};

main() -> (int, int, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = {{
    local l0 = format_line("{{\"a\": 1, \"b\": [true, false, null], \"c\": {{\"d\": \"x y\"}}}}");
    local l1 = format_line("[ 1 , -2.5 , \"three\" , [ ] , {{ }} ]");
    local l2 = format_line("{{\"a\": 1,}}");
    local l3 = format_line("\"just a string\"");
    local l4 = format_line("[1, 2");
    local l5 = format_line("{{\"k\" 1}}");
    local l6 = format_line("42");
    local batch = "{{\"a\":1}}\n[1, 2\n42\n{{\"k\" 1}}";
    local counts = count_ok(batch);
    (counts[0], counts[1], l0, l1, l2, l3, l4, l5, l6)
}};
"#
    );

    let src_dot = format!(
        r#"{grammar_decls}
format_line(line: Utf8String) -> Utf8String = match Json.parseText(line) {{
    #syntaxError(pos:) -> "error at ${{pos}}",
    doc -> doc.serializeText,
}};

count_ok(batch_src: Utf8String) -> (int, int) {{
    recs = Json.parseTextRecovering(batch_src, "\n");
    st = loop {{
        initial i = 0;
        initial .ok_c = 0;
        initial .err_c = 0;
        while i < recs.len;
        item = recs[i] else #outOfBounds -> "null";
        bad = match item {{
            #syntaxError(_) -> true,
            _ -> false,
        }};
        ok_c' = if bad then ok_c else ok_c + 1;
        err_c' = if bad then err_c + 1 else err_c;
        i' = i + 1;
    }};
    (st.ok_c, st.err_c)
}}

main() -> (int, int, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) {{
    l0 = format_line("{{\"a\": 1, \"b\": [true, false, null], \"c\": {{\"d\": \"x y\"}}}}");
    l1 = format_line("[ 1 , -2.5 , \"three\" , [ ] , {{ }} ]");
    l2 = format_line("{{\"a\": 1,}}");
    l3 = format_line("\"just a string\"");
    l4 = format_line("[1, 2");
    l5 = format_line("{{\"k\" 1}}");
    l6 = format_line("42");
    batch = "{{\"a\":1}}\n[1, 2\n42\n{{\"k\" 1}}";
    counts = count_ok(batch);
    (counts[0], counts[1], l0, l1, l2, l3, l4, l5, l6)
}}
"#
    );

    let esc = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
    let expected = format!(
        "tuple:(int:2,int:2,str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\",str:\"{}\")",
        esc(&expected_lines[0]),
        esc(&expected_lines[1]),
        esc(&expected_lines[2]),
        esc(&expected_lines[3]),
        esc(&expected_lines[4]),
        esc(&expected_lines[5]),
        esc(&expected_lines[6]),
    );
    verify_four_way_and_stripped_elf(
        "grammar_json_legacy",
        &src_legacy,
        SyntaxMode::Legacy,
        &expected,
    )?;
    verify_four_way_and_stripped_elf(
        "grammar_json_dot",
        &src_dot,
        SyntaxMode::DotAssign,
        &expected,
    )?;
    Ok(())
}

#[test]
fn user_grammar_rpc_lr_binary_and_invalid_negative_controls() -> TestRes {
    // 1. Corpus #30 RPC struct-grammar match + constructor + canonical serializeText round-trip.
    let src_rpc = r#"
type Word  = Utf8String matching grammar { alpha+ };
type Count = Utf8String matching grammar { digit+ };
struct Get     grammar { "get" item: Word }
struct Buy     grammar { "buy" item: Word qty: Count }
type Request   = Get | Buy;
struct Price   grammar { item: Word "=" amount: Count }
struct Missing grammar { "missing:" missing_item: Word }
type Response  = Price | Missing;

handle(line: Utf8String) -> Utf8String = match Buy.parseText(line) {
    Buy(item:, qty:) -> Price(item:, amount: qty).serializeText,
    #syntaxError(_) -> match Get.parseText(line) {
        Get(item:) -> Price(item:, amount: "182").serializeText,
        #syntaxError(pos:) -> "bad:${pos}",
    },
};

echo_req(line: Utf8String) -> Utf8String = match Request.parseText(line) {
    #syntaxError(pos:) -> "bad:${pos}",
    req -> Request.serializeText(req),
};

main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) {
    a = handle("get apple");
    b = handle("buy pear 42");
    c = Missing(missing_item: "FOO").serializeText;
    d = handle("123");
    e = echo_req("buy pear 42");
    (a, b, c, d, e)
}
"#;
    verify_four_way_and_stripped_elf(
        "grammar_rpc_dot",
        src_rpc,
        SyntaxMode::DotAssign,
        "tuple:(str:\"apple=182\",str:\"pear=42\",str:\"missing:FOO\",str:\"bad:0\",str:\"buy pear 42\")",
    )?;

    // 2. Binary wire grammar (`endian(#big)`, `length(count)`, `tagged(tag, 1, 2)`) round-trip.
    let src_bin = r#"
struct Elem grammar { v: u16 with endian(#big) }
struct Frame grammar {
    bytes(0x5A, 0x44)
    count: u16 with endian(#big)
    items: Elem* with length(count)
    tag: u8
    payload: (u8 | u16 with endian(#big)) with tagged(tag, 1, 2)
}

main() -> (int, int, bool) {
    wire = Bytes(90, 68, 0, 2, 0, 10, 0, 32, 2, 1, 2);
    match Frame.parseBytes(wire) {
        #syntaxError(pos:) -> (pos, -1, false),
        frame -> {
            re = frame.serializeBytes;
            (frame.count, frame.payload, re == wire)
        },
    }
}
"#;
    verify_four_way_and_stripped_elf(
        "grammar_binary_dot",
        src_bin,
        SyntaxMode::DotAssign,
        "tuple:(int:2,int:258,bool:true)",
    )?;

    // 3. Fail-closed invalid grammar negative controls.
    assert_compile_rejected_with_code(
        "grammar_nullable_star",
        r#"
struct Bad grammar { a: ("x"?)* }
main() -> int = 0;
"#,
        SyntaxMode::Legacy,
        E_USER_GRAMMAR_INVALID,
    )?;
    assert_compile_rejected_with_code(
        "grammar_unguarded_lr",
        r#"
struct BadLR grammar { x: BadLR }
main() -> int = 0;
"#,
        SyntaxMode::DotAssign,
        E_USER_GRAMMAR_INVALID,
    )?;
    assert_compile_rejected_with_code(
        "grammar_mode_mismatch",
        r#"
struct WordPair grammar { a: "hi" }
main() -> int {
    _ = WordPair.parseBytes(Bytes(104, 105));
    0
}
"#,
        SyntaxMode::DotAssign,
        E_USER_GRAMMAR_INVALID,
    )?;
    Ok(())
}

// ============================================================================
// 3. R7-03b/persist-store: Typed `store(...)`, WAL, Snapshot, Migration & Linearity
// ============================================================================

#[test]
fn persist_store_wal_snapshot_collision_migration_both_modes_four_way() -> TestRes {
    let src_legacy = r#"
ledger_cfg = {} with store(file("data/ledger.zdb", cbor)) with commit(#transactional);

main() -> int = {
    local s = store_open("v1:ledger:file:transactional:id=i64!pk,email=str(64)!uniq,balance=i32", ":memory:") else _ -> -1;
    local tx0 = store_begin(s) else _ -> -1;
    local tx1 = store_put(tx0, "a1", { id: 1, email: "alice@zed.dev", balance: 25 }) else _ -> -1;
    local tx2 = store_put(tx1, "a2", { id: 2, email: "bob@zed.dev", balance: 17 }) else _ -> -1;
    local g1 = store_commit(tx2) else _ -> -1;
    local tx_dup0 = @after(g1) store_begin(s) else _ -> -1;
    local tx_dup1 = store_put(tx_dup0, "a3", { id: 3, email: "alice@zed.dev", balance: 999 }) else _ -> -1;
    local dup_res = match store_commit(tx_dup1) {
        #collision -> 1,
        _ -> 0,
    };
    local tx_rb0 = @after(dup_res) store_begin(s) else _ -> -1;
    local tx_rb1 = store_put(tx_rb0, "a4", { id: 4, email: "carol@zed.dev", balance: 500 }) else _ -> -1;
    local rb_ok = match store_rollback(tx_rb1) {
        #ok -> 1,
        _ -> 0,
    };
    local pages = @after(rb_ok) store_checkpoint(s) else _ -> -1;
    local mig = @after(pages) store_migrate(s, "v2:ledger:file:transactional:id=i64!pk,email=str(64)!uniq,balance=i64,tier=i64", "convert:balance->balance:identity;backfill:tier=10") else _ -> -1;
    local r1 = @after(mig) store_get(s, "a1") else _ -> ({ id: 0, email: "", balance: 0, tier: 0 });
    local r2 = @after(r1) store_get(s, "a2") else _ -> ({ id: 0, email: "", balance: 0, tier: 0 });
    local closed = @after(r2) store_close(s) else _ -> -1;
    r1.balance + r1.tier + r2.balance + r2.tier + dup_res + rb_ok + pages + mig + closed
};
"#;

    let src_dot = r#"
ledger_cfg = {} with store(file("data/ledger.zdb", cbor)) with commit(#transactional);

main() -> int {
    s = store_open("v1:ledger:file:transactional:id=i64!pk,email=str(64)!uniq,balance=i32", ":memory:") else _ -> -1;
    tx0 = store_begin(s) else _ -> -1;
    tx1 = store_put(tx0, "a1", { id: 1, email: "alice@zed.dev", balance: 25 }) else _ -> -1;
    tx2 = store_put(tx1, "a2", { id: 2, email: "bob@zed.dev", balance: 17 }) else _ -> -1;
    g1 = store_commit(tx2) else _ -> -1;
    tx_dup0 = @after(g1) store_begin(s) else _ -> -1;
    tx_dup1 = store_put(tx_dup0, "a3", { id: 3, email: "alice@zed.dev", balance: 999 }) else _ -> -1;
    dup_res = match store_commit(tx_dup1) {
        #collision -> 1,
        _ -> 0,
    };
    tx_rb0 = @after(dup_res) store_begin(s) else _ -> -1;
    tx_rb1 = store_put(tx_rb0, "a4", { id: 4, email: "carol@zed.dev", balance: 500 }) else _ -> -1;
    rb_ok = match store_rollback(tx_rb1) {
        #ok -> 1,
        _ -> 0,
    };
    pages = @after(rb_ok) store_checkpoint(s) else _ -> -1;
    mig = @after(pages) store_migrate(s, "v2:ledger:file:transactional:id=i64!pk,email=str(64)!uniq,balance=i64,tier=i64", "convert:balance->balance:identity;backfill:tier=10") else _ -> -1;
    r1 = @after(mig) store_get(s, "a1") else _ -> ({ id: 0, email: "", balance: 0, tier: 0 });
    r2 = @after(r1) store_get(s, "a2") else _ -> ({ id: 0, email: "", balance: 0, tier: 0 });
    closed = @after(r2) store_close(s) else _ -> -1;
    r1.balance + r1.tier + r2.balance + r2.tier + dup_res + rb_ok + pages + mig + closed
}
"#;
    verify_four_way_and_stripped_elf(
        "persist_store_legacy",
        src_legacy,
        SyntaxMode::Legacy,
        "int:69",
    )?;
    verify_four_way_and_stripped_elf(
        "persist_store_dot",
        src_dot,
        SyntaxMode::DotAssign,
        "int:69",
    )?;
    Ok(())
}

#[test]
fn persist_store_disk_wal_crash_recovery_and_reopen_from_zed() -> TestRes {
    let tmp = TempDirGuard::new("disk_wal_recovery")?;
    let dir_s = tmp.path().to_string_lossy().replace('\\', "/");

    // Step 1: Compiled .zed program writes snapshot + WAL frame to real disk directory.
    let src_write = format!(
        r#"
main() -> int {{
    s = store_open("v1:acct:file:transactional:id=i64!pk,balance=i32", "{dir_s}") else _ -> -1;
    tx0 = store_begin(s) else _ -> -1;
    tx1 = store_put(tx0, "u1", {{ id: 1, balance: 25 }}) else _ -> -1;
    g1 = store_commit(tx1) else _ -> -1;
    pages = @after(g1) store_checkpoint(s) else _ -> -1;
    tx2 = @after(pages) store_begin(s) else _ -> -1;
    tx3 = store_put(tx2, "u2", {{ id: 2, balance: 17 }}) else _ -> -1;
    g2 = store_commit(tx3) else _ -> -1;
    closed = @after(g2) store_close(s) else _ -> -1;
    closed
}}
"#
    );
    let u1 = compile_source_with_mode(
        "store_disk_write.zed",
        &src_write,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !u1.has_errors(),
        "{}",
        u1.render_diagnostics(DiagFormat::Plain)
    );
    let denied = run_jit(&u1, &RunConfig::default(), None)?;
    assert_eq!(denied.canonical, "int:-1");
    assert!(!tmp.path().join("snapshot.zdb").exists());
    assert!(!tmp.path().join("wal.zdb").exists());

    let store_cfg = RunConfig {
        port_caps: zed_driver::PortCaps::deny_all()
            .allow_read(&dir_s)?
            .allow_write(&dir_s)?,
        ..RunConfig::default()
    };
    let r1 = run_jit(&u1, &store_cfg, None)?;
    assert_eq!(r1.canonical, "int:2");
    assert_eq!(r1.live_objects, 0);

    // Step 2: Simulate power loss mid-WAL-append by appending torn trailing bytes to `wal.zdb`.
    let wal_path = tmp.path().join("wal.zdb");
    assert!(tmp.path().join("snapshot.zdb").exists());
    assert!(wal_path.exists());
    {
        let mut f = OpenOptions::new().append(true).open(&wal_path)?;
        f.write_all(&[0xDE, 0xAD, 0xBE, 0xEF, 0x01])?;
        f.sync_all()?;
    }

    // Step 3: Strict open rejects torn tail; `recover:` open truncates torn tail & migrates v1->v2!
    let src_recover = format!(
        r#"
main() -> (int, int, int) {{
    strict_fail = match store_open("v1:acct:file:transactional:id=i64!pk,balance=i32", "{dir_s}") {{
        #ioError -> 1,
        _ -> 0,
    }};
    s = @after(strict_fail) store_open("v1:acct:file:transactional:id=i64!pk,balance=i32", "recover:{dir_s}") else _ -> -1;
    mig = store_migrate(s, "v2:acct:file:transactional:id=i64!pk,balance=i64,tier=i64", "convert:balance->balance:identity;backfill:tier=10") else _ -> -1;
    a1 = @after(mig) store_get(s, "u1") else _ -> ({{ id: 0, balance: 0, tier: 0 }});
    a2 = @after(a1) store_get(s, "u2") else _ -> ({{ id: 0, balance: 0, tier: 0 }});
    c = @after(a2) store_close(s) else _ -> -1;
    (strict_fail, a1.balance + a1.tier + a2.balance + a2.tier, c)
}}
"#
    );
    let u2 = compile_source_with_mode(
        "store_disk_recover.zed",
        &src_recover,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !u2.has_errors(),
        "{}",
        u2.render_diagnostics(DiagFormat::Plain)
    );
    let r2 = run_jit(&u2, &store_cfg, None)?;
    assert_eq!(r2.canonical, "tuple:(int:1,int:62,int:2)");
    assert_eq!(r2.live_objects, 0);
    Ok(())
}

#[test]
fn persist_store_fail_closed_linearity_and_incompatible_migration_negative_controls() -> TestRes {
    // 1. Unconsumed StoreTxn leaves scope -> E_UNCONSUMED_RESOURCE!
    assert_compile_rejected_with_code(
        "store_unconsumed_txn",
        r#"
main() -> int {
    s = store_open("v1:t:file:transactional:id=i64!pk", ":memory:") else _ -> -1;
    tx = store_begin(s) else _ -> -1;
    _ = tx;
    0
}
"#,
        SyntaxMode::DotAssign,
        E_UNCONSUMED_RESOURCE,
    )?;

    // 2. Double-consumed StoreTxn -> E_UNCONSUMED_RESOURCE!
    assert_compile_rejected_with_code(
        "store_double_consumed_txn",
        r#"
main() -> int = {
    local s = store_open("v1:t:file:transactional:id=i64!pk", ":memory:") else _ -> -1;
    local tx = store_begin(s) else _ -> -1;
    local g = store_commit(tx) else _ -> -1;
    local _rb = @after(g) store_rollback(tx);
    g
};
"#,
        SyntaxMode::Legacy,
        E_UNCONSUMED_RESOURCE,
    )?;

    // 3. Branch-imbalanced StoreTxn consumption -> E_UNCONSUMED_RESOURCE!
    assert_compile_rejected_with_code(
        "store_branch_imbalance_txn",
        r#"
run(flag: bool) -> int {
    s = store_open("v1:t:file:transactional:id=i64!pk", ":memory:") else _ -> -1;
    tx = store_begin(s) else _ -> -1;
    if flag {
        store_commit(tx) else _ -> 0
    } else {
        0
    }
}
main() -> int = run(true);
"#,
        SyntaxMode::DotAssign,
        E_UNCONSUMED_RESOURCE,
    )?;

    // 4. Closure-captured StoreTxn -> E_UNCONSUMED_RESOURCE!
    assert_compile_rejected_with_code(
        "store_lambda_capture_txn",
        r#"
main() -> int {
    s = store_open("v1:t:file:transactional:id=i64!pk", ":memory:") else _ -> -1;
    tx = store_begin(s) else _ -> -1;
    f = (x: int) -> x + tx;
    f(1)
}
"#,
        SyntaxMode::DotAssign,
        E_UNCONSUMED_RESOURCE,
    )?;

    // 5. Incompatible schema migration (version rollback v2 <= v1) -> E_STORE_MIGRATION_BREAKING!
    assert_compile_rejected_with_code(
        "store_mig_version_rollback",
        r#"
main() -> int {
    s = store_open("v2:t:file:transactional:id=i64!pk,v=i64", ":memory:") else _ -> -1;
    m = store_migrate(s, "v1:t:file:transactional:id=i64!pk,v=i64", "") else _ -> -1;
    m
}
"#,
        SyntaxMode::DotAssign,
        E_STORE_MIGRATION_BREAKING,
    )?;

    // 6. Silent lossy narrowing migration (i64 -> i32 without explicit transform) -> E_STORE_MIGRATION_LOSSY!
    assert_compile_rejected_with_code(
        "store_mig_silent_narrowing",
        r#"
main() -> int {
    s = store_open("v1:t:file:transactional:id=i64!pk,v=i64", ":memory:") else _ -> -1;
    m = store_migrate(s, "v2:t:file:transactional:id=i64!pk,v=i32", "") else _ -> -1;
    m
}
"#,
        SyntaxMode::DotAssign,
        E_STORE_MIGRATION_LOSSY,
    )?;

    // 7. Invalid schema (missing PK) -> E_STORE_SCHEMA_INVALID!
    assert_compile_rejected_with_code(
        "store_missing_pk",
        r#"
main() -> int {
    s = store_open("v1:t:file:transactional:v=i64", ":memory:") else _ -> -1;
    s
}
"#,
        SyntaxMode::DotAssign,
        E_STORE_SCHEMA_INVALID,
    )?;

    // 8. Live DB URI in `with store(...)` -> E_STORE_SCHEMA_INVALID (`design/03-06 §6.8`)!
    assert_compile_rejected_with_code(
        "store_live_uri_rejected",
        r#"
bad = {} with store(postgres("postgres://prod-db.internal/orders"));
main() -> int = 0;
"#,
        SyntaxMode::Legacy,
        E_STORE_SCHEMA_INVALID,
    )?;

    // 9. Lossy codec on read-write file store -> E_STORE_BINDING_CONTRACT (`design/03-06 §6.8`)!
    assert_compile_rejected_with_code(
        "store_lossy_file_codec_rejected",
        r#"
bad = {} with store(file("data/bad.zdb", lossy));
main() -> int = 0;
"#,
        SyntaxMode::Legacy,
        E_STORE_BINDING_CONTRACT,
    )?;
    Ok(())
}
