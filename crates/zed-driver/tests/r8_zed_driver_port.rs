//! End-to-end `R8-01/zed-driver-port` verification suite for the self-hosted
//! incremental compiler driver (`zed/compiler/driver.zed`,
//! `zed/compiler/driver/{pins,cost,graph,dag}.zed`) and CLI frontend
//! (`zed/compiler/zedc.zed`, `zed/compiler/zedc/args.zed`).
//!
//! Proves:
//! 1. All 7 `.zed` files obey `<= 500` LOC, parse cleanly, are idempotent under
//!    `format_module`, pass `check_module_source_with_config(..., UNIFORM_BLOCKS)`
//!    with 0 errors and 0 warnings, and compose cleanly both assembled and linked.
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//!    == stripped AOT ELF < 1 MB`, `0` compiler symbols across defined and
//!    undefined, `0` host rpaths, `live_objects() == 0`, `max_check_executions <= 1`).
//! 3. Bit-exact single-chunk and multi-chunk Merkle-tree BLAKE3-256 parity with
//!    Rust `zed_hash::Hasher`, `@hash`/`zed.pins` verification, and `O(V + E)`
//!    transitive capability-grant verification.
//! 4. `@cost(#required)` pass contract verification (all 7 rule codes), opt-in
//!    `--remarks=<none|all|opt|reuse|tailcall|reactive>` with `P13(2)` remark
//!    exclusion under `--deny-warnings`, multi-unit `CompileDag` Adapton early
//!    cutoff + Kosaraju SCC cycle witness, and exhaustive CLI dispatch parity
//!    against Rust `zedc`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, EmitKind, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RemarkFilter, RunConfig, build_aot, build_workspace_aot, compile_source,
    compile_workspace_file, explain_rule, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_workspace_jit, verify_differential,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{format_module, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

const DRIVER_CLI_FILES: [&str; 7] = [
    "zed/compiler/driver/pins.zed",
    "zed/compiler/driver/cost.zed",
    "zed/compiler/driver/graph.zed",
    "zed/compiler/driver/dag.zed",
    "zed/compiler/driver.zed",
    "zed/compiler/zedc/args.zed",
    "zed/compiler/zedc.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn temp_dir(label: &str) -> Result<PathBuf, Box<dyn Error>> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "zed_r8_driver_port_{label}_{}_{id}",
        std::process::id()
    ));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn audit_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} >= 1 MB",
        audit.total_bytes
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|e| e.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.contains(bad),
                "[{tag}] disallowed compiler symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

fn link_driver_source(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    if !src.contains("import libzed.") {
        return Ok(src.to_owned());
    }
    let mut imports: Vec<&str> = Vec::new();
    let mut body = String::with_capacity(src.len());
    for line in src.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("import libzed.") {
            if !imports.contains(&trimmed) {
                imports.push(trimmed);
            }
        } else {
            body.push_str(line);
            body.push('\n');
        }
    }
    let assembled = format!("{}\n{body}", imports.join("\n"));
    let dir = temp_dir(tag)?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let entry = dir.join("entry.zed");
    fs::write(&entry, assembled)?;
    let ws = load_workspace_from_file(&entry, &PackageConfig::default())?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace load errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let linked = link_driver_source(tag, src)?;
    let rep = verify_differential(tag, &linked, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "[{tag}] kernel != Pre-PE"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "[{tag}] Pre-PE != Post-PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "[{tag}] Post-PE != AOT"
    );
    assert_eq!(rep.aot_canonical, want, "[{tag}] unexpected result");
    assert!(
        rep.max_check_executions <= 1,
        "[{tag}] max_check_executions={}",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source(tag, &linked, CompileConfig::default())?;
    let dir = temp_dir(tag)?;
    let bin = dir.join("aot_audit_bin");
    let built = build_aot(&unit, &BuildConfig::new(&bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    audit_elf_strict(tag, &elf_bytes)?;
    let _ = fs::remove_dir_all(&dir);
    eprintln!(
        "[r8_driver_port] `{tag}` 4-way OK: aot={} bytes, max_check_exec={}",
        rep.aot_size_bytes, rep.max_check_executions
    );
    Ok(())
}

#[test]
fn r8_driver_port_all_modules_parse_format_and_check_clean() -> TestRes {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    let mut assembled = String::new();
    for rel in DRIVER_CLI_FILES {
        let path = repo_root().join(rel);
        let src = fs::read_to_string(&path)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC limit ({loc})");
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), &src, &mut interner);
        assert!(
            parsed.errors.is_empty() && !parsed.top_decls.is_empty(),
            "{rel} parse: {:?}",
            parsed.errors
        );
        let fmt1 = format_module(&parsed.arena, &interner, &parsed.top_decls);
        let mut interner2 = Interner::new();
        let parsed2 = parse_module(FileId(1), &fmt1, &mut interner2);
        assert!(
            parsed2.errors.is_empty(),
            "{rel} reparse: {:?}",
            parsed2.errors
        );
        let fmt2 = format_module(&parsed2.arena, &interner2, &parsed2.top_decls);
        assert_eq!(fmt1, fmt2, "{rel} formatter is not idempotent");
        let cw = compile_workspace_file(&path, PackageConfig::default())?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel} workspace check errors/warnings:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        assembled.push_str(&src);
        assembled.push('\n');
    }
    let linked_all = link_driver_source("assembled_all", &assembled)?;
    let comb = compile_source("assembled_all", &linked_all, CompileConfig::default())?;
    assert!(
        !comb.has_errors() && comb.diagnostics.warning_count() == 0,
        "assembled driver+CLI check errors/warnings:\n{}",
        comb.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

fn rust_framed_blake3_hex(payload: &[u8]) -> String {
    let mut h = Hasher::with_domain("d");
    h.write_bytes(payload);
    h.finish().to_hex()
}

fn zed_bytes(s: &str) -> String {
    let mut out = String::from("Bytes(");
    for (i, b) in s.bytes().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&b.to_string());
    }
    out.push(')');
    out
}

fn zed_argv(args: &[&str]) -> String {
    let mut out = String::from("[");
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&zed_bytes(a));
    }
    out.push(']');
    out
}

fn zed_argv_ws(cmd: &str) -> String {
    let toks: Vec<&str> = cmd.split_whitespace().collect();
    zed_argv(&toks)
}

#[test]
fn r8_driver_port_pins_blake3_and_grants_4way() -> TestRes {
    let pins_src = read_rel("zed/compiler/driver/pins.zed")?;
    let p_small: Vec<u8> = (0u8..64).collect();
    let p_2chunk: Vec<u8> = (0..1100usize)
        .map(|i| ((i * 37 + 11) & 255) as u8)
        .collect();
    let p_3chunk: Vec<u8> = (0..2100usize).map(|i| ((i * 53 + 7) & 255) as u8).collect();
    let want_small = rust_framed_blake3_hex(&p_small);
    let want_2chunk = rust_framed_blake3_hex(&p_2chunk);
    let want_3chunk = rust_framed_blake3_hex(&p_3chunk);

    let harness = format!(
        r#"{pins_src}

local make_rust_framed(n: int, mul: int, add_c: int) -> [int] = {{
    // Matches `zed_hash::Hasher::with_domain("d")` + `write_bytes(payload)`:
    // [0x00, 1,0,0,0,0,0,0,0, 100 ('d'), 0x09, n_le8..., payload...]
    local hdr = [
        0, 1, 0, 0, 0, 0, 0, 0, 0, 100,
        9,
        bitAnd(n, 255),
        bitAnd(shr(n, 8), 255),
        bitAnd(shr(n, 16), 255),
        bitAnd(shr(n, 24), 255),
        0, 0, 0, 0,
    ];
    local body = loop i {{
        while i < n;
        initial out: [int] = [];
        out' = out.push(bitAnd(i * mul + add_c, 255));
    }};
    hdr ++ body.out
}};

main() -> [int] = {{
    // 1. Official BLAKE3-256 test vectors + bit-exact Rust `zed_hash::Hasher` parity (1, 2, 3 chunks).
    local h_empty = b3_hash_raw_bytes_hex(Bytes());
    local h_abc = b3_hash_raw_bytes_hex(Bytes(97, 98, 99));
    local u_empty = b3_words_to_hex_u8(b3_hash_bytes([]));
    local u_abc = b3_words_to_hex_u8(b3_hash_bytes([97, 98, 99]));
    local b3_empty_ok = if h_empty == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" {{ 1 }} else {{ 0 }};
    local b3_abc_ok = if h_abc == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85" {{ 1 }} else {{ 0 }};
    local b3_small_ok = if b3_words_to_hex(b3_hash_bytes(make_rust_framed(64, 1, 0))) == "{want_small}" {{ 1 }} else {{ 0 }};
    local b3_2c_ok = if b3_words_to_hex(b3_hash_bytes(make_rust_framed(1100, 37, 11))) == "{want_2chunk}" {{ 1 }} else {{ 0 }};
    local b3_3c_ok = if b3_words_to_hex(b3_hash_bytes(make_rust_framed(2100, 53, 7))) == "{want_3chunk}" {{ 1 }} else {{ 0 }};

    // 2. Framed domain separation: domain 1 != domain 2 on identical payload.
    local fp1 = b3_words_to_pair(b3_framed_words(1, [10, 20, 30]));
    local fp2 = b3_words_to_pair(b3_framed_words(2, [10, 20, 30]));
    local domain_sep_ok = if fp1[0] != fp2[0] || fp1[1] != fp2[1] {{ 1 }} else {{ 0 }};

    // 3. `@hash` / `zed.pins` verification: ok, mismatch, missing, bad-hex, repin, conflict.
    local pins_ok = match pin_verify_all([PinEntry(key: 1, has_expected: true, expected_hex: u_abc, actual_hex: u_abc)], true, false) {{
        #pinsOk(c) -> if c == 1 {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local pins_miss = match pin_verify_all([PinEntry(key: 1, has_expected: false, expected_hex: [], actual_hex: u_abc)], true, false) {{
        #pinsFailed(ms) -> if ms.len == 1 && (ms[0] else #outOfBounds -> PinMismatch(key: 0, kind: 0, expected_hex: [], actual_hex: [])).kind == 1 {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local pins_diff = match pin_verify_all([PinEntry(key: 1, has_expected: true, expected_hex: u_empty, actual_hex: u_abc)], true, false) {{
        #pinsFailed(ms) -> if ms.len == 1 && (ms[0] else #outOfBounds -> PinMismatch(key: 0, kind: 0, expected_hex: [], actual_hex: [])).kind == 2 {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local pins_bad_hex = match pin_verify_all([PinEntry(key: 1, has_expected: true, expected_hex: [78, 79, 84], actual_hex: u_abc)], true, false) {{
        #pinsFailed(ms) -> if ms.len == 1 && (ms[0] else #outOfBounds -> PinMismatch(key: 0, kind: 0, expected_hex: [], actual_hex: [])).kind == 3 {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local pins_repin_ok = match pin_verify_all([PinEntry(key: 1, has_expected: true, expected_hex: u_empty, actual_hex: u_abc)], false, true) {{
        #pinsOk(c) -> if c == 1 {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local pins_conflict = match pin_verify_all([], true, true) {{
        #pinsConflict -> 1,
        _ -> 0,
    }};

    // 4. Transitive capability grants along validated topological order (`2` -> `1` -> `0`: 0 imports 1 imports 2).
    local fwd_adj: [[int]] = [[1], [2], []];
    local topo = [2, 1, 0];
    local g_ok = match drv_verify_grants_topo(3, topo, fwd_adj, [0, 0, drv_cap_fs()], [drv_cap_fs(), drv_cap_fs(), drv_cap_fs()]) {{
        #grantsOk(reqs) -> if (reqs[0] else #outOfBounds -> 0) == drv_cap_fs() {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local g_refused = match drv_verify_grants_topo(3, topo, fwd_adj, [0, 0, drv_cap_fs()], [0, drv_cap_fs(), drv_cap_fs()]) {{
        #grantsRefused(vs) -> if vs.len == 1 && (vs[0] else #outOfBounds -> DriverGrantViolation(unit_id: -1, required_mask: 0, granted_mask: 0, missing_mask: 0)).missing_mask == drv_cap_fs() {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local g_bad_mask = match drv_verify_grants_topo(3, topo, fwd_adj, [0, 0, 64], [63, 63, 63]) {{
        #grantsInvalidInput -> 1,
        _ -> 0,
    }};
    local g_bad_order = match drv_verify_grants_topo(3, [0, 1, 2], fwd_adj, [0, 0, drv_cap_fs()], [63, 63, 63]) {{
        #grantsInvalidInput -> 1,
        _ -> 0,
    }};
    [
        b3_empty_ok, b3_abc_ok, b3_small_ok, b3_2c_ok, b3_3c_ok, domain_sep_ok,
        pins_ok, pins_miss, pins_diff, pins_bad_hex, pins_repin_ok, pins_conflict,
        g_ok, g_refused, g_bad_mask, g_bad_order,
    ]
}};
"#
    );
    assert_4way(
        "r8_driver_port_pins_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

#[test]
fn r8_driver_port_cost_and_remarks_p13_4way() -> TestRes {
    let cost_src = read_rel("zed/compiler/driver/cost.zed")?;
    let drv_src = read_rel("zed/compiler/driver.zed")?;

    // Cross-check Rust RemarkFilter parsing parity.
    assert_eq!(RemarkFilter::parse("none")?.as_str(), "none");
    assert_eq!(RemarkFilter::parse("all")?.as_str(), "all");
    assert_eq!(RemarkFilter::parse("opt")?.as_str(), "opt");
    assert_eq!(RemarkFilter::parse("reuse")?.as_str(), "reuse");
    assert_eq!(RemarkFilter::parse("tailcall")?.as_str(), "tailcall");
    assert!(RemarkFilter::parse("bogus").is_err());

    let diag_msg = zed_bytes("ok \"q\"\\x\x08\x01");
    let diag_rule = zed_bytes("R_OPT_REUSE");
    let diag_cat = zed_bytes("opt.reuse");
    let warn_rule = zed_bytes("W_UNUSED");
    let warn_msg = zed_bytes("unused");
    let warn_cat = zed_bytes("lint");
    let harness = format!(
        r#"{cost_src}
{drv_src}

main() -> [int] = {{
    // 1. Default 9-pass compiler `@cost(#required)` pipeline passes with 0 violations.
    local def_ok = if cost_check_pipeline(cost_default_compiler_specs(), true, false).len == 0 {{ 1 }} else {{ 0 }};

    // 2. All 7 fail-closed `@cost` rule contracts.
    local r1 = cost_check_pass(PassCostSpec(pass_id: 1, has_annot: true, rel_kind: 0, claimed_class: 2, derived_class: 2, has_reason: false, has_time_unit: true, exact_bound: 0, derived_ops: 0, budget_ceiling: 3), true, false);
    local r2 = cost_check_pass(PassCostSpec(pass_id: 2, has_annot: true, rel_kind: 0, claimed_class: 7, derived_class: 2, has_reason: false, has_time_unit: false, exact_bound: 0, derived_ops: 0, budget_ceiling: 3), true, false);
    local r3 = cost_check_pass(PassCostSpec(pass_id: 3, has_annot: false, rel_kind: 0, claimed_class: 2, derived_class: 2, has_reason: false, has_time_unit: false, exact_bound: 0, derived_ops: 0, budget_ceiling: 3), true, false);
    local r4 = cost_check_pass(PassCostSpec(pass_id: 4, has_annot: true, rel_kind: 3, claimed_class: 2, derived_class: 2, has_reason: false, has_time_unit: false, exact_bound: 0, derived_ops: 0, budget_ceiling: 3), true, false);
    local r5 = cost_check_pass(PassCostSpec(pass_id: 5, has_annot: true, rel_kind: 2, claimed_class: 2, derived_class: 2, has_reason: false, has_time_unit: false, exact_bound: -5, derived_ops: 1, budget_ceiling: 3), true, false);
    local r6a = cost_check_pass(PassCostSpec(pass_id: 6, has_annot: true, rel_kind: 1, claimed_class: 2, derived_class: 2, has_reason: false, has_time_unit: false, exact_bound: 0, derived_ops: 0, budget_ceiling: 3), true, false);
    local r6b = cost_check_pass(PassCostSpec(pass_id: 7, has_annot: true, rel_kind: 2, claimed_class: 2, derived_class: 2, has_reason: false, has_time_unit: false, exact_bound: 100, derived_ops: 101, budget_ceiling: 3), true, false);
    local r7_strict = cost_check_pass(PassCostSpec(pass_id: 8, has_annot: true, rel_kind: 0, claimed_class: 4, derived_class: 4, has_reason: true, has_time_unit: false, exact_bound: 0, derived_ops: 0, budget_ceiling: 3), true, false);
    local r7_waived = cost_check_pass(PassCostSpec(pass_id: 8, has_annot: true, rel_kind: 0, claimed_class: 4, derived_class: 4, has_reason: true, has_time_unit: false, exact_bound: 0, derived_ops: 0, budget_ceiling: 3), true, true);
    local rules_ok = if r1 == 1 && r2 == 2 && r3 == 3 && r4 == 4 && r5 == 5 && r6a == 6 && r6b == 6 && r7_strict == 7 && r7_waived == 0 {{ 1 }} else {{ 0 }};
    local ids_ok = if cost_rule_id(3) == "E_COST_REQUIRED_MISSING" && cost_rule_id(7) == "E_COST_REASON_REQUIRED" {{ 1 }} else {{ 0 }};

    // 3. Opt-in `--remarks` channel + P13(2) `--deny-warnings` non-interference.
    local rf_react = remark_filter_parse("reactive") else #invalidRemarkFilter -> -1;
    local rf_bad = match remark_filter_parse("bogus") {{ #invalidRemarkFilter -> 1, _ -> 0 }};
    local rem_none = drv_emit_opt_remarks(0, 1, 5, 2, 3, 4, 6);
    local rem_all = drv_emit_opt_remarks(1, 1, 5, 2, 3, 4, 6);
    local rem_react = drv_emit_opt_remarks(rf_react, 1, 5, 2, 3, 4, 6);
    local rem_ok = if rem_none.len == 0 && rem_all.len == 5 && rem_react.len == 1 {{ 1 }} else {{ 0 }};

    local bag_r = drv_diag_bag_push(drv_diag_bag_new(), DriverDiag(severity: 2, rule_id: {diag_rule}, unit_id: 0, message: {diag_msg}, category: {diag_cat}));
    local bag_w = drv_diag_bag_push(bag_r, DriverDiag(severity: 1, rule_id: {warn_rule}, unit_id: 0, message: {warn_msg}, category: {warn_cat}));
    local p13_bag_ok = if !drv_diag_bag_is_fatal(bag_r, true) && drv_diag_bag_is_fatal(bag_w, true) && !drv_diag_bag_is_fatal(bag_w, false) {{ 1 }} else {{ 0 }};

    // 4. `DriverConfig` & exit-code policy (0 OK, 1 compile/warn/cost error, 2 config error).
    local cfg_deny = driver_default_config() with {{ deny_warnings = true, remark_filter = 1 }};
    local ec_rem_only = driver_compute_exit_code(cfg_deny, 0, 0, 5, 0, 0, 0, false);
    local ec_warn = driver_compute_exit_code(cfg_deny, 0, 1, 5, 0, 0, 0, false);
    local ec_cost = driver_compute_exit_code(cfg_deny, 0, 0, 0, 1, 0, 0, false);
    local ec_bad_cfg = driver_compute_exit_code(cfg_deny with {{ remark_filter = 99 }}, 0, 0, 0, 0, 0, 0, false);
    local p13_drv_ok = if ec_rem_only == 0 && ec_warn == 1 && ec_cost == 1 && ec_bad_cfg == 2 {{ 1 }} else {{ 0 }};

    // 5. Exact RFC-8259 JSON escaping (`\"`, `\\`, `\b`, `\u0001`) + `i64::MIN` decimal guard.
    local j_txt = drv_render_diags_json(bag_r);
    local want_j = "{{\"errors\":0,\"warnings\":0,\"remarks\":1,\"diagnostics\":[{{\"severity\":\"remark\",\"rule\":\"R_OPT_REUSE\",\"unit\":0,\"category\":\"opt.reuse\",\"message\":\"ok \\\"q\\\"\\\\x\\b\\u0001\"}}]}}";
    local p_txt = driver_summary_plain(driver_build_result(cfg_deny, 3, 1, 2, 1, 0, 0, 5, 0, 0, 0, false));
    local i64_min = -9223372036854775807 - 1;
    local min_ok = cost_int_to_dec(i64_min) == "-9223372036854775808"
        && cost_bytes_to_str(cost_int_to_bytes(i64_min)) == "-9223372036854775808"
        && drv_int_to_dec(i64_min) == "-9223372036854775808";
    local render_ok = if j_txt == want_j && len(p_txt) > 40 && driver_o1_policy_probe(3) == 4 && min_ok {{ 1 }} else {{ 0 }};
    [def_ok, rules_ok, ids_ok, rf_bad, rem_ok, p13_bag_ok, p13_drv_ok, render_ok]
}};
"#
    );
    assert_4way(
        "r8_driver_port_cost_remarks_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

#[test]
fn r8_driver_port_compile_dag_early_cutoff_and_cycles_4way() -> TestRes {
    let graph_src = read_rel("zed/compiler/driver/graph.zed")?;
    let dag_src = read_rel("zed/compiler/driver/dag.zed")?;

    let harness = format!(
        r#"{graph_src}
{dag_src}

local mk_unit(id: int, ilo: int, blo: int, reexp: bool) -> DagUnitInput =
    DagUnitInput(unit_id: id, iface_lo: ilo, iface_hi: ilo + 7, body_lo: blo, body_hi: blo + 13, reexports_deps: reexp);

main() -> [int] = {{
    // Diamond + tail + unrelated island:
    // 1 imports 0, 2 imports 0, 3 imports 1 & 2, 4 imports 3; unit 5 is unrelated.
    local edges: [(int, int)] = [(1, 0), (2, 0), (3, 1), (3, 2), (4, 3)];
    local units = [
        mk_unit(0, 100, 200, true),
        mk_unit(1, 101, 201, true),
        mk_unit(2, 102, 202, true),
        mk_unit(3, 103, 203, false),
        mk_unit(4, 104, 204, false),
        mk_unit(5, 105, 205, false),
    ];

    local dag_res = match graph_analyze_imports(6, edges) {{
        #graphAcyclic(tg) -> dag_init_from_topo(tg.num_units, tg.topo_order, tg.topo_rank, tg.fwd_adj, tg.rev_adj, units),
        _ -> #dagInvalidInput,
    }};
    local res_vec = match dag_res {{
        #dagInvalidInput -> [0, 0, 0, 0, 0, 0],
        #dagOk(dag0) -> {{
            local r0 = dag0.topo_rank[0] else #outOfBounds -> 99;
            local r1 = dag0.topo_rank[1] else #outOfBounds -> 99;
            local r2 = dag0.topo_rank[2] else #outOfBounds -> 99;
            local r3 = dag0.topo_rank[3] else #outOfBounds -> 99;
            local r4 = dag0.topo_rank[4] else #outOfBounds -> 99;
            local topo_ok = if r0 < r1 && r0 < r2 && r1 < r3 && r2 < r3 && r3 < r4 && dag0.last_max_check_exec == 1 {{ 1 }} else {{ 0 }};

            // (a) Unrelated-unit body edit on unit 5 -> checks ONLY [5], early cutoff.
            local e_unrel = match dag_apply_edit(dag0, 5, 105, 112, 999, 1012) {{
                #editOk(rep) -> if rep.checked_units.len == 1 && (rep.checked_units[0] else #outOfBounds -> -1) == 5 && rep.early_cutoff && rep.max_check_exec == 1 {{ 1 }} else {{ 0 }},
                _ -> 0,
            }};

            // (b) Body-only edit on root unit 0 -> Adapton early cutoff skips downstream 1,2,3,4!
            local e_body0 = match dag_apply_edit(dag0, 0, 100, 107, 777, 790) {{
                #editOk(rep) -> if rep.checked_units.len == 1 && rep.skipped_downstream == 2 && rep.early_cutoff && rep.max_check_exec == 1 {{ 1 }} else {{ 0 }},
                _ -> 0,
            }};

            // (c) Identical no-op edit on unit 0 -> 0 checks!
            local e_noop = match dag_apply_edit(dag0, 0, 100, 107, 200, 213) {{
                #editOk(rep) -> if rep.checked_units.len == 0 && rep.max_check_exec == 0 && rep.early_cutoff {{ 1 }} else {{ 0 }},
                _ -> 0,
            }};

            // (d) Interface edit on unit 0 -> checks [0, 1, 2, 3] strictly once (`3` NOT duplicated!),
            // downstream early cutoff at `3` (`reexports_deps == false`) skips `4` and `5`!
            local e_iface = match dag_apply_edit(dag0, 0, 555, 562, 200, 213) {{
                #editOk(rep) -> if rep.checked_units.len == 4
                    && (rep.checked_units[0] else #outOfBounds -> -1) == 0
                    && (rep.checked_units[3] else #outOfBounds -> -1) == 3
                    && rep.cutoff_units.len == 1
                    && (rep.cutoff_units[0] else #outOfBounds -> -1) == 3
                    && rep.skipped_downstream == 1
                    && rep.max_check_exec == 1
                    && (rep.dag.art_lo[4] else #outOfBounds -> 0) == (dag0.art_lo[4] else #outOfBounds -> -1)
                    && (rep.dag.art_lo[3] else #outOfBounds -> 0) != (dag0.art_lo[3] else #outOfBounds -> 0)
                {{ 1 }} else {{ 0 }},
                _ -> 0,
            }};

            // (e) O(1) probe + bit-exact incremental-vs-cold parity across body edit on `reexports_deps` unit 1 + iface edit on unit 0.
            local probe_ok = if dag_probe_cutoff_o1(dag0, 0, 100, 107, 200, 213) == 0
                && dag_probe_cutoff_o1(dag0, 0, 100, 107, 777, 790) == 1
                && dag_probe_cutoff_o1(dag0, 0, 555, 562, 200, 213) == 2
                && dag_probe_cutoff_o1(dag0, 99, 0, 0, 0, 0) == -1
            {{ 1 }} else {{ 0 }};
            local cold_units = [
                mk_unit(0, 555, 200, true), mk_unit(1, 101, 888, true), mk_unit(2, 102, 202, true),
                mk_unit(3, 103, 203, false), mk_unit(4, 104, 204, false), mk_unit(5, 105, 205, false),
            ];
            local inc_cold_ok = match dag_apply_edit(dag0, 1, 101, 108, 888, 901) {{
                #editOk(r1) -> match dag_apply_edit(r1.dag, 0, 555, 562, 200, 213) {{
                    #editOk(r2) -> match dag_init_from_topo(dag0.num_units, dag0.topo_order, dag0.topo_rank, dag0.fwd_adj, dag0.rev_adj, cold_units) {{
                        #dagOk(dc) -> if r2.dag.art_lo == dc.art_lo && r2.dag.art_hi == dc.art_hi
                            && r2.dag.eff_iface_lo == dc.eff_iface_lo && r2.dag.eff_iface_hi == dc.eff_iface_hi
                        {{ 1 }} else {{ 0 }},
                        _ -> 0,
                    }},
                    _ -> 0,
                }},
                _ -> 0,
            }};

            [topo_ok, e_unrel, e_body0, e_noop, e_iface, probe_ok, inc_cold_ok]
        }},
    }};

    // Cycle witnesses + malformed `rev_adj != fwd_adj^T` rejection (`#dagInvalidInput`).
    local cyc_bridge = match graph_analyze_imports(5, [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 3)]) {{
        #graphCycle(ns) -> if ns.len == 4
            && (ns[0] else #outOfBounds -> -1) == 0
            && (ns[1] else #outOfBounds -> -1) == 1
            && (ns[2] else #outOfBounds -> -1) == 3
            && (ns[3] else #outOfBounds -> -1) == 4
        {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local cyc_self = match graph_analyze_imports(3, [(1, 1)]) {{
        #graphCycle(ns) -> if ns.len == 1 && (ns[0] else #outOfBounds -> -1) == 1 {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local oob_edge = match graph_analyze_imports(3, [(0, 99)]) {{ #graphInvalidInput -> 1, _ -> 0 }};
    local u2 = [mk_unit(0, 1, 2, false), mk_unit(1, 3, 4, false)];
    local bad_topo = match dag_init_from_topo(2, [0, 1], [0, 1], [[1], []], [[], [0]], u2) {{ #dagInvalidInput -> 1, _ -> 0 }};
    local bad_rev_miss = match dag_init_from_topo(2, [0, 1], [0, 1], [[], [0]], [[], []], u2) {{ #dagInvalidInput -> 1, _ -> 0 }};
    local bad_rev_extra = match dag_init_from_topo(2, [0, 1], [0, 1], [[], []], [[1], []], u2) {{ #dagInvalidInput -> 1, _ -> 0 }};

    res_vec ++ [cyc_bridge, cyc_self, oob_edge, bad_topo, bad_rev_miss, bad_rev_extra]
}};
"#
    );
    assert_4way(
        "r8_driver_port_dag_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

#[test]
fn r8_driver_port_cli_dispatch_parity_with_rust_zedc_4way() -> TestRes {
    let args_src = read_rel("zed/compiler/zedc/args.zed")?;
    let zedc_src = read_rel("zed/compiler/zedc.zed")?;

    // Cross-check Rust `zed_driver` contracts that `zedc` mirrors.
    assert_eq!(EmitKind::parse("clif")?, EmitKind::Clif);
    assert_eq!(EmitKind::parse("vcode")?, EmitKind::VCode);
    assert!(EmitKind::parse("llvm").is_err());
    let rust_explain = explain_rule("E_TYPE_MISMATCH", false)?;
    assert!(rust_explain.contains("E_TYPE_MISMATCH"));

    let h64 = "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85";
    let h64_b = zed_bytes(h64);
    let h0_b = zed_bytes("0000000000000000000000000000000000000000000000000000000000000000");
    let av_f1 = zed_argv_ws("zedc --format a.zed");
    let av_f2 = zed_argv_ws("zedc --format=a.zed");
    let av_f3 = zed_argv_ws("zedc --check --format a.zed");
    let av_f4 = zed_argv_ws("zedc --check --format=a.zed");
    let av_chk = zed_argv_ws("zedc check main.zed --deny-warnings --remarks=all");
    let av_bld = zed_argv_ws("zedc build main.zed -o app --strip");
    let av_bld_gpu = zed_argv_ws("zedc build main.zed -o app --target gpu");
    let av_bld_bad = zed_argv_ws("zedc build main.zed");
    let av_pin = zed_argv_ws("zedc pin pkg --check");
    let av_pin_bad = zed_argv_ws("zedc pin pkg --check --repin");
    let av_edit = zed_argv_ws(&format!(
        "zedc edit a.zed --expect-hash {h64} --rename foo bar --json"
    ));
    let av_edit_bad = zed_argv_ws("zedc edit a.zed --expect-hash short --rename foo bar");
    let av_ed_x1 = zed_argv_ws(&format!(
        "zedc edit a.zed --expect-hash {h64} --replace-decl f --default 0"
    ));
    let av_ed_x2 = zed_argv_ws(&format!(
        "zedc edit a.zed --expect-hash {h64} --add-param f x:int --body y"
    ));
    let av_ed_x3 = zed_argv_ws(&format!(
        "zedc edit a.zed --expect-hash {h64} --replace-decl f --body a --body-file b"
    ));
    let av_ed_ok2 = zed_argv_ws(&format!(
        "zedc edit a.zed --expect-hash {h64} --add-param f x:int --default 0"
    ));
    let av_rw_to = zed_argv_ws(
        "zedc rewrite $A+0 --to $A a.zed --scope f --verify-equiv --apply --work-limit 5000 --json",
    );
    let av_rw_af = zed_argv_ws("zedc rewrite a.zed --after-file b.zed --verify-equiv");
    let av_rw_pr = zed_argv_ws("zedc rewrite a.zed --pattern $A+0 --replace $A");
    let av_rw_bad = zed_argv_ws("zedc rewrite a.zed --to $A --after-file b.zed");
    let av_insp = zed_argv_ws("zedc inspect a.zed --emit clif --json");
    let av_insp_esc = zed_argv_ws("zedc inspect a\"b\\c.zed --emit clif --json");
    let av_insp_bad = zed_argv_ws("zedc inspect a.zed --emit llvm");
    let av_dev = zed_argv_ws("zedc dev a.zed --json");
    let av_info = zed_argv_ws("zedc info");
    let av_exp = zed_argv_ws("zedc explain E_TYPE_MISMATCH");
    let av_tgt_cpu = zed_argv_ws("zedc targets --check cpu --backend cranelift --json");
    let av_tgt_gpu_bad = zed_argv_ws("zedc targets --check gpu --backend cranelift --json");
    let av_tgt_wasm_bad = zed_argv_ws("zedc targets --check wasm --backend mlir-llvm --json");
    let av_tgt_mcu_bad = zed_argv_ws("zedc targets --check mcu --backend wami --json");
    let av_unk_cmd = zed_argv_ws("zedc bogus");
    let av_unk_flag = zed_argv_ws("zedc check a.zed --bogus");
    let b_json_err = zed_bytes("bad \"x\"\\y\n\x08\x0c\x01");
    let b_short = zed_bytes("short");
    let harness = format!(
        r#"{args_src}
{zedc_src}

local exec_from_parsed(
    p: CliParsed, unit_count: int, max_check_exec: int, errors: int, warnings: int,
    remarks: int, pin_count: int, pin_mm: int, actual_hash: Bytes, fmt_changed: bool, cost_viol: int,
) -> CliResponse = zedc_execute(CliExecInput(
    cmd_id: p.cmd_id, file_path: cli_str(p, 0), output_path: cli_str(p, 2), json: cli_flag(p.flags, 1),
    diag_format: cli_num(p, 1), check_flag: cli_flag(p.flags, 64), repin_flag: cli_flag(p.flags, 128),
    deny_warnings: cli_flag(p.flags, 32), remark_filter: cli_num(p, 3), emit_kind: cli_num(p, 4),
    target_id: cli_num(p, 5), backend_id: cli_num(p, 6), expect_hash: cli_str(p, 3),
    actual_hash: actual_hash, unit_count: unit_count, max_check_exec: max_check_exec,
    error_count: errors, warning_count: warnings, remark_count: remarks, pin_count: pin_count,
    pin_mismatches: pin_mm, elf_bytes: 720000, stripped: cli_flag(p.flags, 2), dwarf_lines: 42,
    fmt_changed: fmt_changed, rule_id: cli_str(p, 0), cost_violations: cost_viol,
));

main() -> [int] = {{
    // 1. All 19 subcommand names map exhaustively to 1..=19 and back.
    local names = ["run", "build", "check", "fmt", "test", "replay", "info", "pin", "explain", "view", "query", "edit", "dev", "mem", "size", "targets", "inspect", "skills", "rewrite"];
    local all_19_ok = loop i {{
        while i < 19;
        initial ok = true;
        local nm = names[i] else #outOfBounds -> "";
        local id = cli_lookup_cmd(nm);
        local back = cli_cmd_name(id) else #invalidCmd -> "";
        ok' = ok && id == i + 1 && back == nm;
    }};

    // 2. All 4 `--format` shorthands match `crates/zedc/src/main.rs::normalize_top_level_format_args`.
    local f1 = match cli_parse_argv({av_f1}) {{ #cliOk(p) -> p.cmd_id == 4 && !cli_flag(p.flags, 64) && zedc_bytes_to_str(cli_str(p, 0)) == "a.zed", _ -> false }};
    local f2 = match cli_parse_argv({av_f2}) {{ #cliOk(p) -> p.cmd_id == 4 && !cli_flag(p.flags, 64) && zedc_bytes_to_str(cli_str(p, 0)) == "a.zed", _ -> false }};
    local f3 = match cli_parse_argv({av_f3}) {{ #cliOk(p) -> p.cmd_id == 4 && cli_flag(p.flags, 64) && zedc_bytes_to_str(cli_str(p, 0)) == "a.zed", _ -> false }};
    local f4 = match cli_parse_argv({av_f4}) {{ #cliOk(p) -> p.cmd_id == 4 && cli_flag(p.flags, 64) && zedc_bytes_to_str(cli_str(p, 0)) == "a.zed", _ -> false }};
    local fmt_shorthand_ok = if f1 && f2 && f3 && f4 {{ 1 }} else {{ 0 }};

    // 3. `zedc check --deny-warnings --remarks=all`: P13(2) remarks exit 0, warnings/max_check_exec>1 exit 1, negative counts exit 2.
    local chk_p13 = match cli_parse_argv({av_chk}) {{
        #cliOk(p) -> {{
            local r_rem = exec_from_parsed(p, 3, 1, 0, 0, 4, 0, 0, Bytes(), false, 0);
            local r_warn = exec_from_parsed(p, 3, 1, 0, 1, 4, 0, 0, Bytes(), false, 0);
            local r_mce = exec_from_parsed(p, 3, 2, 0, 0, 0, 0, 0, Bytes(), false, 0);
            local r_neg = exec_from_parsed(p, 3, 1, -1, 0, 0, 0, 0, Bytes(), false, 0);
            if r_rem.exit_code == 0 && r_rem.stdout == "checked main.zed (3 units, 0 errors, max_check_executions=1)"
                && r_warn.exit_code == 1 && r_mce.exit_code == 1 && r_neg.exit_code == 2 {{ 1 }} else {{ 0 }}
        }},
        _ -> 0,
    }};

    // 4. `zedc build -o out --strip` + planned target rejected + missing `-o` fails with usage err.
    local bld_ok = match cli_parse_argv({av_bld}) {{
        #cliOk(p) -> {{
            local r = exec_from_parsed(p, 1, 1, 0, 0, 0, 0, 0, Bytes(), false, 0);
            local r_gpu = match cli_parse_argv({av_bld_gpu}) {{
                #cliOk(pg) -> exec_from_parsed(pg, 1, 1, 0, 0, 0, 0, 0, Bytes(), false, 0),
                _ -> CliResponse(exit_code: 2, wants_json: false, stdout: "", stderr: ""),
            }};
            if r.exit_code == 0 && r.stdout == "built app (720000 bytes, stripped=true, dwarf_lines=42)" && r_gpu.exit_code == 1 {{ 1 }} else {{ 0 }}
        }},
        _ -> 0,
    }};
    local bld_no_out = match cli_parse_argv({av_bld_bad}) {{ #cliUsageErr(_) -> 1, _ -> 0 }};

    // 5. `zedc pin --check` (ok & mismatch) + conflicting `--check --repin` usage err.
    local pin_chk_ok = match cli_parse_argv({av_pin}) {{
        #cliOk(p) -> {{
            local r_ok = exec_from_parsed(p, 1, 1, 0, 0, 0, 4, 0, Bytes(), false, 0);
            local r_bad = exec_from_parsed(p, 1, 1, 0, 0, 0, 4, 2, Bytes(), false, 0);
            if r_ok.exit_code == 0 && r_ok.stdout == "verified 4 pin(s) in pkg" && r_bad.exit_code == 1 {{ 1 }} else {{ 0 }}
        }},
        _ -> 0,
    }};
    local pin_conflict = match cli_parse_argv({av_pin_bad}) {{ #cliUsageErr(_) -> 1, _ -> 0 }};

    // 6. `zedc edit` hash validation (match/drift/empty/short) + strict cross-op flag exclusion + `rewrite` flags.
    local edit_ok = match cli_parse_argv({av_edit}) {{
        #cliOk(p) -> {{
            local r_ok = exec_from_parsed(p, 1, 1, 0, 0, 0, 0, 0, {h64_b}, false, 0);
            local r_drift = exec_from_parsed(p, 1, 1, 0, 0, 0, 0, 0, {h0_b}, false, 0);
            local r_err = exec_from_parsed(p, 1, 1, 1, 0, 0, 0, 0, {h64_b}, false, 0);
            local r_empty = exec_from_parsed(CliParsed(cmd_id: p.cmd_id, flags: p.flags, strs: p.strs.set(3, Bytes()) else #outOfBounds -> p.strs, nums: p.nums), 1, 1, 0, 0, 0, 0, 0, Bytes(), false, 0);
            local r_bad_act = exec_from_parsed(p, 1, 1, 0, 0, 0, 0, 0, {b_short}, false, 0);
            if r_ok.exit_code == 0 && r_ok.wants_json && r_drift.exit_code == 1
                && r_err.exit_code == 1 && r_empty.exit_code == 2 && r_bad_act.exit_code == 1 {{ 1 }} else {{ 0 }}
        }},
        _ -> 0,
    }};
    local edit_flags_ok = if (match cli_parse_argv({av_edit_bad}) {{ #cliUsageErr(_) -> true, _ -> false }})
        && (match cli_parse_argv({av_ed_x1}) {{ #cliUsageErr(_) -> true, _ -> false }})
        && (match cli_parse_argv({av_ed_x2}) {{ #cliUsageErr(_) -> true, _ -> false }})
        && (match cli_parse_argv({av_ed_x3}) {{ #cliUsageErr(_) -> true, _ -> false }})
        && (match cli_parse_argv({av_ed_ok2}) {{ #cliOk(p) -> cli_num(p, 8) == 3 && cli_flag(p.flags, 8192) && !cli_flag(p.flags, 2048), _ -> false }})
    {{ 1 }} else {{ 0 }};
    local rewrite_flags_ok = if (match cli_parse_argv({av_rw_to}) {{ #cliOk(p) -> p.cmd_id == 19 && cli_flag(p.flags, 64) && cli_flag(p.flags, 16384) && cli_num(p, 10) == 5000 && zedc_bytes_to_str(cli_str(p, 6)) == "f", _ -> false }})
        && (match cli_parse_argv({av_rw_af}) {{ #cliOk(p) -> cli_flag(p.flags, 4096) && cli_flag(p.flags, 64), _ -> false }})
        && (match cli_parse_argv({av_rw_pr}) {{ #cliOk(p) -> zedc_bytes_to_str(cli_str(p, 4)) == "$A+0" && zedc_bytes_to_str(cli_str(p, 5)) == "$A", _ -> false }})
        && (match cli_parse_argv({av_rw_bad}) {{ #cliUsageErr(_) -> true, _ -> false }})
    {{ 1 }} else {{ 0 }};

    // 7. `inspect` (escaped JSON + compile-failure enforcement), `targets` matrix, `explain`, `info`, RFC-8259 JSON error, `i64::MIN`.
    local insp_ok = match cli_parse_argv({av_insp}) {{
        #cliOk(p) -> {{
            local r = exec_from_parsed(p, 1, 1, 0, 0, 0, 0, 0, Bytes(), false, 0);
            local r_fail = exec_from_parsed(p, 1, 1, 1, 0, 0, 0, 0, Bytes(), false, 0);
            local r_dev_fail = match cli_parse_argv({av_dev}) {{
                #cliOk(pd) -> exec_from_parsed(pd, 1, 1, 1, 0, 0, 0, 0, Bytes(), false, 0),
                _ -> CliResponse(exit_code: 2, wants_json: false, stdout: "", stderr: ""),
            }};
            local r_esc = match cli_parse_argv({av_insp_esc}) {{
                #cliOk(pe) -> exec_from_parsed(pe, 1, 1, 0, 0, 0, 0, 0, Bytes(), false, 0),
                _ -> CliResponse(exit_code: 2, wants_json: false, stdout: "", stderr: ""),
            }};
            if r.exit_code == 0 && r.stdout == "{{\"schema\":\"zedc.inspect.v1\",\"emit\":\"clif\",\"file\":\"a.zed\"}}"
                && r_fail.exit_code == 1 && r_dev_fail.exit_code == 1
                && r_esc.exit_code == 0 && r_esc.stdout == "{{\"schema\":\"zedc.inspect.v1\",\"emit\":\"clif\",\"file\":\"a\\\"b\\\\c.zed\"}}"
            {{ 1 }} else {{ 0 }}
        }},
        _ -> 0,
    }};
    local targets_ok = {{
        local t_ok = match cli_parse_argv({av_tgt_cpu}) {{ #cliOk(p) -> exec_from_parsed(p, 0, 0, 0, 0, 0, 0, 0, Bytes(), false, 0), _ -> CliResponse(exit_code: 2, wants_json: false, stdout: "", stderr: "") }};
        local t_g = match cli_parse_argv({av_tgt_gpu_bad}) {{ #cliOk(p) -> exec_from_parsed(p, 0, 0, 0, 0, 0, 0, 0, Bytes(), false, 0), _ -> CliResponse(exit_code: 2, wants_json: false, stdout: "", stderr: "") }};
        local t_w = match cli_parse_argv({av_tgt_wasm_bad}) {{ #cliOk(p) -> exec_from_parsed(p, 0, 0, 0, 0, 0, 0, 0, Bytes(), false, 0), _ -> CliResponse(exit_code: 2, wants_json: false, stdout: "", stderr: "") }};
        local t_m = match cli_parse_argv({av_tgt_mcu_bad}) {{ #cliOk(p) -> exec_from_parsed(p, 0, 0, 0, 0, 0, 0, 0, Bytes(), false, 0), _ -> CliResponse(exit_code: 2, wants_json: false, stdout: "", stderr: "") }};
        local t_oob = zedc_execute(CliExecInput(
            cmd_id: 16, file_path: Bytes(), output_path: Bytes(), json: true, diag_format: 0, check_flag: true, repin_flag: false,
            deny_warnings: false, remark_filter: 0, emit_kind: 1, target_id: 99, backend_id: -1, expect_hash: Bytes(), actual_hash: Bytes(),
            unit_count: 0, max_check_exec: 0, error_count: 0, warning_count: 0, remark_count: 0, pin_count: 0, pin_mismatches: 0,
            elf_bytes: 0, stripped: true, dwarf_lines: 0, fmt_changed: false, rule_id: Bytes(), cost_violations: 0,
        ));
        if t_ok.exit_code == 0 && t_ok.stdout == "{{\"schema\":\"zedc.target_check.v1\",\"ready\":true,\"target\":\"cpu\",\"backend\":\"cranelift\",\"lifecycle\":\"release\"}}"
            && t_g.exit_code == 1 && t_g.stderr == "{{\"schema\":\"zedc.target_check.v1\",\"ready\":false,\"target\":\"gpu\",\"backend\":\"cranelift\",\"reason\":\"incompatible target/backend pair\"}}"
            && t_w.exit_code == 1 && t_m.exit_code == 1 && t_oob.exit_code == 2
        {{ 1 }} else {{ 0 }}
    }};
    local insp_bad = match cli_parse_argv({av_insp_bad}) {{ #cliUsageErr(_) -> 1, _ -> 0 }};
    local exp_info_ok = match cli_parse_argv({av_info}) {{
        #cliOk(p) -> {{
            local r_i = exec_from_parsed(p, 0, 0, 0, 0, 0, 0, 0, Bytes(), false, 0);
            local r_e = match cli_parse_argv({av_exp}) {{
                #cliOk(pe) -> exec_from_parsed(pe, 0, 0, 0, 0, 0, 0, 0, Bytes(), false, 0),
                _ -> CliResponse(exit_code: 2, wants_json: false, stdout: "", stderr: ""),
            }};
            if r_i.exit_code == 0 && r_i.stdout == "zedc 0.1.0" && r_e.exit_code == 0 && len(r_e.stdout) > 30 {{ 1 }} else {{ 0 }}
        }},
        _ -> 0,
    }};
    local unk_cmd = match cli_parse_argv({av_unk_cmd}) {{ #cliUsageErr(_) -> 1, _ -> 0 }};
    local unk_flag = match cli_parse_argv({av_unk_flag}) {{ #cliUsageErr(_) -> 1, _ -> 0 }};
    local json_err_ok = if zedc_format_json_error_bytes({b_json_err}) == "{{\"schema\":\"zedc.error.v1\",\"error\":\"bad \\\"x\\\"\\\\y\\n\\b\\f\\u0001\"}}"
        && zedc_int_to_dec(-9223372036854775807 - 1) == "-9223372036854775808"
    {{ 1 }} else {{ 0 }};

    [
        if all_19_ok.ok {{ 1 }} else {{ 0 }}, fmt_shorthand_ok, chk_p13, bld_ok, bld_no_out,
        pin_chk_ok, pin_conflict, edit_ok, edit_flags_ok, rewrite_flags_ok,
        insp_ok, targets_ok, insp_bad, exp_info_ok, unk_cmd, unk_flag, json_err_ok,
    ]
}};
"#
    );
    assert_4way(
        "r8_driver_port_cli_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

#[test]
fn r8_driver_port_multiunit_workspace_link_jit_and_aot_parity() -> TestRes {
    let dir = temp_dir("ws8")?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("pins.zed"),
        read_rel("zed/compiler/driver/pins.zed")?,
    )?;
    fs::write(
        dir.join("cost.zed"),
        read_rel("zed/compiler/driver/cost.zed")?,
    )?;
    fs::write(
        dir.join("graph.zed"),
        read_rel("zed/compiler/driver/graph.zed")?,
    )?;
    fs::write(
        dir.join("dag.zed"),
        read_rel("zed/compiler/driver/dag.zed")?,
    )?;
    fs::write(dir.join("driver.zed"), read_rel("zed/compiler/driver.zed")?)?;
    fs::write(
        dir.join("args.zed"),
        read_rel("zed/compiler/zedc/args.zed")?,
    )?;
    fs::write(dir.join("zedc.zed"), read_rel("zed/compiler/zedc.zed")?)?;

    let ws_argv = zed_argv(&["zedc", "--check", "--format=main.zed"]);
    let main_path = dir.join("main.zed");
    fs::write(
        &main_path,
        format!(
            r#"
import pins.{{b3_hash_raw_bytes_hex, drv_cap_fs, drv_verify_grants_topo}};
import cost.{{cost_check_pipeline, cost_default_compiler_specs, remark_filter_parse}};
import graph.{{graph_analyze_imports}};
import dag.{{DagUnitInput, dag_apply_edit, dag_init_from_topo}};
import driver.{{driver_compute_exit_code, driver_default_config}};
import args.{{cli_flag, cli_parse_argv, cli_str}};
import zedc.{{CliExecInput, zedc_execute}};

main() -> int = {{
    local h_ok = if b3_hash_raw_bytes_hex(Bytes(97, 98, 99)) == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85" {{ 10 }} else {{ 0 }};
    local c_ok = if cost_check_pipeline(cost_default_compiler_specs(), true, false).len == 0 {{ 10 }} else {{ 0 }};

    local dag_ok = match graph_analyze_imports(3, [(1, 0), (2, 1)]) {{
        #graphAcyclic(tg) -> {{
            local grants = match drv_verify_grants_topo(3, tg.topo_order, tg.fwd_adj, [drv_cap_fs(), 0, 0], [drv_cap_fs(), drv_cap_fs(), drv_cap_fs()]) {{
                #grantsOk(_) -> 5,
                _ -> 0,
            }};
            local units = [
                DagUnitInput(unit_id: 0, iface_lo: 10, iface_hi: 11, body_lo: 20, body_hi: 21, reexports_deps: true),
                DagUnitInput(unit_id: 1, iface_lo: 12, iface_hi: 13, body_lo: 22, body_hi: 23, reexports_deps: true),
                DagUnitInput(unit_id: 2, iface_lo: 14, iface_hi: 15, body_lo: 24, body_hi: 25, reexports_deps: false),
            ];
            local cut = match dag_init_from_topo(3, tg.topo_order, tg.topo_rank, tg.fwd_adj, tg.rev_adj, units) {{
                #dagOk(d0) -> match dag_apply_edit(d0, 0, 10, 11, 99, 100) {{
                    #editOk(rep) -> if rep.checked_units.len == 1 && rep.early_cutoff {{ 5 }} else {{ 0 }},
                    _ -> 0,
                }},
                _ -> 0,
            }};
            grants + cut
        }},
        _ -> 0,
    }};

    local rf = remark_filter_parse("reactive") else #invalidRemarkFilter -> 0;
    local cfg = driver_default_config() with {{ deny_warnings = true, remark_filter = rf }};
    local drv_ok = if driver_compute_exit_code(cfg, 0, 0, 3, 0, 0, 0, false) == 0 {{ 6 }} else {{ 0 }};

    local cli_ok = match cli_parse_argv({ws_argv}) {{
        #cliOk(p) -> {{
            local resp = zedc_execute(CliExecInput(
                cmd_id: p.cmd_id, file_path: cli_str(p, 0), output_path: Bytes(), json: false, diag_format: 0,
                check_flag: cli_flag(p.flags, 64), repin_flag: false, deny_warnings: false, remark_filter: 0,
                emit_kind: 1, target_id: -1, backend_id: -1, expect_hash: Bytes(), actual_hash: Bytes(),
                unit_count: 3, max_check_exec: 1, error_count: 0, warning_count: 0, remark_count: 0,
                pin_count: 0, pin_mismatches: 0, elf_bytes: 0, stripped: true, dwarf_lines: 0,
                fmt_changed: false, rule_id: Bytes(), cost_violations: 0,
            ));
            if resp.exit_code == 0 {{ 6 }} else {{ 0 }}
        }},
        _ -> 0,
    }};

    h_ok + c_ok + dag_ok + drv_ok + cli_ok
}};
"#
        ),
    )?;

    let ws = compile_workspace_file(&main_path, PackageConfig::default())?;
    assert!(
        !ws.has_errors() && ws.unit_count() >= 8,
        "8-unit workspace compile errors:\n{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );

    let jit_run = run_workspace_jit(
        &main_path,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_run.canonical, "int:42");
    assert_eq!(jit_run.live_objects, 0);

    let aot_bin = dir.join("zed_driver_port_ws_aot");
    let aot_rep = build_workspace_aot(
        &main_path,
        PackageConfig::default(),
        &BuildConfig::new(&aot_bin),
    )?;
    let elf_bytes = fs::read(&aot_rep.binary.path)?;
    audit_elf_strict("r8_driver_port_8unit_ws", &elf_bytes)?;
    eprintln!(
        "[r8_driver_port] 8-unit linked stripped AOT ELF: {} bytes",
        elf_bytes.len()
    );

    let out = Command::new(&aot_rep.binary.path).output()?;
    assert!(out.status.success(), "AOT binary failed: {:?}", out);
    assert_eq!(String::from_utf8(out.stdout)?.trim(), "int:42");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
