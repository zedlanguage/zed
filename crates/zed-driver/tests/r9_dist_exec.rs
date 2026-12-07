//! End-to-end verification of the pure-Zed distributed & heterogeneous execution
//! runtime (`R9-02b/dist-exec`):
//! - `zed/backend/dist_exec/unit_cache.zed` (`UnitImage` cache, 3-field keys, GC, O(1) probe)
//! - `zed/backend/dist_exec/closure_ship.zed` (BLAKE3-256, Phase-1 `WantHashes`, Phase-2 `codec_bin`)
//! - `zed/backend/dist_exec/verify_pipe.zed` (5-check fail-closed ZIR/RC/TraceOrder/capability/secrecy verifier)
//! - `zed/backend/dist_exec/frontier_sched.zed` (Naiad pointstamp & hyperplane wave scheduler, `1==2==4==8`)
//! - `zed/backend/dist_exec.zed` (worker session state machine, export policy, cluster invariance)

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    check_standalone_elf, emit_module_object, find_disallowed_symbols, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source, format_source, format_word_surface, inspect_elf64, verify_differential,
};
use zed_hash::Hasher;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const MODULE_PATHS: [&str; 6] = [
    "zed/backend/dist_exec/unit_cache.zed",
    "zed/backend/dist_exec/closure_ship.zed",
    "zed/backend/dist_exec/verify_pipe.zed",
    "zed/backend/dist_exec/frontier_sched.zed",
    "zed/backend/dist_exec.zed",
    "zed/backend/dist_exec/session_verify.zed",
];

// Shared combined-bundle scaling driver verified both here (4-way parity) and
// in `r9_dist_exec_scaling.rs` (hardware-PMU 1x -> 8x).
const SHIP_VERIFY_BENCH_DRIVER: &str = r#"
dist_bench_ship_and_verify(n: int) -> int = {
    local built = loop {
        initial i = 0;
        initial hashes: [int] = [];
        initial offs: [int] = [0];
        initial tgts: [int] = [];
        initial roots: [int] = [];
        initial have: [int] = [];
        while i < n;
        hashes' = hashes.push(100000 + i);
        local is_root = (i mod 4) == 0;
        roots' = if is_root { roots.push(i) } else { roots };
        have' = if (i mod 4) == 3 { have.push(100000 + i) } else { have };
        local has_child = (i mod 4) < 3 && (i + 1) < n;
        tgts' = if has_child { tgts.push(i + 1) } else { tgts };
        offs' = offs.push(if has_child { tgts.len + 1 } else { tgts.len });
        i' = i + 1;
    };
    local empty_m: [int] = [];
    local missing = match ship_want_missing_ids(
        built.roots,
        built.hashes,
        built.offs,
        built.tgts,
        built.have,
    ) {
        #malformedClosureGraph -> empty_m,
        ms -> ms,
    };
    local st = loop {
        initial k = 0;
        initial ok = missing.len > 0;
        initial total_bytes = 0;
        initial cache = unit_cache_new();
        while k < missing.len && ok;
        local cid = missing[k] else #outOfBounds -> 0;
        local use_tier1 = (cid mod 2) == 0;
        local ckind = if use_tier1 { 1 } else { 2 };
        local cwords = if use_tier1 {
            [3, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 2]
        } else {
            [2, 2, 2, 1, 1, 0, 1, -1]
        };
        local frame = ship_encode_closure_frame(
            16,
            false,
            false,
            10,
            9001,
            4,
            [3, 5, 8, 5, 9],
            [1, 0, 1, 0, 1],
            [-1, 0, 0, 2, 2],
            [-1, -1, -1, -1, -1],
            ckind,
            cwords,
        );
        local vres = match ship_verify_frame_hash(frame) {
            #ok -> match ship_decode_closure_frame(frame) {
                #corruptClosure -> -1,
                dec -> if dec.target_hint != 10 || dec.abi_hash != 9001 {
                    -10
                } else {
                    local actual = dist_blake3_u8(dec.payload_bytes);
                    match verify_decoded_closure(
                        actual,
                        dec.claimed_hash,
                        dec.payload_bytes.len,
                        dec.grant_mask,
                        48,
                        dec.is_cryptosafe,
                        dec.has_secret,
                        10,
                        dec.result_node,
                        dec.node_ops,
                        dec.node_reprs,
                        dec.node_in0,
                        dec.node_in1,
                        dec.cert_kind,
                        dec.cert_words,
                    ) {
                        #hashMismatch -> -2,
                        #corruptClosure -> -3,
                        #invalidZirOrRc -> -4,
                        #invalidTraceOrder -> -5,
                        #grantEscalationDenied -> -6,
                        #secretExportDenied -> -7,
                        vc -> vc.hash_w0,
                    }
                },
            },
            #corruptClosure -> -8,
            #hashMismatch -> -9,
        };
        local next_cache = if vres >= 0 {
            local key = UnitCacheKey(
                closure_hash: 100000 + cid,
                target_profile_id: 10,
                rt_abi_hash: 9001,
            );
            match unit_cache_insert(cache, key, frame.len, 0, 16) {
                #invalidUnitImage -> cache,
                pair -> pair[0],
            }
        } else {
            cache
        };
        ok' = vres >= 0;
        total_bytes' = total_bytes + frame.len;
        cache' = next_cache;
        k' = k + 1;
    };
    if st.ok && st.cache.entries.len == missing.len && st.total_bytes > 0 {
        st.cache.entries.len + st.total_bytes
    } else {
        -1
    }
};
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_dist_exec_{tag_name}_{}_{}",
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

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(path)?)
}

fn load_combined_source() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in MODULE_PATHS {
        out.push_str(&read_zed_file(rel)?);
        out.push('\n');
    }
    Ok(out)
}

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "[{name}] parse errors: {:?}",
        parsed.errors
    );
    let fmt1 = format_source(name, src)?;
    let fmt2 = format_source(name, &fmt1.formatted)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{name}] formatter not idempotent"
    );
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] zed-check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn verify_four_way_and_elf_audit(
    tag_name: &str,
    src: &str,
    expected_canonical: &str,
    expected_surface: &str,
) -> TestRes {
    let unit = compile_checked_default(&format!("{tag_name}.zed"), src)?;
    let rep = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1, "[{tag_name}] duplicated check");
    assert_eq!(
        rep.kernel_canonical, expected_canonical,
        "[{tag_name}] kernel"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, expected_canonical,
        "[{tag_name}] pre-PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected_canonical,
        "[{tag_name}] post-PE"
    );
    assert_eq!(rep.aot_canonical, expected_canonical, "[{tag_name}] AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag_name}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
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

    let tmp = TempDirGuard::new(tag_name)?;
    let exe_path = tmp.path().join(tag_name);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&linked.path)?;

    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(summary.total_bytes < MAX_STANDALONE_AOT_BYTES);
    let disallowed = find_disallowed_symbols(&elf_bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        disallowed.is_empty(),
        "[{tag_name}] disallowed symbols leaked: {disallowed:?}"
    );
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
                "[{tag_name}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag_name}] AOT run failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected_canonical);

    // Confirm zero live heap objects in JIT execution.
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
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = jit.call_entry_owned(&mut ctx)?;
    let surf = {
        let w = res.as_ref(&ctx.heap)?;
        format_word_surface(&ctx, w, &unit.interner)
    };
    ctx.heap.release(res)?;
    assert_eq!(surf, expected_surface);
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag_name}] heap leak");
    eprintln!(
        "[r9_dist_exec] 4-way + ELF OK: {tag_name} ({} B < 1 MB, 0 compiler syms, live=0)",
        summary.total_bytes
    );
    Ok(())
}

fn digest_words_le(bytes: &[u8; 32]) -> [u32; 8] {
    let mut words = [0_u32; 8];
    for (idx, chunk) in bytes.as_chunks::<4>().0.iter().enumerate() {
        words[idx] = u32::from_le_bytes(*chunk);
    }
    words
}

#[test]
fn r9_dist_exec_all_five_modules_parse_format_loc_and_check_cleanly() -> TestRes {
    let mut prefix = String::new();
    for (idx, rel) in MODULE_PATHS.iter().enumerate() {
        let src = read_zed_file(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC budget ({loc} lines)");
        if idx < 5 {
            let _ = compile_checked_default(rel, &src)?;
            prefix.push_str(&src);
            prefix.push('\n');
        } else {
            let with_prefix = format!("{prefix}{src}\n");
            let _ = compile_checked_default(rel, &with_prefix)?;
        }
    }
    let combined = load_combined_source()?;
    let _ = compile_checked_default("dist_exec_combined.zed", &combined)?;
    Ok(())
}

#[test]
fn r9_dist_exec_unit_cache_four_way_parity_and_gc() -> TestRes {
    let base = read_zed_file("zed/backend/dist_exec/unit_cache.zed")?;
    let src = format!(
        r#"{base}

main() -> int = {{
    local c0 = unit_cache_new();
    local k_cuda = UnitCacheKey(closure_hash: 777, target_profile_id: 10, rt_abi_hash: 9001);
    local k_rocm = UnitCacheKey(closure_hash: 777, target_profile_id: 11, rt_abi_hash: 9001);
    local k_abi2 = UnitCacheKey(closure_hash: 777, target_profile_id: 10, rt_abi_hash: 9002);
    local k_keep = UnitCacheKey(closure_hash: 888, target_profile_id: 14, rt_abi_hash: 9001);

    // Fail-closed invalid inserts (bad target, zero size, bad offset, bad grant_mask).
    local rej_tgt = match unit_cache_insert(c0, UnitCacheKey(closure_hash: 1, target_profile_id: 15, rt_abi_hash: 1), 64, 0, 1) {{
        #invalidUnitImage -> true,
        _ -> false,
    }};
    local rej_sz = match unit_cache_insert(c0, k_cuda, 0, 0, 1) {{
        #invalidUnitImage -> true,
        _ -> false,
    }};
    local rej_off = match unit_cache_insert(c0, k_cuda, 64, 64, 1) {{
        #invalidUnitImage -> true,
        _ -> false,
    }};
    local rej_cap = match unit_cache_insert(c0, k_cuda, 64, 0, 64) {{
        #invalidUnitImage -> true,
        _ -> false,
    }};

    local ins1 = match unit_cache_insert(c0, k_cuda, 512, 16, 16) {{
        #invalidUnitImage -> (c0, -1),
        pair -> pair,
    }};
    local ins2 = match unit_cache_insert(ins1[0], k_rocm, 640, 32, 16) {{
        #invalidUnitImage -> (ins1[0], -1),
        pair -> pair,
    }};
    local ins3 = match unit_cache_insert(ins2[0], k_keep, 1024, 0, 40) {{
        #invalidUnitImage -> (ins2[0], -1),
        pair -> pair,
    }};

    // Exact 3-field equality: same closure_hash with different rt_abi_hash misses.
    local l_miss = unit_cache_lookup(ins3[0], k_abi2);
    local miss_ok = match l_miss[1] {{ #miss -> true, _ -> false }};
    local l_hit = unit_cache_lookup(l_miss[0], k_cuda);
    local hit_ok = match l_hit[1] {{
        #hit(id, cb, eo, gm) -> id == 0 && cb == 512 && eo == 16 && gm == 16,
        #miss -> false,
    }};
    local l_rocm = unit_cache_lookup(l_hit[0], k_rocm);
    local rocm_ok = match l_rocm[1] {{
        #hit(id, cb, _, _) -> id == 1 && cb == 640,
        #miss -> false,
    }};

    // Explicit deterministic GC: retain only closure_hash 888 -> drops both 777 entries.
    local c_gc = unit_cache_gc_retain(l_rocm[0], [888]);
    local gc_ok = unit_cache_len(c_gc) == 1
        && c_gc.evictions == 2
        && !unit_cache_contains(c_gc, k_cuda)
        && !unit_cache_contains(c_gc, k_rocm)
        && unit_cache_contains(c_gc, k_keep);

    // O(1) flat open-addressed warm lookup table.
    local flat_ok = match unit_flat_table_build(64, 32) {{
        #tableFull -> false,
        tbl -> unit_flat_table_lookup_o1(tbl, 17, 10, 9001) == 17
            && unit_flat_table_lookup_o1(tbl, 999, 10, 9001) == -1
            && unit_cache_bench_o1_probe_tbl(tbl, 32) > 0,
    }};

    if rej_tgt && rej_sz && rej_off && rej_cap && miss_ok && hit_ok && rocm_ok && gc_ok && flat_ok
    {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_dist_exec_unit_cache", &src, "int:1", "1")
}

#[test]
fn r9_dist_exec_closure_ship_blake3_rust_parity_and_codec_bin() -> TestRes {
    // Live Rust `zed_hash::Hasher` 3-chunk uneven Merkle-tree reference (2,066 bytes).
    let payload_2048: Vec<u8> = (0_usize..2048).map(|i| (i % 251) as u8).collect();
    let mut rust_h = Hasher::with_domain("");
    rust_h.write_bytes(&payload_2048);
    let rust_digest = rust_h.finish();
    let merkle_w = digest_words_le(rust_digest.as_bytes());

    // Official BLAKE3-256 vectors for "" and "abc" in little-endian u32 words.
    let empty_bytes: [u8; 32] = [
        0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9,
        0x49, 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f,
        0x32, 0x62,
    ];
    let abc_bytes: [u8; 32] = [
        0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33, 0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d,
        0xb5, 0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03, 0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd,
        0x9d, 0x85,
    ];
    let empty_w = digest_words_le(&empty_bytes);
    let abc_w = digest_words_le(&abc_bytes);

    let base = read_zed_file("zed/backend/dist_exec/closure_ship.zed")?;
    let src = format!(
        r#"{base}

main() -> int = {{
    local h_empty = dist_blake3_u8([]);
    local h_abc = dist_blake3_u8([97, 98, 99]);
    local buf_merkle = loop {{
        initial i = 0;
        initial out: [int] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8, 0, 0, 0, 0, 0, 0];
        while i < 2048;
        out' = out.push(i mod 251);
        i' = i + 1;
    }}.out;
    local h_merkle = dist_blake3_u8(buf_merkle);

    local b3_ok = dist_blake3_eq(h_empty, [{e0}, {e1}, {e2}, {e3}, {e4}, {e5}, {e6}, {e7}])
        && dist_blake3_eq(h_abc, [{a0}, {a1}, {a2}, {a3}, {a4}, {a5}, {a6}, {a7}])
        && dist_blake3_eq(h_merkle, [{m0}, {m1}, {m2}, {m3}, {m4}, {m5}, {m6}, {m7}]);

    // Phase-1 transitive WantHashes: 0 -> [1, 2], 1 -> [3], 2 -> [3], 3 -> [].
    local hashes = [100, 200, 300, 400];
    local offs = [0, 2, 3, 4, 4];
    local tgts = [1, 2, 3, 3];
    local p1_cold = match ship_want_missing_ids([0], hashes, offs, tgts, []) {{
        #malformedClosureGraph -> false,
        ms -> ms.len == 4,
    }};
    local p1_partial = match ship_want_missing_ids([0], hashes, offs, tgts, [200, 400]) {{
        #malformedClosureGraph -> false,
        ms -> ms.len == 2,
    }};
    local p1_warm = match ship_want_missing_ids([0], hashes, offs, tgts, [100, 200, 300, 400]) {{
        #malformedClosureGraph -> false,
        ms -> ms.len == 0,
    }};
    local p1_ok = p1_cold && p1_partial && p1_warm;

    // Phase-2 canonical codec_bin round-trip + tamper/corruption rejection.
    local frame = ship_encode_closure_frame(
        16,
        false,
        false,
        10,
        9001,
        2,
        [0, 0, 1],
        [0, 0, 0],
        [-1, -1, 0],
        [-1, -1, 1],
        2,
        [2, 1, 2, 1, 1, -1],
    );
    local hash_ok = match ship_verify_frame_hash(frame) {{ #ok -> true, _ -> false }};
    local dec_ok = match ship_decode_closure_frame(frame) {{
        #corruptClosure -> false,
        d -> d.node_count == 3
            && d.result_node == 2
            && d.grant_mask == 16
            && d.abi_hash == 9001
            && !d.is_cryptosafe
            && !d.has_secret
            && d.cert_kind == 2
            && (d.node_in0[0] else #outOfBounds -> 0) == -1
            && (d.cert_words[5] else #outOfBounds -> 0) == -1,
    }};

    // Flipping payload byte triggers #hashMismatch before inner decode.
    local last_i = frame.len - 1;
    local flipped_payload = frame.set(last_i, bitXor(frame[last_i] else #outOfBounds -> 0, 1)) else #outOfBounds -> frame;
    local tamper_p = match ship_verify_frame_hash(flipped_payload) {{ #hashMismatch -> true, _ -> false }};

    // Flipping claimed hash byte triggers #hashMismatch.
    local flipped_hash = frame.set(8, bitXor(frame[8] else #outOfBounds -> 0, 1)) else #outOfBounds -> frame;
    local tamper_h = match ship_verify_frame_hash(flipped_hash) {{ #hashMismatch -> true, _ -> false }};

    // Bad magic, trailing byte, and truncated frame trigger #corruptClosure.
    local bad_magic = frame.set(0, 88) else #outOfBounds -> frame;
    local trailing = frame.push(0);
    local trunc = frame.slice(0, 30);
    local corr_ok = match ship_decode_closure_frame(bad_magic) {{ #corruptClosure -> true, _ -> false }}
        && match ship_decode_closure_frame(trailing) {{ #corruptClosure -> true, _ -> false }}
        && match ship_decode_closure_frame(trunc) {{ #corruptClosure -> true, _ -> false }};

    if b3_ok && p1_ok && hash_ok && dec_ok && tamper_p && tamper_h && corr_ok {{ 1 }} else {{ 0 }}
}};
"#,
        e0 = empty_w[0],
        e1 = empty_w[1],
        e2 = empty_w[2],
        e3 = empty_w[3],
        e4 = empty_w[4],
        e5 = empty_w[5],
        e6 = empty_w[6],
        e7 = empty_w[7],
        a0 = abc_w[0],
        a1 = abc_w[1],
        a2 = abc_w[2],
        a3 = abc_w[3],
        a4 = abc_w[4],
        a5 = abc_w[5],
        a6 = abc_w[6],
        a7 = abc_w[7],
        m0 = merkle_w[0],
        m1 = merkle_w[1],
        m2 = merkle_w[2],
        m3 = merkle_w[3],
        m4 = merkle_w[4],
        m5 = merkle_w[5],
        m6 = merkle_w[6],
        m7 = merkle_w[7],
    );
    verify_four_way_and_elf_audit("r9_dist_exec_closure_ship", &src, "int:1", "1")
}

#[test]
fn r9_dist_exec_verify_pipe_all_five_checks_and_fail_closed_rejections() -> TestRes {
    let base = read_zed_file("zed/backend/dist_exec/verify_pipe.zed")?;
    let src = format!(
        r#"{base}

main() -> int = {{
    local h_ok = [11, 22, 33, 44, 55, 66, 77, 88];
    local h_bad = [11, 22, 33, 44, 55, 66, 77, 89];

    // Valid Perceus RC sequence: Alloc(0) -> Dup(0) -> Borrow(0) -> Consume(0) -> Reuse(0)->4 -> Return(4).
    local ops_rc = [3, 4, 5, 6, 8, 9];
    local rep_rc = [1, 1, 0, 0, 1, 1];
    local in0_rc = [-1, 0, 0, 0, 0, 4];
    local in1_rc = [-1, -1, -1, -1, -1, -1];
    local cert_t1 = [3, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 2];
    local plen_rc = 36 + 6 * 16 + 12 * 4;

    local pass_t1 = match verify_decoded_closure(
        h_ok, h_ok, plen_rc, 16, 48, false, false, 10, 5,
        ops_rc, rep_rc, in0_rc, in1_rc, 1, cert_t1,
    ) {{
        #hashMismatch -> false,
        #corruptClosure -> false,
        #invalidZirOrRc -> false,
        #invalidTraceOrder -> false,
        #grantEscalationDenied -> false,
        #secretExportDenied -> false,
        vc -> vc.hash_w0 == 11 && vc.node_count == 6 && vc.cert_kind == 1,
    }};

    // Valid Tier-2/3 affine hyperplane cert + @cryptosafe/#secret allowed ONLY on local CPU (target 1).
    local ops_sc = [0, 0, 1, 9];
    local rep_sc = [0, 0, 0, 0];
    local in0_sc = [-1, -1, 0, 2];
    local in1_sc = [-1, -1, 1, -1];
    local cert_t2 = [2, 2, 2, 1, 1, 0, 1, -1];
    local plen_sc = 36 + 4 * 16 + 8 * 4;
    local pass_cpu_secret = match verify_decoded_closure(
        h_ok, h_ok, plen_sc, 8, 63, true, true, 1, 3,
        ops_sc, rep_sc, in0_sc, in1_sc, 2, cert_t2,
    ) {{
        #hashMismatch -> false,
        #corruptClosure -> false,
        #invalidZirOrRc -> false,
        #invalidTraceOrder -> false,
        #grantEscalationDenied -> false,
        #secretExportDenied -> false,
        vc -> vc.is_cryptosafe && vc.has_secret && vc.target_id == 1,
    }};

    // Check 1: BLAKE3 hash mismatch -> #hashMismatch.
    local rej_hash = match verify_decoded_closure(
        h_ok, h_bad, plen_rc, 16, 48, false, false, 10, 5,
        ops_rc, rep_rc, in0_rc, in1_rc, 1, cert_t1,
    ) {{ #hashMismatch -> true, _ -> false }};

    // Check 2: payload bounds / anti-OOM violation -> #corruptClosure.
    local rej_wire = match verify_decoded_closure(
        h_ok, h_ok, plen_rc + 4, 16, 48, false, false, 10, 5,
        ops_rc, rep_rc, in0_rc, in1_rc, 1, cert_t1,
    ) {{ #corruptClosure -> true, _ -> false }};

    // Check 3: DAG cycle, use-after-consume, double-free, heap leak, non-unique reuse -> #invalidZirOrRc.
    local rej_cycle = match verify_zir_and_rc([0, 1], [0, 0], [-1, 1], [-1, 0], 1) {{
        #invalidZirOrRc -> true, _ -> false,
    }};
    local rej_uaf = match verify_zir_and_rc([3, 6, 5], [1, 0, 0], [-1, 0, 0], [-1, -1, -1], 2) {{
        #invalidZirOrRc -> true, _ -> false,
    }};
    local rej_dfree = match verify_zir_and_rc([3, 7, 7], [1, 0, 0], [-1, 0, 0], [-1, -1, -1], 2) {{
        #invalidZirOrRc -> true, _ -> false,
    }};
    local rej_leak = match verify_zir_and_rc([3, 5, 0], [1, 0, 0], [-1, 0, -1], [-1, -1, -1], 2) {{
        #invalidZirOrRc -> true, _ -> false,
    }};
    local rej_reuse2 = match verify_zir_and_rc([3, 4, 8, 9], [1, 1, 1, 1], [-1, 0, 0, 2], [-1, -1, -1, -1], 3) {{
        #invalidZirOrRc -> true, _ -> false,
    }};

    // Check 4: Tier-1 order regression, Tier-2/3 non-positive dot, unknown cert_kind -> #invalidTraceOrder.
    local rej_t1 = match verify_trace_order_cert(1, [2, 1, 1, 0, 0, 5, 0, 1]) {{
        #invalidTraceOrder -> true, _ -> false,
    }};
    local rej_t2 = match verify_trace_order_cert(2, [2, 1, 1, 1, 1, -1]) {{
        #invalidTraceOrder -> true, _ -> false,
    }};
    local rej_ck = match verify_trace_order_cert(9, [1, 0, 0, 0]) {{
        #invalidTraceOrder -> true, _ -> false,
    }};

    // Check 5: capability escalation -> #grantEscalationDenied; @cryptosafe / #secret -> #secretExportDenied.
    local rej_cap = match verify_decoded_closure(
        h_ok, h_ok, plen_sc, 18, 16, false, false, 10, 3,
        ops_sc, rep_sc, in0_sc, in1_sc, 2, cert_t2,
    ) {{ #grantEscalationDenied -> true, _ -> false }};
    local rej_crypto_gpu = match verify_decoded_closure(
        h_ok, h_ok, plen_sc, 16, 16, true, false, 10, 3,
        ops_sc, rep_sc, in0_sc, in1_sc, 2, cert_t2,
    ) {{ #secretExportDenied -> true, _ -> false }};
    local rej_secret_cluster = match verify_decoded_closure(
        h_ok, h_ok, plen_sc, 32, 40, false, true, 14, 3,
        ops_sc, rep_sc, in0_sc, in1_sc, 2, cert_t2,
    ) {{ #secretExportDenied -> true, _ -> false }};

    if pass_t1 && pass_cpu_secret && rej_hash && rej_wire
        && rej_cycle && rej_uaf && rej_dfree && rej_leak && rej_reuse2
        && rej_t1 && rej_t2 && rej_ck && rej_cap && rej_crypto_gpu && rej_secret_cluster
    {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_dist_exec_verify_pipe", &src, "int:1", "1")
}

#[test]
fn r9_dist_exec_frontier_sched_four_way_and_device_invariance() -> TestRes {
    let base = read_zed_file("zed/backend/dist_exec/frontier_sched.zed")?;
    let src = format!(
        r#"{base}

main() -> int = {{
    local rk_ok = match sched_compute_hyperplane_rank([2, 1], [3, 2]) {{
        8 -> true,
        _ -> false,
    }};
    local rk_bad = match sched_compute_hyperplane_rank([2, 1], [3]) {{
        #invalidTaskGraph -> true,
        _ -> false,
    }};

    // Shuffled 8-task, 3-wave antichain DAG across epochs 0..=1.
    local tasks = [
        WaveTask(task_id: 10, epoch: 1, loop_iter: 0, rank: 4, payload_val: 19, cert_verified: true),
        WaveTask(task_id: 11, epoch: 0, loop_iter: 0, rank: 0, payload_val: 3, cert_verified: true),
        WaveTask(task_id: 12, epoch: 0, loop_iter: 1, rank: 2, payload_val: 7, cert_verified: true),
        WaveTask(task_id: 13, epoch: 0, loop_iter: 0, rank: 0, payload_val: 5, cert_verified: true),
        WaveTask(task_id: 14, epoch: 1, loop_iter: 0, rank: 4, payload_val: 23, cert_verified: true),
        WaveTask(task_id: 15, epoch: 0, loop_iter: 1, rank: 2, payload_val: 11, cert_verified: true),
        WaveTask(task_id: 16, epoch: 0, loop_iter: 1, rank: 2, payload_val: 13, cert_verified: true),
        WaveTask(task_id: 17, epoch: 0, loop_iter: 0, rank: 0, payload_val: 17, cert_verified: true),
    ];
    local srcs = [1, 3, 7, 2, 5, 6];
    local dsts = [2, 5, 6, 0, 4, 0];

    local r1 = match sched_build_wave_schedule(tasks, srcs, dsts, 1) {{
        #unverifiedBarrier -> -1,
        #frontierRegression -> -1,
        #invalidDeviceCount -> -1,
        #invalidTaskGraph -> -1,
        s -> if s.barriers.len == 2 && s.wave_ranks.len == 3 {{ sched_execute_partition_invariant(s, tasks) }} else {{ -1 }},
    }};
    local r2 = match sched_build_wave_schedule(tasks, srcs, dsts, 2) {{
        #unverifiedBarrier -> -2,
        #frontierRegression -> -2,
        #invalidDeviceCount -> -2,
        #invalidTaskGraph -> -2,
        s -> if s.barriers.len == 2 {{ sched_execute_partition_invariant(s, tasks) }} else {{ -2 }},
    }};
    local r4 = match sched_build_wave_schedule(tasks, srcs, dsts, 4) {{
        #unverifiedBarrier -> -3,
        #frontierRegression -> -3,
        #invalidDeviceCount -> -3,
        #invalidTaskGraph -> -3,
        s -> if s.barriers.len == 2 {{ sched_execute_partition_invariant(s, tasks) }} else {{ -3 }},
    }};
    local r8 = match sched_build_wave_schedule(tasks, srcs, dsts, 8) {{
        #unverifiedBarrier -> -4,
        #frontierRegression -> -4,
        #invalidDeviceCount -> -4,
        #invalidTaskGraph -> -4,
        s -> if s.barriers.len == 2 {{ sched_execute_partition_invariant(s, tasks) }} else {{ -4 }},
    }};
    local inv_ok = r1 > 0 && r1 == r2 && r2 == r4 && r4 == r8;

    // Fail-closed rejections: unverified barrier, rank/frontier regression, invalid device count.
    local bad_unv = [
        WaveTask(task_id: 1, epoch: 0, loop_iter: 0, rank: 0, payload_val: 1, cert_verified: false),
    ];
    local rej_unv = match sched_build_wave_schedule(bad_unv, [], [], 2) {{
        #unverifiedBarrier -> true, _ -> false,
    }};
    local rej_reg = match sched_build_wave_schedule(tasks, [0], [1], 4) {{
        #frontierRegression -> true, _ -> false,
    }};
    local rej_dev = match sched_build_wave_schedule(tasks, srcs, dsts, 3) {{
        #invalidDeviceCount -> true, _ -> false,
    }};

    // Replay trace verification.
    local rep_ok = match sched_verify_replay_trace([0, 0, 2, 2, 4], [false, false, true, false, true]) {{
        #ok -> true, _ -> false,
    }};
    local rep_reg = match sched_verify_replay_trace([0, 2, 1], [false, true, true]) {{
        #frontierRegression -> true, _ -> false,
    }};
    local rep_bar = match sched_verify_replay_trace([0, 2], [false, false]) {{
        #unverifiedBarrier -> true, _ -> false,
    }};

    // Non-vacuous scaling driver smoke assertion.
    local bench_smoke = sched_bench_frontier_waves(32) > 0;

    if rk_ok && rk_bad && inv_ok && rej_unv && rej_reg && rej_dev && rep_ok && rep_reg && rep_bar && bench_smoke
    {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_dist_exec_frontier_sched", &src, "int:1", "1")
}

#[test]
fn r9_dist_exec_facade_session_and_partition_invariance() -> TestRes {
    let cship = read_zed_file("zed/backend/dist_exec/closure_ship.zed")?;
    let vpipe = read_zed_file("zed/backend/dist_exec/verify_pipe.zed")?;
    let base = read_zed_file("zed/backend/dist_exec.zed")?;
    let sver = read_zed_file("zed/backend/dist_exec/session_verify.zed")?;
    let src = format!(
        r#"{cship}
{vpipe}
{base}
{sver}

main() -> int = {{
    // 1. Worker 2-phase session: cold miss reports bytes (installed_count == 0) -> verified install -> warm hit -> GC re-ship.
    local w0 = match dist_worker_new(1, 10, 9001, 16) {{
        #invalidTarget -> DistWorkerState(
            worker_id: -1, target_profile_id: 1, rt_abi_hash: 0, allowed_caps: 0,
            cached_sizes: Map(), cached_count: 0, total_bytes_received: 0,
            warm_hits: 0, cold_misses: 0, gc_evictions: 0,
        ),
        #invalidCaps -> DistWorkerState(
            worker_id: -1, target_profile_id: 1, rt_abi_hash: 0, allowed_caps: 0,
            cached_sizes: Map(), cached_count: 0, total_bytes_received: 0,
            warm_hits: 0, cold_misses: 0, gc_evictions: 0,
        ),
        st -> st,
    }};
    local f1 = ship_encode_closure_frame(
        16, false, false, 10, 9001, 3,
        [0, 0, 1, 9], [0, 0, 0, 0], [-1, -1, 0, 2], [-1, -1, 1, -1],
        2, [2, 1, 2, 1, 1, 0],
    );
    local f2 = ship_encode_closure_frame(
        16, false, false, 10, 9001, 4,
        [3, 5, 8, 5, 9], [1, 0, 1, 0, 1], [-1, 0, 0, 2, 2], [-1, -1, -1, -1, -1],
        1, [3, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 2],
    );
    local k1 = ship_closure_key(dist_blake3_u8(f1.slice(44, f1.len)));
    local k2 = ship_closure_key(dist_blake3_u8(f2.slice(44, f2.len)));
    local cold_res = dist_worker_dispatch_session(
        w0, [k1, k2], [240, 360], [16, 16], [false, false], [false, false], 9001,
    );
    local cold_ok = match cold_res {{
        (w_c, sum1) -> sum1.missing_count == 2
            && sum1.bytes_shipped == 600
            && !sum1.warm_hit
            && sum1.installed_count == 0
            && w_c.cached_count == 0,
        _ -> false,
    }};
    local w_i1 = match dist_worker_install_frame(w0, f1) {{ (w, _) -> w, _ -> w0 }};
    local w1 = match dist_worker_install_frame(w_i1, f2) {{ (w, _) -> w, _ -> w_i1 }};
    local warm_res = dist_worker_dispatch_session(
        w1, [k1, k2], [240, 360], [16, 16], [false, false], [false, false], 9001,
    );
    local warm_ok = match warm_res {{
        (w2, sum2) -> sum2.missing_count == 0
            && sum2.bytes_shipped == 0
            && sum2.warm_hit
            && w2.warm_hits == 1
            && w1.cached_count == 2,
        _ -> false,
    }};
    local w2 = match warm_res {{ (w, _) -> w, _ -> w1 }};
    local w_gc = dist_worker_gc_retain(w2, [k1]);
    local gc_res = dist_worker_dispatch_session(
        w_gc, [k1, k2], [240, 360], [16, 16], [false, false], [false, false], 9001,
    );
    local gc_re_ship_ok = match gc_res {{
        (_, sum3) -> w_gc.gc_evictions == 1 && sum3.missing_count == 1 && sum3.bytes_shipped == 360,
        _ -> false,
    }};

    // 2. Policy rejections on worker dispatch: capability escalation & @cryptosafe/#secret offload denied.
    local cap_rej = match dist_worker_dispatch_session(w0, [2001], [128], [32], [false], [false], 9001) {{
        #grantEscalationDenied -> true,
        _ -> false,
    }};
    local sec_rej = match dist_worker_dispatch_session(w0, [2002], [128], [16], [true], [false], 9001) {{
        #secretExportDenied -> true,
        _ -> false,
    }};

    // 3. Bit-exact cluster wave invariance across 1 == 2 == 4 == 8 devices + real device partials.
    local inv_ok = match dist_verify_partition_invariance(
        [11, 22, 33, 44, 55, 66, 77, 88],
        [0, 3, 6, 8],
    ) {{
        #partitionDivergence -> false,
        d -> d > 0,
    }} && dist_wave_device_partials([11, 22, 33, 44, 55, 66, 77, 88], 4).len == 4;

    if cold_ok && warm_ok && gc_re_ship_ok && cap_rej && sec_rej && inv_ok {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_dist_exec_facade", &src, "int:1", "1")
}

#[test]
fn r9_dist_exec_two_phase_ship_verify_cache_end_to_end() -> TestRes {
    let ucache = read_zed_file("zed/backend/dist_exec/unit_cache.zed")?;
    let cship = read_zed_file("zed/backend/dist_exec/closure_ship.zed")?;
    let vpipe = read_zed_file("zed/backend/dist_exec/verify_pipe.zed")?;
    let src = format!(
        r#"{ucache}
{cship}
{vpipe}
{SHIP_VERIFY_BENCH_DRIVER}

main() -> int = {{
    // Full end-to-end Phase-1 WantHashes + Phase-2 BLAKE3/codec_bin + 5-check verify + UnitImageCache install.
    local ship_smoke = dist_bench_ship_and_verify(16) > 0;

    // End-to-end tampered frame fails closed at Check 1 (#hashMismatch).
    local valid_frame = ship_encode_closure_frame(
        16, false, false, 10, 9001, 4,
        [3, 5, 8, 5, 9], [1, 0, 1, 0, 1], [-1, 0, 0, 2, 2], [-1, -1, -1, -1, -1],
        1, [3, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 2],
    );
    local bad_frame = valid_frame.set(valid_frame.len - 1, bitXor(valid_frame[valid_frame.len - 1] else #outOfBounds -> 0, 1)) else #outOfBounds -> valid_frame;
    local wire_hash_rej = match ship_verify_frame_hash(bad_frame) {{ #hashMismatch -> true, _ -> false }};

    // End-to-end signed secret closure to GPU fails closed at Check 5 (#secretExportDenied).
    local secret_frame = ship_encode_closure_frame(
        16, true, true, 10, 9001, 3,
        [0, 0, 1, 9], [0, 0, 0, 0], [-1, -1, 0, 2], [-1, -1, 1, -1],
        2, [2, 1, 2, 1, 1, 0],
    );
    local wire_secret_rej = match ship_verify_frame_hash(secret_frame) {{
        #ok -> match ship_decode_closure_frame(secret_frame) {{
            #corruptClosure -> false,
            dec -> match verify_decoded_closure(
                dist_blake3_u8(dec.payload_bytes), dec.claimed_hash, dec.payload_bytes.len,
                dec.grant_mask, 48, dec.is_cryptosafe, dec.has_secret, 10,
                dec.result_node, dec.node_ops, dec.node_reprs, dec.node_in0, dec.node_in1,
                dec.cert_kind, dec.cert_words,
            ) {{
                #secretExportDenied -> true,
                _ -> false,
            }},
        }},
        _ -> false,
    }};

    if ship_smoke && wire_hash_rej && wire_secret_rej {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_dist_exec_e2e_ship_verify", &src, "int:1", "1")
}
