#![forbid(unsafe_code)]
//! Self-hosted pure-Zed `IntervalSet`, PE folding, and 3-backend lowering
//! verification suite (`R9-04b/interval-sets-selfhost`, `design/05-04 §5c`):
//! 1. Parse, AST-verified idempotent formatting, `<= 500` LOC, `<= 110` cols,
//!    `PortCaps = []`, 0-warning workspace compile, standalone
//!    `CheckConfig::UNIFORM_BLOCKS`, and `TraceOrderCert` `Grade::Proved` across
//!    all 8 new `.zed` modules.
//! 2. Exact Rust-vs-Zed differential parity (`zed-types`/`zed-zir` vs
//!    `zed/compiler/interval_set.zed` vs `zed/bootstrap_full/compiler/interval_set.zed`)
//!    for Luke's `text_escape_needed` (`-10..=70000`, `i64::MIN`, `i64::MAX`),
//!    all 6 strategies, binary `ZEDIS\x01\x00\x00` codec, set algebra, PE folding
//!    with P0-1 atom-bubbling guard, and `@cryptosafe` zero-shift CT exclusion.
//! 3. Live x86-64 hardware execution and `/usr/bin/objdump` audit across all 6
//!    emitters (proving zero branches, zero `.rodata`, and zero shifts in CT mode).
//! 4. Exact 4-byte AArch64 instruction decoding and simulation across all 6
//!    emitters (proving `MSR DIT`, `CSEL`, `EOR` wipe, and zero shifts/loads/branches).
//! 5. Live V8 `/usr/bin/node` validation and execution of all 6 emitted Wasm32
//!    binaries (proving `i32.load8_u` `0x2d` and CT `select` `0x1b` with zero
//!    branches, zero loads, and zero shifts).
//! 6. Full 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler
//!    symbols, `live_objects() == 0`) and fail-closed boundary negative controls.

#[path = "r9_interval_sets_selfhost/helpers.rs"]
mod helpers;

use std::fs;
use std::process::Command;

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_driver::{
    DiagFormat, PackageConfig, compile_workspace_file, load_workspace_from_file, render_diagnostics,
};
use zed_intern::Interner;
use zed_resolve::parse_manifest;
use zed_rt::RtContext;
use zed_span::FileId;
use zed_types::{CanonicalIntervalSet, ClosedInterval};
use zed_zir::{IntervalLoweringPlan, TestIntervalSetSpec, ZirInterval};

use self::helpers::TestRes;
use self::helpers::{
    COMPILER_IS_FILES, STANDALONE_IS_FILES, TempDirGuard, assert_4way_and_elf, bytes_to_js_array,
    call_jit_byte_vec, compile_checked_unit, compile_unit_jit, decode_and_run_arm64_is,
    decode_wasm_func0_opcodes, link_interval_set_src, read_rel, repo_root, run_jit_canonical,
    run_node_script, strip_main, verify_exec_trace_order_proved, verify_zed_file_hygiene,
};

fn expected_text_escape(cp: i64) -> bool {
    (0..32).contains(&cp)
        || cp == 92
        || cp == 127
        || (128..=159).contains(&cp)
        || (8234..=8238).contains(&cp)
        || (8294..=8297).contains(&cp)
        || (64976..=65007).contains(&cp)
}

// --- Test 1: Hygiene, Manifest, Workspace, Standalone & TraceOrderCert ---

#[test]
fn hygiene_manifest_workspace_and_trace_order_cert_all_8_modules() -> TestRes {
    for rel in COMPILER_IS_FILES.iter().chain(STANDALONE_IS_FILES.iter()) {
        verify_zed_file_hygiene(rel)?;
    }
    let entry = repo_root().join("zed/compiler/interval_set.zed");
    let ws = load_workspace_from_file(&entry, &PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let manifest = parse_manifest(FileId(0), &read_rel("zed/compiler/zed.manifest")?)
        .map_err(|e| format!("manifest parse error: {e:?}"))?;
    assert!(manifest.grants.is_empty(), "expected PortCaps = []");
    assert!(
        ws.units.iter().any(|u| u.dotted == "libzed.src.core.ds"),
        "zed/compiler/interval_set/* must bind onto external libzed.core.ds"
    );
    for rel in COMPILER_IS_FILES {
        let cw = compile_workspace_file(&repo_root().join(rel), PackageConfig::default())?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel} workspace errors/warnings:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }

    let linked = link_interval_set_src()?;
    verify_exec_trace_order_proved(
        "r9_is_ws_cert",
        &format!("{linked}\nmain() -> int = is_self_check();\n"),
    )?;

    for (rel, fn_name) in [
        (
            "zed/backend/x64/interval_set.zed",
            "x64_interval_set_self_check",
        ),
        (
            "zed/backend/arm64/interval_set.zed",
            "arm64_interval_set_self_check",
        ),
        (
            "zed/backend/wasm/interval_set.zed",
            "wasm_interval_set_self_check",
        ),
        (
            "zed/bootstrap_full/compiler/interval_set.zed",
            "bs_is_self_check",
        ),
    ] {
        let src = read_rel(rel)?;
        let mut interner = Interner::new();
        let (pc, rc, tc) = check_module_source_with_config(
            FileId(0),
            &src,
            &mut interner,
            CheckConfig::UNIFORM_BLOCKS,
        );
        assert!(
            pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty(),
            "{rel} UNIFORM_BLOCKS failed: {:?} {:?} {:?}",
            pc.errors,
            rc.errors,
            tc.diags
        );
        verify_exec_trace_order_proved(rel, &format!("{src}\nmain() -> int = {fn_name}();\n"))?;
    }
    Ok(())
}

// --- Test 2: Exact Rust-vs-Zed Parity (text_escape_needed, 6 Tiers, Codec, Algebra, PE) ---

fn verify_zed_text_escape_codec_and_sweep(is_src: &str, rust_encoded: &[u8]) -> TestRes {
    let unit = compile_checked_unit(
        "is_rust_zed_parity",
        &format!(
            "{is_src}\n\n\
             emit_esc_spec() -> [int] = is_compile_encode_spec(is_build_text_escape_raw(), false, false);\n\
             main() -> (int, int, int, int, int, bool) = {{\n\
                 local p = is_plan_text_escape(false);\n\
                 local sw = loop {{\n\
                     initial cp = -10; initial hits = 0; initial mm = 0;\n\
                     while cp <= 70000;\n\
                     local a = is_eval_text_escape(p, cp);\n\
                     local b = is_text_escape_legacy(cp);\n\
                     cp' = cp + 1;\n\
                     hits' = hits + (if a {{ 1 }} else {{ 0 }});\n\
                     mm' = mm + (if a == b {{ 0 }} else {{ 1 }});\n\
                 }};\n\
                 local imin = -9223372036854775807 - 1; local imax = 9223372036854775807;\n\
                 local ext = !is_eval_text_escape(p, imin) && !is_eval_text_escape(p, imax)\n\
                     && !is_compile_eval(p, 1, 92) && is_compile_eval(is_compile_plan([0, 5], true, false), 1, 3);\n\
                 (p.strategy, p.prefix_strat, p.split_hi, sw.hits, sw.mm, ext)\n\
             }};\n"
        ),
    )?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();
    let zed_encoded = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_esc_spec")?;
    assert_eq!(zed_encoded, rust_encoded, "ZEDIS binary spec diverged");
    let out = zed_driver::run_jit(&unit, &zed_driver::RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0);
    assert_eq!(
        out.canonical,
        "tuple:(int:4,int:3,int:159,int:107,int:0,bool:true)"
    );
    Ok(())
}

#[test]
fn rust_vs_zed_text_escape_strategy_codec_algebra_and_pe_parity() -> TestRes {
    let raw_pairs = [
        (0, 31),
        (92, 92),
        (127, 127),
        (128, 159),
        (8234, 8238),
        (8294, 8297),
        (64976, 65007),
    ];
    let rust_set = CanonicalIntervalSet::from_raw_pairs(&raw_pairs);
    assert_eq!((rust_set.interval_count(), rust_set.total_len()), (6, 107));
    let rust_spec = TestIntervalSetSpec::new(
        raw_pairs
            .iter()
            .map(|&(lo, hi)| ZirInterval { lo, hi })
            .collect(),
        false,
    );
    assert!(matches!(
        rust_spec.classify_strategy(),
        IntervalLoweringPlan::DensePrefixSplit { split_hi: 159, .. }
    ));
    let r_a = CanonicalIntervalSet::from_intervals([
        ClosedInterval {
            lo: i64::MIN,
            hi: i64::MIN + 5,
        },
        ClosedInterval { lo: 10, hi: 20 },
    ]);
    let r_b = CanonicalIntervalSet::from_intervals([
        ClosedInterval {
            lo: i64::MIN + 2,
            hi: i64::MIN + 3,
        },
        ClosedInterval {
            lo: 15,
            hi: i64::MAX,
        },
    ]);
    assert_eq!(r_a.diff(&r_b).interval_count(), 3);
    let is_src = link_interval_set_src()?;
    verify_zed_text_escape_codec_and_sweep(&is_src, &rust_spec.encode())
}

// --- Test 3: Live x86-64 Hardware Execution + `/usr/bin/objdump` Audit ---

fn write_x64_is_c_harnesses(path_a: &std::path::Path, path_b: &std::path::Path) -> TestRes {
    fs::write(
        path_a,
        r#"#include <stdint.h>
#include <stdio.h>
extern int64_t zed_fn0(int64_t x);              /* Bitmask64 [0..31,34,60..63] (bit 63 set!) */
extern int64_t zed_fn1(int64_t tag, int64_t x); /* Boxed Linear [0..10, 1000..1010, 50000] */
extern int64_t zed_fn2(int64_t x);              /* .rodata bitset [0..31,34,92,127..159,200..255] */
extern int64_t zed_fn3(int64_t x);              /* Dense-prefix hybrid: text_escape_needed! */
static int esc_ref(int64_t cp) {
    return (cp >= 0 && cp < 32) || cp == 92 || cp == 127 || (cp >= 128 && cp <= 159)
        || (cp >= 8234 && cp <= 8238) || (cp >= 8294 && cp <= 8297) || (cp >= 64976 && cp <= 65007);
}
int main(void) {
    if (!zed_fn0(0) || !zed_fn0(34) || !zed_fn0(63) || zed_fn0(35) || zed_fn0(-1) || zed_fn0(64)) return 1;
    if (zed_fn0(INT64_MIN) || zed_fn0(INT64_MAX)) return 2;
    if (!zed_fn1(2, 0) || !zed_fn1(2, 1005) || !zed_fn1(2, 50000) || zed_fn1(2, 999) || zed_fn1(1, 0)) return 3;
    if (!zed_fn2(0) || !zed_fn2(92) || !zed_fn2(255) || zed_fn2(199) || zed_fn2(256)) return 4;
    int hits = 0;
    for (int64_t cp = -10; cp <= 70000; cp++) {
        int got = (int)zed_fn3(cp);
        if (got != esc_ref(cp)) return 5;
        hits += got;
    }
    if (hits != 107 || zed_fn3(INT64_MIN) || zed_fn3(INT64_MAX)) return 6;
    puts("PURE_ZED_X64_IS_A_OK");
    return 0;
}
"#,
    )?;
    fs::write(
        path_b,
        r#"#include <stdint.h>
#include <stdio.h>
extern int64_t zed_fn0(int64_t x);              /* Balanced O(log K) bsearch (32 sparse ranges) */
extern int64_t zed_fn1(int64_t tag, int64_t x); /* @cryptosafe CT (span <= 64, zero-shift!) */
int main(void) {
    if (!zed_fn0(0) || !zed_fn0(1500003) || !zed_fn0(3100005) || zed_fn0(1500006) || zed_fn0(INT64_MIN)) return 1;
    if (!zed_fn1(2, 0) || !zed_fn1(2, 34) || !zed_fn1(2, 62) || zed_fn1(2, 35) || zed_fn1(1, 34)) return 2;
    puts("PURE_ZED_X64_IS_B_OK");
    return 0;
}
"#,
    )?;
    Ok(())
}

fn audit_x64_is_objdump(obj_a: &std::path::Path, obj_b: &std::path::Path) -> TestRes {
    let d_a = Command::new("/usr/bin/objdump")
        .args(["-d", "-M", "intel"])
        .arg(obj_a)
        .output()?;
    assert!(d_a.status.success(), "objdump obj_a failed");
    let dis_a = String::from_utf8(d_a.stdout)?;
    assert!(
        dis_a.contains("lea") && dis_a.contains("movzx"),
        "missing .rodata lea/movzx:\n{dis_a}"
    );

    let d_b = Command::new("/usr/bin/objdump")
        .args(["-d", "-M", "intel"])
        .arg(obj_b)
        .output()?;
    assert!(d_b.status.success(), "objdump obj_b failed");
    let dis_b = String::from_utf8(d_b.stdout)?;
    let ct_sec = dis_b.split("<zed_fn1>:").nth(1).ok_or("missing zed_fn1")?;
    for line in ct_sec.lines() {
        let low = line.to_ascii_lowercase();
        if let Some(inst) = low.split('\t').nth(2) {
            let mnem = inst.split_whitespace().next().unwrap_or("");
            assert!(
                !mnem.starts_with('j')
                    && mnem != "lea"
                    && !matches!(
                        mnem,
                        "shr" | "shl" | "sar" | "sal" | "bt" | "bts" | "btr" | "btc"
                    ),
                "@cryptosafe zed_fn1 emitted forbidden mnemonic `{mnem}`:\n{ct_sec}"
            );
        }
    }
    Ok(())
}

#[test]
fn x64_interval_set_emit_objdump_and_live_hardware_execution() -> TestRes {
    let is_src = link_interval_set_src()?;
    let x64_src = read_rel("zed/backend/x64/interval_set.zed")?;
    let elf_src = read_rel("zed/backend/x64/elf64.zed")?;
    let driver = r#"
cat_bytes(a: [int], b: [int]) -> [int] =
    loop i { while i < b.len; initial o = a; o' = o.push(b[i] else #outOfBounds -> 0); }.o;
emit_is_elf64_a() -> [int] = {
    local bm = is_compile_plan([0, 31, 34, 34, 60, 63], false, false);
    local rd = is_compile_plan([0, 31, 34, 34, 92, 92, 127, 159, 200, 255], false, false);
    local esc = is_plan_text_escape(false);
    local f0 = x64_emit_is_bitmask64_fn(bm.base, bm.mask_lo, bm.mask_hi, false, -1);
    local f1 = x64_emit_is_linear_fn([0, 10, 1000, 1010, 50000, 50000], false, 2);
    local f2 = x64_emit_is_rodata_bitset_fn(rd.base, rd.span, rd.bitset_bytes, false, -1);
    local f3 = x64_emit_is_dense_prefix_hybrid_fn(
        esc.prefix_base, esc.prefix_span, esc.prefix_bytes, esc.split_hi, esc.tail_intervals, false, -1);
    local c1 = cat_bytes(f0, f1); local o2 = c1.len;
    local c2 = cat_bytes(c1, f2); local o3 = c2.len;
    local all = cat_bytes(c2, f3);
    x64_emit_elf64(all, [0, f0.len, o2, o3], [f0.len, f1.len, f2.len, f3.len], [], false)
};
emit_is_elf64_b() -> [int] = {
    local f4 = x64_emit_is_bsearch_fn(is_bench_build_sparse_ivs(32), false, -1);
    local f5 = x64_emit_is_cryptosafe_fn([0, 31, 34, 34, 60, 62], false, 2);
    x64_emit_elf64(cat_bytes(f4, f5), [0, f4.len], [f4.len, f5.len], [], false)
};
main() -> int = x64_interval_set_self_check();
"#;
    let unit = compile_checked_unit(
        "x64_is_hw",
        &format!(
            "{is_src}\n\n{x64_src}\n\n{}\n\n{driver}",
            strip_main(&elf_src)
        ),
    )?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();
    let (obj_a_b, obj_b_b) = (
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_is_elf64_a")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_is_elf64_b")?,
    );
    let tmp = TempDirGuard::new("x64_is")?;
    let (oa, ob) = (tmp.path().join("a.o"), tmp.path().join("b.o"));
    let (ca, cb) = (tmp.path().join("a.c"), tmp.path().join("b.c"));
    let (ba, bb) = (tmp.path().join("run_a"), tmp.path().join("run_b"));
    fs::write(&oa, &obj_a_b)?;
    fs::write(&ob, &obj_b_b)?;
    write_x64_is_c_harnesses(&ca, &cb)?;
    audit_x64_is_objdump(&oa, &ob)?;
    for (bin, csrc, obj, want) in [
        (&ba, &ca, &oa, "PURE_ZED_X64_IS_A_OK"),
        (&bb, &cb, &ob, "PURE_ZED_X64_IS_B_OK"),
    ] {
        let cc = Command::new("/usr/bin/cc")
            .args(["-O2", "-o"])
            .arg(bin)
            .arg(csrc)
            .arg(obj)
            .output()?;
        assert!(
            cc.status.success(),
            "cc failed: {}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = Command::new(bin).output()?;
        assert!(run.status.success(), "x64 hw failed: {:?}", run.status);
        assert_eq!(String::from_utf8(run.stdout)?.trim(), want);
    }
    Ok(())
}

// --- Test 4: Exact ARM64 4-Byte Word Decoding & Simulation ---

fn verify_arm64_esc_and_ct(esc_c: &[u8], bs_c: &[u8], ct_c: &[u8]) -> TestRes {
    let mut esc_hits = 0usize;
    for cp in (-10_i64..=200)
        .chain(8230..=8305)
        .chain(64970..=65015)
        .chain([i64::MIN, i64::MAX, 65535])
    {
        let (got, _) = decode_and_run_arm64_is(esc_c, &[cp])?;
        assert_eq!(
            got != 0,
            expected_text_escape(cp),
            "arm64 esc mismatch at {cp}"
        );
        esc_hits += usize::from(got != 0);
    }
    assert_eq!(esc_hits, 107);
    assert_eq!(decode_and_run_arm64_is(bs_c, &[3100005])?.0, 1);
    assert_eq!(decode_and_run_arm64_is(bs_c, &[1500006])?.0, 0);
    let (ct_hit, ct_st) = decode_and_run_arm64_is(ct_c, &[2, 34])?;
    assert_eq!(ct_hit, 1);
    assert_eq!(decode_and_run_arm64_is(ct_c, &[1, 34])?.0, 0);
    assert_eq!(decode_and_run_arm64_is(ct_c, &[2, 35])?.0, 0);
    assert!(
        ct_st.dit == 2
            && ct_st.csel >= 1
            && ct_st.eor_wipe >= 7
            && ct_st.adr == 0
            && ct_st.ldrb == 0
            && ct_st.lsr_shift == 0
            && ct_st.b_cond == 0
            && ct_st.b_uncond == 0,
        "@cryptosafe ARM64 violated CT invariants: {ct_st:?}"
    );
    Ok(())
}

#[test]
fn arm64_interval_set_exact_word_decode_and_simulation() -> TestRes {
    let is_src = link_interval_set_src()?;
    let arm_src = read_rel("zed/backend/arm64/interval_set.zed")?;
    let driver = r#"
emit_a64_bm() -> [int] = {
    local bm = is_compile_plan([0, 31, 34, 34, 60, 63], false, false);
    arm64_emit_is_bitmask64_fn(bm.base, bm.mask_lo, bm.mask_hi, false, -1)
};
emit_a64_lin() -> [int] = arm64_emit_is_linear_fn([0, 10, 1000, 1010, 50000, 50000], false, 2);
emit_a64_rd() -> [int] = {
    local rd = is_compile_plan([0, 31, 34, 34, 92, 92, 127, 159, 200, 255], false, false);
    arm64_emit_is_rodata_bitset_fn(rd.base, rd.span, rd.bitset_bytes, false, -1)
};
emit_a64_esc() -> [int] = {
    local esc = is_plan_text_escape(false);
    arm64_emit_is_dense_prefix_hybrid_fn(
        esc.prefix_base, esc.prefix_span, esc.prefix_bytes, esc.split_hi, esc.tail_intervals, false, -1)
};
emit_a64_bs() -> [int] = arm64_emit_is_bsearch_fn(is_bench_build_sparse_ivs(32), false, -1);
emit_a64_ct() -> [int] = arm64_emit_is_cryptosafe_fn([0, 31, 34, 34, 60, 62], false, 2);
main() -> int = arm64_interval_set_self_check();
"#;
    let unit = compile_checked_unit(
        "arm64_is_sim",
        &format!("{is_src}\n\n{arm_src}\n\n{driver}"),
    )?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();
    let (bm_c, lin_c, rd_c, esc_c, bs_c, ct_c) = (
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_bm")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_lin")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_rd")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_esc")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_bs")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_ct")?,
    );
    assert_eq!(decode_and_run_arm64_is(&bm_c, &[63])?.0, 1);
    assert_eq!(decode_and_run_arm64_is(&bm_c, &[35])?.0, 0);
    assert_eq!(decode_and_run_arm64_is(&bm_c, &[i64::MIN])?.0, 0);
    assert_eq!(decode_and_run_arm64_is(&lin_c, &[2, 1005])?.0, 1);
    assert_eq!(decode_and_run_arm64_is(&lin_c, &[1, 1005])?.0, 0);
    let (rd_hit, rd_st) = decode_and_run_arm64_is(&rd_c, &[92])?;
    assert!(
        rd_hit == 1 && rd_st.adr == 1 && rd_st.ldrb == 1,
        "expected ADR+LDRB: {rd_st:?}"
    );
    verify_arm64_esc_and_ct(&esc_c, &bs_c, &ct_c)
}

// --- Test 5: Live V8 `/usr/bin/node` Wasm32 Validation & Execution ---

fn build_v8_is_js(bm: &[u8], lin: &[u8], rd: &[u8], esc: &[u8], bs: &[u8], ct: &[u8]) -> String {
    format!(
        r#"
const assert = require('assert');
function load(b) {{ return new WebAssembly.Instance(new WebAssembly.Module(b)).exports.test; }}
const bm = load({bm});
assert.equal(bm(0n), 1); assert.equal(bm(34n), 1); assert.equal(bm(63n), 1);
assert.equal(bm(35n), 0); assert.equal(bm(-1n), 0); assert.equal(bm(64n), 0);
assert.equal(bm(-9223372036854775808n), 0); assert.equal(bm(9223372036854775807n), 0);
const lin = load({lin});
assert.equal(lin(2n, 0n), 1); assert.equal(lin(2n, 1005n), 1); assert.equal(lin(2n, 50000n), 1);
assert.equal(lin(2n, 999n), 0); assert.equal(lin(1n, 0n), 0);
const rd = load({rd});
assert.equal(rd(0n), 1); assert.equal(rd(92n), 1); assert.equal(rd(255n), 1);
assert.equal(rd(199n), 0); assert.equal(rd(256n), 0);
const esc = load({esc});
function escRef(cp) {{
  return ((cp >= 0 && cp < 32) || cp === 92 || cp === 127 || (cp >= 128 && cp <= 159)
    || (cp >= 8234 && cp <= 8238) || (cp >= 8294 && cp <= 8297) || (cp >= 64976 && cp <= 65007)) ? 1 : 0;
}}
let hits = 0;
for (let cp = -10; cp <= 70000; cp++) {{
  const g = esc(BigInt(cp));
  assert.equal(g, escRef(cp), 'esc mismatch at ' + cp);
  hits += g;
}}
assert.equal(hits, 107);
assert.equal(esc(-9223372036854775808n), 0); assert.equal(esc(9223372036854775807n), 0);
const bs = load({bs});
assert.equal(bs(0n), 1); assert.equal(bs(1500003n), 1); assert.equal(bs(3100005n), 1);
assert.equal(bs(1500006n), 0); assert.equal(bs(-9223372036854775808n), 0);
const ct = load({ct});
assert.equal(ct(2n, 0n), 1); assert.equal(ct(2n, 34n), 1); assert.equal(ct(2n, 62n), 1);
assert.equal(ct(2n, 35n), 0); assert.equal(ct(1n, 34n), 0);
console.log('V8_WASM_INTERVAL_SET_ALL_PASS');
"#,
        bm = bytes_to_js_array(bm),
        lin = bytes_to_js_array(lin),
        rd = bytes_to_js_array(rd),
        esc = bytes_to_js_array(esc),
        bs = bytes_to_js_array(bs),
        ct = bytes_to_js_array(ct),
    )
}

#[test]
fn wasm_interval_set_all_6_emitters_live_v8_execution_and_ct_opcode_audit() -> TestRes {
    let is_src = link_interval_set_src()?;
    let wasm_src = read_rel("zed/backend/wasm/interval_set.zed")?;
    let driver = r#"
emit_w_bm() -> [int] = {
    local bm = is_compile_plan([0, 31, 34, 34, 60, 63], false, false);
    wasm_emit_is_bitmask64_module(bm.base, bm.mask_lo, bm.mask_hi, false, -1)
};
emit_w_lin() -> [int] = wasm_emit_is_linear_module([0, 10, 1000, 1010, 50000, 50000], false, 2);
emit_w_rd() -> [int] = {
    local rd = is_compile_plan([0, 31, 34, 34, 92, 92, 127, 159, 200, 255], false, false);
    wasm_emit_is_rodata_bitset_module(rd.base, rd.span, rd.bitset_bytes, false, -1)
};
emit_w_esc() -> [int] = {
    local esc = is_plan_text_escape(false);
    wasm_emit_is_dense_prefix_hybrid_module(
        esc.prefix_base, esc.prefix_span, esc.prefix_bytes, esc.split_hi, esc.tail_intervals, false, -1)
};
emit_w_bs() -> [int] = wasm_emit_is_bsearch_module(is_bench_build_sparse_ivs(32), false, -1);
emit_w_ct() -> [int] = wasm_emit_is_cryptosafe_module([0, 31, 34, 34, 60, 62], false, 2);
main() -> int = wasm_interval_set_self_check();
"#;
    let unit = compile_checked_unit("wasm_is_v8", &format!("{is_src}\n\n{wasm_src}\n\n{driver}"))?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();
    let (bm_w, lin_w, rd_w, esc_w, bs_w, ct_w) = (
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_w_bm")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_w_lin")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_w_rd")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_w_esc")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_w_bs")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_w_ct")?,
    );

    let esc_ops = decode_wasm_func0_opcodes(&esc_w)?;
    assert!(
        esc_ops.contains(&0x2d),
        "text_escape_needed Wasm missing i32.load8_u (0x2d)"
    );

    let ct_ops = decode_wasm_func0_opcodes(&ct_w)?;
    assert!(
        ct_ops.contains(&0x1b),
        "@cryptosafe Wasm missing select (0x1b)"
    );
    for &op in &ct_ops {
        assert!(
            !matches!(op, 0x04 | 0x0d | 0x0e | 0x28..=0x35 | 0x74..=0x76 | 0x86..=0x88),
            "@cryptosafe Wasm emitted forbidden opcode 0x{op:02x}: {ct_ops:?}"
        );
    }

    let js = build_v8_is_js(&bm_w, &lin_w, &rd_w, &esc_w, &bs_w, &ct_w);
    assert_eq!(run_node_script(&js)?, "V8_WASM_INTERVAL_SET_ALL_PASS");
    Ok(())
}

// --- Test 6: 4-Way Differential Parity & Stripped AOT ELF Audit Across All 5 Entrypoints ---

#[test]
fn selfhost_interval_set_4way_parity_and_stripped_elf_audit() -> TestRes {
    let is_src = link_interval_set_src()?;
    assert_4way_and_elf(
        "r9_is_ws_4way",
        &format!("{is_src}\n\nmain() -> int = is_self_check();\n"),
        "int:1",
    )?;
    for (tag, rel, fn_name) in [
        (
            "r9_is_boot_4way",
            "zed/bootstrap_full/compiler/interval_set.zed",
            "bs_is_self_check",
        ),
        (
            "r9_is_x64_4way",
            "zed/backend/x64/interval_set.zed",
            "x64_interval_set_self_check",
        ),
        (
            "r9_is_arm64_4way",
            "zed/backend/arm64/interval_set.zed",
            "arm64_interval_set_self_check",
        ),
        (
            "r9_is_wasm_4way",
            "zed/backend/wasm/interval_set.zed",
            "wasm_interval_set_self_check",
        ),
    ] {
        let src = read_rel(rel)?;
        assert_4way_and_elf(
            tag,
            &format!("{src}\n\nmain() -> int = {fn_name}();\n"),
            "int:1",
        )?;
    }
    Ok(())
}

// --- Test 7: Extreme Boundaries, Bootstrap Parity & 3-Backend Fail-Closed Negative Controls ---

#[test]
fn selfhost_boundaries_bootstrap_parity_and_3backend_fail_closed_negatives() -> TestRes {
    let is_src = link_interval_set_src()?;
    let bs_src = read_rel("zed/bootstrap_full/compiler/interval_set.zed")?;
    let x64_src = read_rel("zed/backend/x64/interval_set.zed")?;
    let arm_src = read_rel("zed/backend/arm64/interval_set.zed")?;
    let wasm_src = read_rel("zed/backend/wasm/interval_set.zed")?;

    // Extreme signed boundaries (`i64::MIN`, `i64::MAX`, negative base) across workspace & bootstrap.
    let edge_probe = format!(
        "{is_src}\n\n{bs_src}\n\n\
         main() -> (int, int, int, int, int, bool, bool, bool) = {{\n\
             local imin = -9223372036854775807 - 1; local imax = 9223372036854775807;\n\
             local p_hi = is_compile_plan([imax - 3, imax], false, false);\n\
             local b_hi = bs_is_plan([imax - 3, imax], false, false);\n\
             local p_neg = is_compile_plan([-10, -5, 0, 5], false, false);\n\
             local b_neg = bs_is_plan([-10, -5, 0, 5], false, false);\n\
             local d_ext = is_compile_diff([imin, imin + 5, 10, 20], [imin + 2, imin + 3, 15, imax]);\n\
             local b_ext = bs_is_diff([imin, imin + 5, 10, 20], [imin + 2, imin + 3, 15, imax]);\n\
             (p_hi.strategy, b_hi.strategy, p_neg.strategy, b_neg.strategy,\n\
              d_ext.len, d_ext.len == b_ext.len,\n\
              is_compile_eval(p_hi, 2, imax) && bs_is_eval(b_hi, 2, imax),\n\
              is_compile_from_half_open(imin, imin).len == 0)\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical("is_edges_bs_parity", &edge_probe)?,
        "tuple:(int:1,int:1,int:1,int:1,int:6,bool:true,bool:true,bool:true)"
    );

    // Fail-closed negative controls across all 3 self-hosted backends (must return `[]`).
    let neg_probe = format!(
        "{x64_src}\n\n{arm_src}\n\n{wasm_src}\n\n\
         main() -> (int, int, int, int, int, int, int, int, int) = {{\n\
             local x_tag = x64_emit_is_bitmask64_fn(0, 1, 0, false, -2).len;\n\
             local x_uns = x64_emit_is_bsearch_fn([10, 20, 15, 25], false, -1).len;\n\
             local x_byt = x64_emit_is_rodata_bitset_fn(0, 16, [256, 0], false, -1).len;\n\
             local a_tag = arm64_emit_is_linear_fn([0, 5], false, -2).len;\n\
             local a_adj = arm64_emit_is_bsearch_fn([0, 5, 6, 10], false, -1).len;\n\
             local a_spn = arm64_emit_is_rodata_bitset_fn(0, 5000, [1], false, -1).len;\n\
             local w_tag = wasm_emit_is_cryptosafe_module([0, 5], false, -2).len;\n\
             local w_inv = wasm_emit_is_linear_module([10, 5], false, -1).len;\n\
             local w_sht = wasm_emit_is_rodata_bitset_module(0, 32, [1, 2], false, -1).len;\n\
             (x_tag, x_uns, x_byt, a_tag, a_adj, a_spn, w_tag, w_inv, w_sht)\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical("is_3backend_neg", &neg_probe)?,
        "tuple:(int:0,int:0,int:0,int:0,int:0,int:0,int:0,int:0,int:0)"
    );
    Ok(())
}

// --- Test 8: Negated Tests & Full `i64::MIN`/`i64::MAX` Extremes Across x64, ARM64 & Wasm32 ---

fn verify_x64_negated_and_extreme() -> TestRes {
    let x64_src = read_rel("zed/backend/x64/interval_set.zed")?;
    let elf_src = read_rel("zed/backend/x64/elf64.zed")?;
    let driver = r#"
cat_b(a: [int], b: [int]) -> [int] =
    loop i { while i < b.len; initial o = a; o' = o.push(b[i] else #outOfBounds -> 0); }.o;
emit_x64_neg_elf() -> [int] = {
    local mn = -9223372036854775807 - 1; local mx = 9223372036854775807;
    local f0 = x64_emit_is_bsearch_fn([mn, mn + 3, 100, 105, mx - 3, mx], true, 2);
    local f1 = x64_emit_is_cryptosafe_fn([0, 31, 34, 34], true, 2);
    x64_emit_elf64(cat_b(f0, f1), [0, f0.len], [f0.len, f1.len], [], false)
};
main() -> int = 1;
"#;
    let unit = compile_checked_unit(
        "is_x64_neg_ext",
        &format!("{x64_src}\n\n{}\n\n{driver}", strip_main(&elf_src)),
    )?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();
    let obj = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_x64_neg_elf")?;
    let tmp = TempDirGuard::new("x64_neg_ext")?;
    let (op, cp, bp) = (
        tmp.path().join("n.o"),
        tmp.path().join("n.c"),
        tmp.path().join("n"),
    );
    fs::write(&op, &obj)?;
    fs::write(
        &cp,
        r#"#include <stdint.h>
#include <stdio.h>
extern int64_t zed_fn0(int64_t tag, int64_t x);
extern int64_t zed_fn1(int64_t tag, int64_t x);
int main(void) {
    if (zed_fn0(2, INT64_MIN) != 0 || zed_fn0(2, INT64_MAX) != 0) return 1;
    if (zed_fn0(2, 50) != 1 || zed_fn0(1, INT64_MIN) != 1) return 2;
    if (zed_fn1(2, 34) != 0 || zed_fn1(2, 35) != 1 || zed_fn1(1, 34) != 1) return 3;
    puts("X64_NEG_EXT_OK");
    return 0;
}
"#,
    )?;
    let cc = Command::new("/usr/bin/cc")
        .args(["-O2", "-o"])
        .arg(&bp)
        .arg(&cp)
        .arg(&op)
        .output()?;
    assert!(
        cc.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&bp).output()?;
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == "X64_NEG_EXT_OK");
    Ok(())
}

#[test]
fn negated_and_i64_extreme_bounds_across_backends() -> TestRes {
    verify_x64_negated_and_extreme()?;
    let arm_src = read_rel("zed/backend/arm64/interval_set.zed")?;
    let wasm_src = read_rel("zed/backend/wasm/interval_set.zed")?;
    let driver = r#"
emit_a64_ext_bs() -> [int] = {
    local mn = -9223372036854775807 - 1; local mx = 9223372036854775807;
    arm64_emit_is_bsearch_fn([mn, mn + 3, 100, 105, mx - 3, mx], true, 2)
};
emit_a64_neg_ct() -> [int] = arm64_emit_is_cryptosafe_fn([0, 31, 34, 34], true, 2);
emit_w_ext_bs() -> [int] = {
    local mn = -9223372036854775807 - 1; local mx = 9223372036854775807;
    wasm_emit_is_bsearch_module([mn, mn + 3, 100, 105, mx - 3, mx], true, 2)
};
emit_w_neg_ct() -> [int] = wasm_emit_is_cryptosafe_module([0, 31, 34, 34], true, 2);
main() -> int = 1;
"#;
    let unit = compile_checked_unit(
        "is_neg_ext",
        &format!("{arm_src}\n\n{wasm_src}\n\n{driver}"),
    )?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();
    let (a_bs, a_ct, w_bs, w_ct) = (
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_ext_bs")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_neg_ct")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_w_ext_bs")?,
        call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_w_neg_ct")?,
    );
    assert_eq!(decode_and_run_arm64_is(&a_bs, &[2, i64::MIN])?.0, 0);
    assert_eq!(decode_and_run_arm64_is(&a_bs, &[2, i64::MAX])?.0, 0);
    assert_eq!(decode_and_run_arm64_is(&a_bs, &[2, 50])?.0, 1);
    assert_eq!(decode_and_run_arm64_is(&a_bs, &[1, i64::MIN])?.0, 1);
    assert_eq!(decode_and_run_arm64_is(&a_ct, &[2, 34])?.0, 0);
    assert_eq!(decode_and_run_arm64_is(&a_ct, &[2, 35])?.0, 1);
    assert_eq!(decode_and_run_arm64_is(&a_ct, &[1, 34])?.0, 1);

    let js = format!(
        r#"const assert = require('assert');
const load = b => new WebAssembly.Instance(new WebAssembly.Module(b)).exports.test;
const bs = load({wbs}); const ct = load({wct});
assert.equal(bs(2n, -9223372036854775808n), 0); assert.equal(bs(2n, 9223372036854775807n), 0);
assert.equal(bs(2n, 50n), 1); assert.equal(bs(1n, -9223372036854775808n), 1);
assert.equal(ct(2n, 34n), 0); assert.equal(ct(2n, 35n), 1); assert.equal(ct(1n, 34n), 1);
console.log('V8_NEG_EXT_OK');"#,
        wbs = bytes_to_js_array(&w_bs),
        wct = bytes_to_js_array(&w_ct),
    );
    assert_eq!(run_node_script(&js)?, "V8_NEG_EXT_OK");
    Ok(())
}

// --- Test 9 & 10: Round-2 P0 Soundness (PE P0-1/P0-2/P0-3 & K=65,536 P0-4) ---

#[test]
fn round2_p0_pe_soundness_regressions() -> TestRes {
    let is_src = link_interval_set_src()?;
    let pe_probe = format!(
        "{is_src}\n\n\
         main() -> (int, int, int, int, int, int, int, int, bool) = {{\n\
             local mn = -9223372036854775807 - 1; local mx = 9223372036854775807;\n\
             local g_p1_bad = is_mk_pe_graph([\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, 0, 0, false),\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, 5, 0, false),\n\
                 is_mk_pe_node(1, 0, 1, 0, 0, 0, 0, false),\n\
                 is_mk_pe_node(13, -1, -1, 0, 0, 0, 1, false),\n\
                 is_mk_pe_node(9, 2, 3, 0, 0, 0, 1, false),\n\
                 is_mk_pe_node(10, 4, -1, 0, 0, 0, 0, false),\n\
             ], [], [5]);\n\
             local g_p1_ty = is_mk_pe_graph([\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, 0, 0, false),\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, 5, 0, false),\n\
                 is_mk_pe_node(1, 0, 1, 0, 0, 0, 0, false),\n\
                 is_mk_pe_node(13, -1, -1, 0, 0, 0, 1, false),\n\
                 is_mk_pe_node(14, 2, 3, 0, 0, 0, 1, false),\n\
             ], [], [4]);\n\
             local g_p2_ovf = is_mk_pe_graph([\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, -10, 0, false),\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, mx, 0, false),\n\
                 is_mk_pe_node(1, 0, 1, 0, 0, 0, 0, false),\n\
                 is_mk_pe_node(11, 2, -1, 0, 0, 0, 0, false),\n\
             ], [], [3]);\n\
             local g_p2_ok = is_mk_pe_graph([\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, -1, 0, false),\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, mx - 2, 0, false),\n\
                 is_mk_pe_node(1, 0, 1, 0, 0, 0, 0, false),\n\
                 is_mk_pe_node(11, 2, -1, 0, 0, 0, 0, false),\n\
             ], [], [3]);\n\
             local g_p3_arr = is_mk_pe_graph([\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, 1, 0, false),\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, 2, 0, false),\n\
                 is_mk_pe_node(3, -1, -1, 0, 3, 0, 0, false),\n\
                 is_mk_pe_node(11, 2, -1, 0, 0, 0, 0, false),\n\
                 is_mk_pe_node(8, 2, 0, 0, 0, 0, 0, false),\n\
                 is_mk_pe_node(5, 2, 2, 0, 0, 0, 0, false),\n\
             ], [0, 0, 1], [3, 4, 5]);\n\
             local g_p3_wrap = is_mk_pe_graph([\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, 1, 0, false),\n\
                 is_mk_pe_node(0, -1, -1, 0, 0, 2, 0, false),\n\
                 is_mk_pe_node(3, -1, -1, 0, 3, 0, 0, false),\n\
                 is_mk_pe_node(4, -1, -1, 3, 1, 0, 0, false),\n\
                 is_mk_pe_node(11, 3, -1, 0, 0, 0, 0, false),\n\
             ], [0, 0, 1, 2], [4]);\n\
             local r1b = is_compile_pe_fold(g_p1_bad); local r1t = is_compile_pe_fold(g_p1_ty);\n\
             local r2o = is_compile_pe_fold(g_p2_ovf); local r2k = is_compile_pe_fold(g_p2_ok);\n\
             local r3a = is_compile_pe_fold(g_p3_arr); local r3w = is_compile_pe_fold(g_p3_wrap);\n\
             local chk = is_compile_total_len_checked([mn, mx]) == -1\n\
                 && is_compile_total_len_checked([-10, mx]) == -1\n\
                 && is_compile_total_len_checked([-1, mx - 2]) == mx;\n\
             (r1b.folded_count, r1t.folded_count, r2o.folded_count, r2k.folded_count,\n\
              r3a.folded_count, r3w.folded_count, r3w.rw_imm[4] else #outOfBounds -> -1,\n\
              r2k.pruned_count, chk)\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical("is_r2_p0_123", &pe_probe)?,
        "tuple:(int:0,int:1,int:0,int:1,int:0,int:1,int:2,int:3,bool:true)"
    );
    Ok(())
}

#[test]
fn round2_p0_65536_bsearch_unbounded_fallback_regression() -> TestRes {
    let is_src = link_interval_set_src()?;
    let k65k_probe = format!(
        "{is_src}\n\n\
         main() -> (bool, bool, bool, bool, bool, bool) = {{\n\
             local ivs = loop i {{\n\
                 while i < 65536;\n\
                 initial out: [int] = [];\n\
                 local v = i * 2;\n\
                 out' = out.push(v).push(v);\n\
             }}.out;\n\
             local bt = is_compile_build_bsearch_flat(ivs);\n\
             (is_compile_contains(ivs, 0),\n\
              is_compile_contains(ivs, 131070),\n\
              is_compile_contains(ivs, 1),\n\
              is_compile_eval_bsearch(bt[0], bt[1], 0),\n\
              is_compile_eval_bsearch(bt[0], bt[1], 131070),\n\
              is_compile_eval_bsearch(bt[0], bt[1], 1))\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical("is_r2_p0_65536", &k65k_probe)?,
        "tuple:(bool:true,bool:true,bool:false,bool:true,bool:true,bool:false)"
    );
    Ok(())
}
