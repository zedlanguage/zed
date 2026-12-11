#![forbid(unsafe_code)]
//! Self-hosted pure-Zed pattern-match switch lowering verification suite
//! (`R9-04b/match-switch-lut-selfhost`):
//! 1. Parse, AST-verified idempotent formatting, `<= 500` LOC, `<= 110` cols,
//!    `PortCaps = []`, 0-warning workspace compile, standalone
//!    `CheckConfig::UNIFORM_BLOCKS`, and `TraceOrderCert` `Grade::Proved` across
//!    all 8 new `.zed` modules.
//! 2. Exact Rust-vs-Zed strategy & output differential parity across the 98-arm
//!    `diag_ascii_byte` packed `.rodata` UTF-8 string LUT (all 256 bytes `0..=255`
//!    and extremes, `4` basic blocks), scalar/boxed LUTs, bounded range-pattern
//!    folding with shadowed first-arm-wins, dense effectful jump tables, sparse
//!    64/512-arm balanced `O(log K)` binary search, tiny linear chains, boxed
//!    `Unknown` tag guards, and `@cryptosafe` / `#secret` branchless exclusion.
//! 3. Live x86-64 hardware execution + `/usr/bin/objdump` audit of emitted
//!    RIP-relative `.rodata` LUT, `lea+movsxd+add+jmp rax` jump table, balanced
//!    binary search, and zero-branch `@cryptosafe` `cmov` ELF64 `.o` code.
//! 4. Exact 4-byte AArch64 decoding & simulation (`ADR`/`LDR`/`LDRSW`/`ADD`/`BR`/
//!    `MSR DIT`/`CSEL`/`EOR`).
//! 5. Live V8 `/usr/bin/node` execution of emitted Wasm32 `.rodata` scalar &
//!    98-arm UTF-8 string LUTs, structured `br_table` (`0x0e`), balanced binary
//!    search, and branchless `select` (`0x1b`).
//! 6. Full 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler
//!    symbols, `live_objects() == 0`) & fail-closed negative controls.

#[path = "r9_match_switch_lut_selfhost/helpers.rs"]
mod helpers;

use std::fmt::Write as _;
use std::fs;
use std::process::Command;

use helpers::{
    COMPILER_MS_FILES, STANDALONE_MS_FILES, TempDirGuard, TestRes, assert_4way_and_elf_with_mode,
    bytes_to_js_array, call_jit_byte_vec, call_jit_byte_vec_args, compile_checked_unit,
    compile_checked_unit_with_mode, compile_unit_jit, decode_and_run_arm64_switch,
    detect_external_mode, dump_rust_clif, link_match_switch_src, read_rel, repo_root,
    run_jit_canonical, run_jit_canonical_with_mode, run_node_script, strip_main,
    verify_exec_trace_order_proved_with_mode, verify_zed_file_hygiene,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::inspect_elf_summary;
use zed_driver::{DiagFormat, PackageConfig, SyntaxMode, compile_workspace_file};
use zed_intern::Interner;
use zed_resolve::parse_manifest;
use zed_rt::RtContext;
use zed_span::FileId;

const LUT_LOAD: &str = "load.i64 notrap aligned readonly";

// --- Test 1: File Hygiene, Manifest, Workspace & Standalone Check, TraceOrderCert ---

#[test]
fn selfhost_switch_files_hygiene_manifest_uniform_check_and_trace_order() -> TestRes {
    for rel in COMPILER_MS_FILES.iter().chain(STANDALONE_MS_FILES.iter()) {
        verify_zed_file_hygiene(rel)?;
    }
    let manifest = parse_manifest(FileId(0), &read_rel("zed/compiler/zed.manifest")?)
        .map_err(|e| format!("manifest parse error: {e:?}"))?;
    assert!(
        manifest.grants.is_empty(),
        "zed.manifest must hold PortCaps = []"
    );
    let ws_mode = detect_external_mode(&read_rel("zed/compiler/match_switch.zed")?);
    let pkg_cfg = PackageConfig {
        syntax_mode: ws_mode,
        ..PackageConfig::default()
    };
    for rel in COMPILER_MS_FILES {
        let cw = compile_workspace_file(&repo_root().join(rel), pkg_cfg)?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel} workspace errors/warnings:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }
    for (rel, check_fn) in [
        ("zed/backend/x64/switch_lut.zed", "x64_switch_self_check"),
        (
            "zed/backend/arm64/switch_lut.zed",
            "arm64_switch_self_check",
        ),
        (
            "zed/backend/wasm/switch_br_table.zed",
            "wasm_switch_self_check",
        ),
        (
            "zed/bootstrap_full/compiler/match_switch.zed",
            "bs_ms_self_check",
        ),
    ] {
        let src = read_rel(rel)?;
        let mode = if rel.starts_with("zed/backend/") {
            SyntaxMode::DotAssign
        } else {
            detect_external_mode(&src)
        };
        let check_cfg = if mode == SyntaxMode::DotAssign {
            CheckConfig::DOT_ASSIGN
        } else {
            CheckConfig::UNIFORM_BLOCKS
        };
        let mut interner = Interner::new();
        let (pc, rc, tc) =
            check_module_source_with_config(FileId(0), &src, &mut interner, check_cfg);
        assert!(
            pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty(),
            "{rel} check failed: {:?} {:?} {:?}",
            pc.errors,
            rc.errors,
            tc.diags
        );
        verify_exec_trace_order_proved_with_mode(
            rel,
            &format!("{src}\n\nmain() -> int = {check_fn}();\n"),
            mode,
        )?;
    }
    let linked = format!(
        "{}\n\nmain() -> int = ms_self_check();\n",
        link_match_switch_src()?
    );
    let linked_mode = detect_external_mode(&linked);
    verify_exec_trace_order_proved_with_mode("match_switch_ws", &linked, linked_mode)
}

// --- Test 2: Exact Rust-vs-Zed Strategy & 98-Arm `diag_ascii_byte` Differential Parity ---

fn expected_diag_ascii_byte(b: i64) -> u8 {
    match b {
        9 => b'\t',
        10 => b'\n',
        13 => b'\r',
        32..=126 => b as u8,
        _ => b'?',
    }
}

fn build_rust_diag_ascii_src() -> String {
    let mut s = String::from("diag_ascii_byte(b: int) -> Utf8String = match b {\n");
    for &(k, lit) in &[(9, "\\t"), (10, "\\n"), (13, "\\r")] {
        let _ = writeln!(s, "    {k} -> \"{lit}\",");
    }
    for b in 32_u8..=126 {
        let esc = match b {
            b'"' => "\\\"".to_owned(),
            b'\\' => "\\\\".to_owned(),
            c => (c as char).to_string(),
        };
        let _ = writeln!(s, "    {b} -> \"{esc}\",");
    }
    s.push_str("    _ -> \"?\",\n};\nmain() -> Utf8String = diag_ascii_byte(65);\n");
    s
}

#[test]
fn rust_vs_zed_exact_strategy_and_diag_ascii_byte_256_parity() -> TestRes {
    // 1. Confirm Rust `zed-codegen` lowers 98-arm `diag_ascii_byte` to `.rodata` LUT (0 br_table).
    let clif = dump_rust_clif(&build_rust_diag_ascii_src())?;
    let fn0 = clif.split("; zed_fn_").nth(1).ok_or("missing CLIF fn0")?;
    assert!(fn0.contains(LUT_LOAD) && !fn0.contains("br_table"));
    assert!(fn0.matches("\nblock").count() <= 6);

    // 2. Verify pure-Zed `zed/compiler/match_switch.zed` produces exact 4-block Utf8Str `.rodata` LUT
    //    and bit-identical bytes across ALL 0..=255 + (-1, -1000, 1000, i64::MAX).
    let ms_src = link_match_switch_src()?;
    let ms_mode = detect_external_mode(&ms_src);
    let (lp, dot) = if ms_mode == SyntaxMode::DotAssign {
        ("", ".")
    } else {
        ("local ", "")
    };
    let probe = format!(
        "{ms_src}\n\n\
         main() -> (int, int, int, int, [int]) = {{\n\
             {lp}p = ms_compile_switch(ms_build_diag_ascii_input(false));\n\
             {lp}out = loop i {{\n\
                 while i < 256;\n\
                 initial {dot}acc: [int] = [];\n\
                 acc' = acc.push(ms_diag_ascii_byte_at(p, i));\n\
             }}.acc;\n\
             {lp}extra = out\n\
                 .push(ms_diag_ascii_byte_at(p, -1))\n\
                 .push(ms_diag_ascii_byte_at(p, -1000))\n\
                 .push(ms_diag_ascii_byte_at(p, 1000))\n\
                 .push(ms_diag_ascii_byte_at(p, 9223372036854775807));\n\
             (p.strategy, p.lut_kind, p.block_count, p.span, extra)\n\
         }};\n"
    );
    let want_bytes: Vec<String> = (0..256_i64)
        .chain([-1, -1000, 1000, i64::MAX])
        .map(|k| format!("int:{}", expected_diag_ascii_byte(k)))
        .collect();
    let want_canon = format!(
        "tuple:(int:0,int:2,int:4,int:118,array:[{}])",
        want_bytes.join(",")
    );
    assert_eq!(
        run_jit_canonical_with_mode("diag_ascii_256_zed", &probe, ms_mode)?,
        want_canon
    );

    // 3. Cross-check all 5 strategies + boxed `BoxedWord16` + non-uniform RC + range folding +
    //    sparse 512-arm binary search + boxed `Unknown` tag guard across workspace & bootstrap mirrors!
    let strat_probe = format!(
        "{ms_src}\n\n\
         main() -> (int, int, int, int, int, int, int, int, int, int) = {{\n\
             {lp}p_scal = ms_bench_plan_dense_lut(16);\n\
             {lp}p_mix = ms_compile_switch(ms_mk_input(0, true, false, false, true,\n\
                 [ms_mk_pat(0, 0, 0, 0), ms_mk_pat(0, 1, 1, 1), ms_mk_pat(0, 2, 2, 2), ms_mk_pat(0, 3, 3, 3)],\n\
                 [ms_mk_arm(0, true, 0, 2, 42, 0, 0, 7), ms_mk_arm(1, true, 1, 1, 1, 0, 0, 7),\n\
                  ms_mk_arm(2, true, 2, 4, 9, 0, 0, 7), ms_mk_arm(3, true, 0, 2, 99, 0, 0, 7)],\n\
                 ms_mk_arm(-1, true, 2, 4, 0, 0, 0, 7), []));\n\
             {lp}p_nonuni = ms_compile_switch(ms_mk_input(0, false, false, false, false,\n\
                 [ms_mk_pat(0, 0, 0, 0), ms_mk_pat(0, 1, 1, 1), ms_mk_pat(0, 2, 2, 2), ms_mk_pat(0, 3, 3, 3)],\n\
                 [ms_mk_arm(0, true, 0, 2, 10, 0, 0, 1), ms_mk_arm(1, true, 0, 2, 20, 0, 0, 2),\n\
                  ms_mk_arm(2, true, 0, 2, 30, 0, 0, 1), ms_mk_arm(3, true, 0, 2, 40, 0, 0, 1)],\n\
                 ms_mk_arm(-1, true, 0, 2, -1, 0, 0, 1), []));\n\
             {lp}p_bs512 = ms_bench_plan_sparse_bsearch(512);\n\
             {lp}p_sec = ms_compile_switch(ms_bench_build_dense_lut_input(8) with {{ secret_scrut = true }});\n\
             (p_scal.strategy, p_mix.strategy, p_mix.lut_kind,\n\
              ms_query_lut_tag_o1(p_mix, 2, 1), ms_query_lut_o1(p_mix, 1, 0),\n\
              p_nonuni.strategy, p_bs512.strategy, ms_query_bsearch_ologk(p_bs512, 2, 51100000),\n\
              p_sec.strategy, ms_query_scan(p_sec, 2, 5))\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical_with_mode("strat_matrix_zed", &strat_probe, ms_mode)?,
        "tuple:(int:0,int:0,int:1,int:1,int:0,int:1,int:2,int:511,int:4,int:5)"
    );
    Ok(())
}

// --- Test 3: Live x86-64 Hardware Execution + `/usr/bin/objdump` Audit ---

fn write_x64_c_harness(path: &std::path::Path) -> TestRes {
    fs::write(
        path,
        r#"#include <stdint.h>
#include <stdio.h>
extern int64_t zed_fn0(int64_t tag, int64_t key);
extern int64_t zed_fn1(int64_t key, int64_t y);
extern int64_t zed_fn2(int64_t key);
extern int64_t zed_fn3(int64_t tag, int64_t key);
int main(void) {
    if (zed_fn0(2, 10) != 100) return 1;
    if (zed_fn0(2, 12) != 300) return 2;
    if (zed_fn0(2, 15) != 600) return 3;
    if (zed_fn0(2, 9) != -7 || zed_fn0(2, 16) != -7) return 4;
    if (zed_fn0(2, INT64_MIN) != -7 || zed_fn0(2, INT64_MAX) != -7) return 5;
    if (zed_fn0(1, 10) != -7) return 6; /* boxed bool tag must NOT match int 10! */
    if (zed_fn1(0, 50) != 60 || zed_fn1(1, 50) != 70) return 7;
    if (zed_fn1(2, 50) != 45 || zed_fn1(3, 50) != 80) return 8; /* hole + arm */
    if (zed_fn1(-5, 50) != 45 || zed_fn1(99, 50) != 45) return 9;
    if (zed_fn2(0) != 2 || zed_fn2(1500000) != 77 || zed_fn2(3100000) != 157) return 10;
    if (zed_fn2(999) != -1 || zed_fn2(INT64_MIN) != -1 || zed_fn2(INT64_MAX) != -1) return 11;
    if (zed_fn3(2, 0) != 11 || zed_fn3(2, 3) != 44 || zed_fn3(2, 9) != -9) return 12;
    if (zed_fn3(1, 0) != -9) return 13; /* boxed tag mismatch in @cryptosafe! */
    puts("PURE_ZED_X64_SWITCH_HW_OK");
    return 0;
}
"#,
    )?;
    Ok(())
}

#[test]
fn x64_switch_emit_objdump_and_live_hardware_execution() -> TestRes {
    let sw_src = read_rel("zed/backend/x64/switch_lut.zed")?;
    let elf_src = read_rel("zed/backend/x64/elf64.zed")?;
    let driver = r#"
emit_switch_elf64() -> [int] = {
    f0 = x64_emit_rodata_lut_fn(10, [100, 200, 300, 400, 500, 600], -7, 2);
    f1 = x64_emit_jump_table_fn(0, [10, 20, 30], [0, 1, -1, 2], -5, -1);
    bs_k = loop i { while i < 32; initial .o: [int] = []; o' = o.push(i * 100000); }.o;
    bs_v = loop i { while i < 32; initial .o: [int] = []; o' = o.push(i * 5 + 2); }.o;
    f2 = x64_emit_bsearch_fn(bs_k, bs_v, -1, -1);
    f3 = x64_emit_cryptosafe_ct_fn([0, 1, 2, 3], [11, 22, 33, 44], -9, 2);
    cat = loop i { while i < f1.len; initial .o = f0; o' = o.push(f1[i] else #outOfBounds -> 0); }.o;
    o2 = cat.len;
    cat2 = loop i { while i < f2.len; initial .o = cat; o' = o.push(f2[i] else #outOfBounds -> 0); }.o;
    o3 = cat2.len;
    all = loop i { while i < f3.len; initial .o = cat2; o' = o.push(f3[i] else #outOfBounds -> 0); }.o;
    x64_emit_elf64(all, [0, f0.len, o2, o3], [f0.len, f1.len, f2.len, f3.len], [], false)
};
main() -> int = emit_switch_elf64().len;
"#;
    let combined = format!("{sw_src}\n\n{}\n\n{driver}", strip_main(&elf_src));
    let unit = compile_checked_unit("x64_switch_elf", &combined)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();
    let elf_bytes = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_switch_elf64")?;
    let summary = inspect_elf_summary(&elf_bytes)?;
    assert!(summary.text_bytes >= 256 && summary.symbol_count >= 4);

    let tmp = TempDirGuard::new("x64_switch_hw")?;
    let obj_path = tmp.path().join("switch_lut.o");
    fs::write(&obj_path, &elf_bytes)?;
    let objdump = Command::new("/usr/bin/objdump")
        .args(["-d", "-M", "intel"])
        .arg(&obj_path)
        .output()?;
    assert!(objdump.status.success(), "objdump failed");
    let disasm = String::from_utf8(objdump.stdout)?;
    assert!(disasm.contains("lea    rax,[rip+"), "missing RIP-rel lea");
    assert!(disasm.contains("movsxd rcx,DWORD PTR"), "missing JT movsxd");
    assert!(disasm.contains("jmp    rax"), "missing indirect jmp rax");
    let fn3_asm = disasm
        .split("<zed_fn3>:")
        .nth(1)
        .ok_or("missing <zed_fn3>:")?;
    assert!(fn3_asm.contains("cmovne"), "@cryptosafe missing cmovne");
    for bad in ["\tje ", "\tjne ", "\tjl ", "\tjae ", "\tjmp "] {
        assert!(
            !fn3_asm.contains(bad),
            "@cryptosafe zed_fn3 emitted forbidden branch `{bad}`:\n{fn3_asm}"
        );
    }

    let c_path = tmp.path().join("harness.c");
    let exe_path = tmp.path().join("run_x64_switch");
    write_x64_c_harness(&c_path)?;
    let cc = Command::new("/usr/bin/cc")
        .args(["-O2", "-no-pie"])
        .arg(&c_path)
        .arg(&obj_path)
        .arg("-o")
        .arg(&exe_path)
        .output()?;
    assert!(
        cc.status.success(),
        "cc link failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&exe_path).output()?;
    assert!(run.status.success(), "x86-64 hw run failed: {run:?}");
    assert_eq!(
        String::from_utf8(run.stdout)?.trim(),
        "PURE_ZED_X64_SWITCH_HW_OK"
    );
    Ok(())
}

// --- Test 4: Exact ARM64 4-Byte Word Decoding & Execution (`ADR`/`LDRSW`/`ADD`/`BR`/`CSEL`) ---

#[test]
fn arm64_switch_emit_word_decode_and_execution() -> TestRes {
    let a64_src = read_rel("zed/backend/arm64/switch_lut.zed")?;
    let driver = r#"
emit_a64_lut() -> [int] = arm64_emit_rodata_lut_fn(10, [100, 200, 300, 400], -7, 2);
emit_a64_jt() -> [int] = arm64_emit_jump_table_fn(0, [10, 20, 30], [0, 1, -1, 2], -5, 2);
emit_a64_bs() -> [int] = {
    ks = loop i { while i < 32; initial .o: [int] = []; o' = o.push(i * 100000); }.o;
    vs = loop i { while i < 32; initial .o: [int] = []; o' = o.push(i * 5 + 2); }.o;
    arm64_emit_bsearch_fn(ks, vs, -1, -1)
};
emit_a64_ct() -> [int] = arm64_emit_cryptosafe_ct_fn([0, 1, 2, 3], [11, 22, 33, 44], -9, 2);
main() -> int = arm64_switch_self_check();
"#;
    let unit = compile_checked_unit("arm64_switch", &format!("{a64_src}\n\n{driver}"))?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();

    let lut = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_lut")?;
    let (v, st) = decode_and_run_arm64_switch(&lut, &[2, 12])?;
    assert_eq!(v, 300);
    assert!(st.adr == 1 && st.ldr_lut == 1);
    assert_eq!(decode_and_run_arm64_switch(&lut, &[1, 12])?.0, -7);
    assert_eq!(decode_and_run_arm64_switch(&lut, &[2, i64::MIN])?.0, -7);

    let jt = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_jt")?;
    let (v_jt, st_jt) = decode_and_run_arm64_switch(&jt, &[2, 3, 50])?;
    assert_eq!(v_jt, 80);
    assert!(st_jt.adr == 1 && st_jt.ldrsw_jt == 1 && st_jt.br_indirect == 1);
    assert_eq!(decode_and_run_arm64_switch(&jt, &[2, 2, 50])?.0, 45);
    assert_eq!(decode_and_run_arm64_switch(&jt, &[1, 3, 50])?.0, 45);

    let bs = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_bs")?;
    assert_eq!(decode_and_run_arm64_switch(&bs, &[0])?.0, 2);
    assert_eq!(decode_and_run_arm64_switch(&bs, &[3_100_000])?.0, 157);
    assert_eq!(decode_and_run_arm64_switch(&bs, &[999])?.0, -1);

    let ct = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_a64_ct")?;
    let (v_ct, st_ct) = decode_and_run_arm64_switch(&ct, &[2, 3])?;
    assert_eq!(v_ct, 44);
    assert_eq!(
        st_ct.b_cond + st_ct.b_uncond + st_ct.br_indirect + st_ct.ldr_lut,
        0
    );
    assert!(st_ct.dit == 2 && st_ct.csel == 4 && st_ct.eor_wipe >= 5);
    assert_eq!(decode_and_run_arm64_switch(&ct, &[1, 3])?.0, -9);
    Ok(())
}

// --- Test 5: Live V8 `/usr/bin/node` Execution of Emitted Wasm32 `br_table` & LUT Modules ---

fn build_v8_switch_js(
    diag_w: &[u8],
    lut_w: &[u8],
    bt_w: &[u8],
    bs_w: &[u8],
    ct_w: &[u8],
) -> String {
    format!(
        r#"
const assert = require('node:assert/strict');
const mods = {{ diag: {diag}, lut: {lut}, bt: {bt}, bs: {bs}, ct: {ct} }};
for (const [k, b] of Object.entries(mods)) assert.equal(WebAssembly.validate(b), true, k);

const dInst = new WebAssembly.Instance(new WebAssembly.Module(mods.diag));
const mem = new Uint8Array(dInst.exports.memory.buffer);
const readCh = (k) => {{
  const desc = dInst.exports.dispatch(BigInt(k));
  const off = Number(desc >> 32n);
  const len = Number(desc & 0xffffffffn);
  assert.equal(len, 1);
  return mem[off];
}};
for (let b = 0; b < 256; b++) {{
  const want = (b === 9 || b === 10 || b === 13 || (b >= 32 && b <= 126)) ? b : 63;
  assert.equal(readCh(b), want, 'diag byte ' + b);
}}
for (const ex of [-1n, -1000n, 1000n, 9223372036854775807n]) {{
  const desc = dInst.exports.dispatch(ex);
  assert.equal(mem[Number(desc >> 32n)], 63);
}}

const lInst = new WebAssembly.Instance(new WebAssembly.Module(mods.lut));
assert.equal(lInst.exports.dispatch(2n, 10n), 100n);
assert.equal(lInst.exports.dispatch(2n, 13n), 400n);
assert.equal(lInst.exports.dispatch(2n, 99n), -7n);
assert.equal(lInst.exports.dispatch(1n, 10n), -7n);

const tInst = new WebAssembly.Instance(new WebAssembly.Module(mods.bt));
assert.equal(tInst.exports.dispatch(2n, 0n, 50n), 60n);
assert.equal(tInst.exports.dispatch(2n, 1n, 50n), 70n);
assert.equal(tInst.exports.dispatch(2n, 2n, 50n), 45n);
assert.equal(tInst.exports.dispatch(2n, 3n, 50n), 80n);
assert.equal(tInst.exports.dispatch(1n, 3n, 50n), 45n);

const bInst = new WebAssembly.Instance(new WebAssembly.Module(mods.bs));
assert.equal(bInst.exports.dispatch(0n), 2n);
assert.equal(bInst.exports.dispatch(6300000n), 317n);
assert.equal(bInst.exports.dispatch(999n), -1n);

const cInst = new WebAssembly.Instance(new WebAssembly.Module(mods.ct));
assert.equal(cInst.exports.dispatch(2n, 0n), 11n);
assert.equal(cInst.exports.dispatch(2n, 3n), 44n);
assert.equal(cInst.exports.dispatch(2n, 9n), -9n);
assert.equal(cInst.exports.dispatch(1n, 0n), -9n);
console.log('V8_WASM_SWITCH_BR_TABLE_ALL_PASS');
"#,
        diag = bytes_to_js_array(diag_w),
        lut = bytes_to_js_array(lut_w),
        bt = bytes_to_js_array(bt_w),
        bs = bytes_to_js_array(bs_w),
        ct = bytes_to_js_array(ct_w),
    )
}

#[test]
fn wasm_switch_br_table_and_rodata_lut_live_v8_execution() -> TestRes {
    let ms_src = link_match_switch_src()?;
    let ms_mode = detect_external_mode(&ms_src);
    let wasm_src = read_rel("zed/backend/wasm/switch_br_table.zed")?;
    let plan_driver = r#"
diag_plan_lo() -> int = ms_compile_switch(ms_build_diag_ascii_input(false)).lo;
diag_plan_u64() -> [int] = ms_compile_switch(ms_build_diag_ascii_input(false)).lut_u64;
diag_plan_blob() -> [int] = ms_compile_switch(ms_build_diag_ascii_input(false)).lut_str_blob;
diag_plan_def() -> int = ms_compile_switch(ms_build_diag_ascii_input(false)).default_desc;
main() -> int = ms_self_check();
"#;
    let plan_unit = compile_checked_unit_with_mode(
        "wasm_switch_v8_plan",
        &format!("{ms_src}\n\n{plan_driver}"),
        ms_mode,
    )?;
    let plan_jit = compile_unit_jit(&plan_unit)?;
    let wasm_driver = r#"
emit_wasm_diag_str_lut(lo: int, u64s: [int], blob: [int], def_desc: int) -> [int] =
    wasm_emit_rodata_lut_module(lo, u64s, blob, def_desc, -1);
emit_wasm_boxed_lut() -> [int] = wasm_emit_rodata_lut_module(10, [100, 200, 300, 400], [], -7, 2);
emit_wasm_br_table() -> [int] = wasm_emit_br_table_module(0, [10, 20, 30], [0, 1, -1, 2], -5, 2);
emit_wasm_bsearch() -> [int] = {
    ks = loop i { while i < 64; initial .o: [int] = []; o' = o.push(i * 100000); }.o;
    vs = loop i { while i < 64; initial .o: [int] = []; o' = o.push(i * 5 + 2); }.o;
    wasm_emit_bsearch_module(ks, vs, -1, -1)
};
emit_wasm_ct() -> [int] = wasm_emit_cryptosafe_select_module([0, 1, 2, 3], [11, 22, 33, 44], -9, 2);
main() -> int = wasm_switch_self_check();
"#;
    let unit = compile_checked_unit("wasm_switch_v8", &format!("{wasm_src}\n\n{wasm_driver}"))?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::default();

    let sym_lo = plan_unit.interner.get("diag_plan_lo").ok_or("missing lo")?;
    let sym_u64 = plan_unit
        .interner
        .get("diag_plan_u64")
        .ok_or("missing u64")?;
    let sym_blob = plan_unit
        .interner
        .get("diag_plan_blob")
        .ok_or("missing blob")?;
    let sym_def = plan_unit
        .interner
        .get("diag_plan_def")
        .ok_or("missing def")?;
    let w_lo = plan_jit.call_by_name_owned(sym_lo, &mut ctx, &[])?;
    let w_u64 = plan_jit.call_by_name_owned(sym_u64, &mut ctx, &[])?;
    let w_blob = plan_jit.call_by_name_owned(sym_blob, &mut ctx, &[])?;
    let w_def = plan_jit.call_by_name_owned(sym_def, &mut ctx, &[])?;
    let diag_w = call_jit_byte_vec_args(
        &unit,
        &jit,
        &mut ctx,
        "emit_wasm_diag_str_lut",
        &[&w_lo, &w_u64, &w_blob, &w_def],
    )?;
    for w in [w_lo, w_u64, w_blob, w_def] {
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "leaked diag plan words");
    let lut_w = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_wasm_boxed_lut")?;
    let bt_w = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_wasm_br_table")?;
    let bs_w = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_wasm_bsearch")?;
    let ct_w = call_jit_byte_vec(&unit, &jit, &mut ctx, "emit_wasm_ct")?;

    assert!(bt_w.contains(&0x0e), "br_table module missing opcode 0x0e");
    assert!(
        ct_w.contains(&0x1b),
        "@cryptosafe module missing select 0x1b"
    );
    let ct_code_pos = ct_w
        .windows(2)
        .position(|w| w[0] == 10 && w[1] > 8)
        .ok_or("missing code section in ct_w")?;
    let ct_code = &ct_w[ct_code_pos + 3..];
    for &(bad_op, name) in &[
        (0x0e, "br_table"),
        (0x04, "if"),
        (0x0d, "br_if"),
        (0x29, "i64.load"),
    ] {
        assert!(
            !ct_code.contains(&bad_op),
            "@cryptosafe Wasm code contains forbidden opcode {name} (0x{bad_op:02x})"
        );
    }
    let js = build_v8_switch_js(&diag_w, &lut_w, &bt_w, &bs_w, &ct_w);
    assert_eq!(run_node_script(&js)?, "V8_WASM_SWITCH_BR_TABLE_ALL_PASS");
    Ok(())
}

// --- Test 6: 4-Way Differential Parity, Stripped AOT ELF Audit & Fail-Closed Negatives ---

#[test]
fn selfhost_switch_4way_parity_elf_audit_and_negative_controls() -> TestRes {
    let ms_src = link_match_switch_src()?;
    let ms_mode = detect_external_mode(&ms_src);
    assert_4way_and_elf_with_mode(
        "r9_ms_ws_4way",
        &format!("{ms_src}\n\nmain() -> int = ms_self_check();\n"),
        "int:1",
        ms_mode,
    )?;
    for (tag, rel, fn_name) in [
        (
            "r9_ms_boot_4way",
            "zed/bootstrap_full/compiler/match_switch.zed",
            "bs_ms_self_check",
        ),
        (
            "r9_ms_x64_4way",
            "zed/backend/x64/switch_lut.zed",
            "x64_switch_self_check",
        ),
        (
            "r9_ms_arm64_4way",
            "zed/backend/arm64/switch_lut.zed",
            "arm64_switch_self_check",
        ),
        (
            "r9_ms_wasm_4way",
            "zed/backend/wasm/switch_br_table.zed",
            "wasm_switch_self_check",
        ),
    ] {
        let src = read_rel(rel)?;
        let mode = if rel.starts_with("zed/backend/") {
            SyntaxMode::DotAssign
        } else {
            detect_external_mode(&src)
        };
        assert_4way_and_elf_with_mode(
            tag,
            &format!("{src}\n\nmain() -> int = {fn_name}();\n"),
            "int:1",
            mode,
        )?;
    }

    // Fail-closed planner & backend negative controls (overflow, wide range, OOB, unsorted keys).
    let lp = if ms_mode == SyntaxMode::DotAssign {
        ""
    } else {
        "local "
    };
    let neg_probe = format!(
        "{ms_src}\n\n\
         main() -> (int, int, int, int, int, int, int, int) = {{\n\
             {lp}base = ms_bench_build_dense_lut_input(4);\n\
             {lp}i64_min = -9223372036854775807 - 1;\n\
             {lp}i64_max = 9223372036854775807;\n\
             {lp}e1 = ms_compile_switch(base with {{ patterns = [ms_mk_pat(9, 0, 0, 0)] }}).err_code;\n\
             {lp}e2 = ms_compile_switch(base with {{ patterns = [ms_mk_pat(2, 0, 5, 5)] }}).err_code;\n\
             {lp}e3 = ms_compile_switch(base with {{ patterns = [ms_mk_pat(1, 0, i64_min, i64_max)] }}).err_code;\n\
             {lp}e5 = ms_compile_switch(base with {{ patterns = [ms_mk_pat(0, 99, 0, 0)] }}).err_code;\n\
             {lp}e6 = ms_compile_switch(ms_mk_input(0, false, false, false, true,\n\
                 [ms_mk_pat(0, 0, 0, 0), ms_mk_pat(0, 0, 1, 1), ms_mk_pat(0, 0, 2, 2)],\n\
                 [ms_mk_arm(0, true, 4, 0, 0, 0, 99, 0)],\n\
                 ms_mk_arm(-1, true, 4, 0, 0, 0, 1, 0), [65])).err_code;\n\
             {lp}e7 = ms_compile_switch(base with {{ scrut_kind = 9 }}).err_code;\n\
             {lp}e8 = ms_compile_switch(base with {{ patterns = [] }}).err_code;\n\
             {lp}uns = ms_compile_switch(base with {{\n\
                 patterns = [ms_mk_pat(0, 2, 100000, 100000), ms_mk_pat(0, 1, 0, 0), ms_mk_pat(0, 3, 100000, 100000)]\n\
             }});\n\
             (e1, e2, e3, e5, e6, e7, e8, ms_query_scan(uns, 2, 100000))\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical_with_mode("ms_neg_controls", &neg_probe, ms_mode)?,
        "tuple:(int:1,int:2,int:3,int:5,int:6,int:7,int:8,int:2)"
    );
    Ok(())
}

// --- Test 7: Boundary Hardening (`i64::MIN`/`i64::MAX`/Negative Base) & Bootstrap Parity ---

#[test]
fn selfhost_edge_cases_and_bootstrap_strategy_parity() -> TestRes {
    let ms_src = link_match_switch_src()?;
    let ms_mode = detect_external_mode(&ms_src);
    let bs_src = read_rel("zed/bootstrap_full/compiler/match_switch.zed")?;
    let bs_mode = detect_external_mode(&bs_src);
    let lp_ms = if ms_mode == SyntaxMode::DotAssign {
        ""
    } else {
        "local "
    };
    let lp_bs = if bs_mode == SyntaxMode::DotAssign {
        ""
    } else {
        "local "
    };

    // Negative base `-2..=3`, `i64::MAX - 3..=i64::MAX`, and `i64::MIN..<i64::MIN` empty range.
    let ws_edge = format!(
        "{ms_src}\n\n\
         main() -> (int, int, int, int, int, int, int) = {{\n\
             {lp_ms}base = ms_bench_build_dense_lut_input(4);\n\
             {lp_ms}imin = -9223372036854775807 - 1;\n\
             {lp_ms}imax = 9223372036854775807;\n\
             {lp_ms}neg_p = ms_compile_switch(base with {{\n\
                 patterns = [ms_mk_pat(1, 0, -2, 0), ms_mk_pat(1, 1, 1, 3)],\n\
             }});\n\
             {lp_ms}hi_p = ms_compile_switch(base with {{\n\
                 patterns = [ms_mk_pat(1, 0, imax - 3, imax)],\n\
             }});\n\
             {lp_ms}min_empty = ms_compile_switch(base with {{\n\
                 patterns = [ms_mk_pat(2, 0, imin, imin)],\n\
             }});\n\
             (neg_p.strategy, neg_p.lo, ms_query_lut_o1(neg_p, 2, -2),\n\
              ms_query_lut_o1(neg_p, 2, 3), hi_p.strategy,\n\
              ms_query_lut_o1(hi_p, 2, imax), min_empty.err_code)\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical_with_mode("ms_ws_edges", &ws_edge, ms_mode)?,
        "tuple:(int:0,int:-2,int:3,int:10,int:0,int:3,int:2)"
    );

    // Bootstrap standalone mirror must match workspace strategies across all 5 tiers + edges.
    let bs_edge = format!(
        "{bs_src}\n\n\
         mk_barm(id: int, cst: bool, pay: int) -> BsMsArm = BsMsArm(\n\
             arm_idx: id, is_const: cst, val_kind: 0, val_tag: 2,\n\
             val_payload: pay, str_off: 0, str_len: 0, rc_sig: 0,\n\
         );\n\
         main() -> (int, int, int, int, int, int, int, int, int) = {{\n\
             {lp_bs}imin = -9223372036854775807 - 1;\n\
             {lp_bs}imax = 9223372036854775807;\n\
             {lp_bs}base = BsMsInput(\n\
                 scrut_kind: 0, scrut_boxed: false, cryptosafe: false, secret_scrut: false,\n\
                 out_boxed: false,\n\
                 patterns: [BsMsPat(kind: 1, arm_idx: 0, lo: -2, hi: 0),\n\
                            BsMsPat(kind: 1, arm_idx: 1, lo: 1, hi: 3)],\n\
                 arms: [mk_barm(0, true, 7), mk_barm(1, true, 14)],\n\
                 default_arm: mk_barm(-1, true, -1), str_blob: [],\n\
             );\n\
             {lp_bs}p0 = bs_plan_switch(base);\n\
             {lp_bs}p1 = bs_plan_switch(base with {{ arms = [mk_barm(0, false, 7), mk_barm(1, true, 14)] }});\n\
             {lp_bs}p2 = bs_plan_switch(base with {{\n\
                 patterns = [BsMsPat(kind: 0, arm_idx: 0, lo: 0, hi: 0),\n\
                             BsMsPat(kind: 0, arm_idx: 1, lo: 10000, hi: 10000),\n\
                             BsMsPat(kind: 0, arm_idx: 0, lo: 20000, hi: 20000),\n\
                             BsMsPat(kind: 0, arm_idx: 1, lo: 30000, hi: 30000),\n\
                             BsMsPat(kind: 0, arm_idx: 0, lo: 40000, hi: 40000)],\n\
             }});\n\
             {lp_bs}p3 = bs_plan_switch(base with {{ patterns = [BsMsPat(kind: 0, arm_idx: 0, lo: 0, hi: 0)] }});\n\
             {lp_bs}p4 = bs_plan_switch(base with {{ secret_scrut = true }});\n\
             {lp_bs}hi = bs_plan_switch(base with {{ patterns = [BsMsPat(kind: 1, arm_idx: 0, lo: imax - 3, hi: imax)] }});\n\
             {lp_bs}em = bs_plan_switch(base with {{ patterns = [BsMsPat(kind: 2, arm_idx: 0, lo: imin, hi: imin)] }});\n\
             (p0.strategy, p1.strategy, p2.strategy, p3.strategy, p4.strategy,\n\
              bs_eval_lut_o1(p0, 2, -2), bs_eval_bsearch(p2, 2, 30000),\n\
              bs_eval_lut_o1(hi, 2, imax), em.err_code)\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical_with_mode("ms_bs_edges", &bs_edge, bs_mode)?,
        "tuple:(int:0,int:1,int:2,int:3,int:4,int:7,int:1,int:7,int:2)"
    );
    Ok(())
}

// --- Test 8: Fail-Closed Negative Controls Across All 3 Self-Hosted Backends ---

#[test]
fn selfhost_backends_fail_closed_negative_controls() -> TestRes {
    let x64_src = read_rel("zed/backend/x64/switch_lut.zed")?;
    let arm_src = read_rel("zed/backend/arm64/switch_lut.zed")?;
    let wasm_src = read_rel("zed/backend/wasm/switch_br_table.zed")?;
    let probe = format!(
        "{x64_src}\n\n{arm_src}\n\n{wasm_src}\n\n\
         main() -> (int, int, int, int, int, int, int, int, int, int) = {{\n\
             x_tag = x64_emit_rodata_lut_fn(0, [1, 2, 3], -1, -2).len;\n\
             x_jt  = x64_emit_jump_table_fn(0, [10], [0, 5], -1, -1).len;\n\
             x_bs  = x64_emit_bsearch_fn([5, 2, 9], [1, 2, 3], -1, -1).len;\n\
             a_tag = arm64_emit_rodata_lut_fn(0, [1, 2, 3], -1, -2).len;\n\
             a_jt  = arm64_emit_jump_table_fn(0, [10], [0, -2], -1, -1).len;\n\
             a_bs  = arm64_emit_bsearch_fn([10, 10], [1, 2], -1, -1).len;\n\
             w_tag = wasm_emit_rodata_lut_module(0, [1, 2, 3], [], -1, -2).len;\n\
             w_str = wasm_emit_rodata_lut_module(0, [99], [65, 66], 0, -1).len;\n\
             w_byt = wasm_emit_rodata_lut_module(0, [1], [256], 0, -1).len;\n\
             w_bs  = wasm_emit_bsearch_module([9, 3], [1, 2], -1, -1).len;\n\
             (x_tag, x_jt, x_bs, a_tag, a_jt, a_bs, w_tag, w_str, w_byt, w_bs)\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical("ms_backend_neg", &probe)?,
        "tuple:(int:0,int:0,int:0,int:0,int:0,int:0,int:0,int:0,int:0,int:0)"
    );
    Ok(())
}
