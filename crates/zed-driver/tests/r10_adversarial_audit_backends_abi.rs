//! Adversarial soundness, ABI, regalloc, and `@cryptosafe` audit regression tests for
//! `zed/backend/{x64_full,arm64_full,wasm_full}/` and `zed/lib/arch/`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_be_audit_{tag}_{}_{}",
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
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn stage_dir_with_driver(
    rel_dir: &str,
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join(rel_dir);
    let manifest = src_dir.join("zed.manifest");
    if manifest.exists() {
        fs::copy(&manifest, tmp.path().join("zed.manifest"))?;
        for entry in fs::read_dir(&src_dir)? {
            let p = entry?.path();
            if p.extension().is_some_and(|e| e == "zed") {
                let name = p.file_name().ok_or("missing filename")?;
                fs::copy(&p, tmp.path().join(name))?;
            }
        }
    } else {
        fs::copy(
            repo_root().join("zed/lib/zed.manifest"),
            tmp.path().join("zed.manifest"),
        )?;
        let sub = tmp.path().join("arch");
        fs::create_dir_all(&sub)?;
        for entry in fs::read_dir(&src_dir)? {
            let p = entry?.path();
            if p.extension().is_some_and(|e| e == "zed") {
                let name = p.file_name().ok_or("missing filename")?;
                fs::copy(&p, sub.join(name))?;
            }
        }
    }
    let entry = tmp.path().join("_audit_driver.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

fn compile_and_run_i64(rel_dir: &str, tag: &str, driver_src: &str) -> Result<i64, Box<dyn Error>> {
    let (_tmp, entry) = stage_dir_with_driver(rel_dir, tag, driver_src)?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym = unit
        .interner
        .get("audit_main")
        .ok_or("missing audit_main")?;
    let args: [&OwnedWord; 0] = [];
    let out = jit.call_by_name_owned(sym, &mut ctx, &args)?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("audit_main did not return int")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] RC leak detected");
    Ok(val)
}

#[test]
fn repro_x64_full_audit_bugs() -> TestRes {
    let driver = r#"
import branch_relax.{x64_bbuf_jmp, x64_bbuf_label, x64_bbuf_new, x64_bbuf_push_nops, x64_relax_and_emit};
import bytes_util.{OP_BMI_ANDN, OP_BMI_BZHI};
import decode.{decode_inst};
import encode.{encode_inst};
import inst.{OP_MOVZX_R64_R8, OP_RET, OP_SETCC, OP_VPERMB, inst_evex, mk_inst, x64_inst_eq};
import ir.{IR_ADD, IR_AND, IR_CONST_I64, IR_PARAM, IR_RET, IR_SHL, IR_SUB, IR_WIPE, IR_XOR, IrFunc, TY_I64};
import isa_tiers.{FEAT_AVX512VBMI, TIER_V3_PLUS_MASK, TIER_V4_SKYLAKE_MASK};
import mop_verify.{verify_machine_code};
import pipeline.{compile_ir_func};
import superopt.{x64_lower_range_check_u64};

local has_op(bs: [int], target_op: int) -> bool = loop st {
  initial .off = 0; initial .found = false;
  while off < bs.len && !found;
  match decode_inst(bs, off) {
    #decodeError -> { off' = bs.len; },
    d -> { if d.inst.op == target_op { found' = true; }; off' = d.next_off; },
  };
}.found;

audit_main() -> int {
  f_bzhi = IrFunc(
    num_blocks: 1, block_start: [0], block_len: [8],
    ops: [IR_PARAM, IR_PARAM, IR_CONST_I64, IR_ADD, IR_SHL, IR_SUB, IR_AND, IR_RET],
    a0: [0, 1, 0, 1, 2, 4, 0, 6], a1: [-1, -1, -1, 2, 3, 2, 5, -1], a2: [-1, -1, -1, -1, -1, -1, -1, -1],
    imm: [0, 1, 1, 0, 0, 0, 0, 0], types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
    secret: [0, 0, 0, 0, 0, 0, 0, 0], phi_dsts: [], phi_srcs: [], call_args: [],
    cryptosafe: false, host_features: TIER_V3_PLUS_MASK,
  );
  b1a = match compile_ir_func(f_bzhi, 5, 4, 13) {
    #invalidIr -> 0, #cryptoViolation -> 0,
    cf -> if !has_op(cf.code, OP_BMI_BZHI) then 1 else 0,
  };

  f_wipe = IrFunc(
    num_blocks: 1, block_start: [0], block_len: [7],
    ops: [IR_PARAM, IR_PARAM, IR_CONST_I64, IR_XOR, IR_WIPE, IR_AND, IR_RET],
    a0: [0, 1, 0, 0, 0, 3, 5], a1: [-1, -1, -1, 2, -1, 1, -1], a2: [-1, -1, -1, -1, -1, -1, -1],
    imm: [0, 1, -1, 0, 0, 0, 0], types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
    secret: [0, 0, 0, 0, 0, 0, 0], phi_dsts: [], phi_srcs: [], call_args: [],
    cryptosafe: false, host_features: TIER_V3_PLUS_MASK,
  );
  b1b = match compile_ir_func(f_wipe, 5, 4, 13) {
    #invalidIr -> 0, #cryptoViolation -> 0,
    cf -> if !has_op(cf.code, OP_BMI_ANDN) then 2 else 0,
  };

  b2 = match x64_lower_range_check_u64(0, 1, 10, 50) {
    #noMatch -> 0,
    xs -> {
      n = xs.len;
      last = xs[n - 1] else #outOfBounds -> mk_inst(0, 0, 0, 0, 0, 0, 0, 0);
      prev = xs[n - 2] else #outOfBounds -> mk_inst(0, 0, 0, 0, 0, 0, 0, 0);
      rt_ok = match encode_inst(last) {
        #invalidInst -> false,
        bs -> match decode_inst(bs, 0) {
          #decodeError -> false,
          d -> d.next_off == bs.len && x64_inst_eq(d.inst, last),
        },
      };
      if prev.op == OP_SETCC && last.op == OP_MOVZX_R64_R8
        && last.dst == 0 && last.src == 0 && rt_ok then 4 else 0
    },
  };

  vpermb_512 = inst_evex(OP_VPERMB, 0, 1, 2, 2, 0, 0, 0);
  ret_i = mk_inst(OP_RET, 0, 0, 0, 0, 0, 0, 0);
  b3 = match encode_inst(vpermb_512) {
    #invalidInst -> 0,
    e0 -> match encode_inst(ret_i) {
      #invalidInst -> 0,
      e1 -> {
        code = loop k {
          initial .out = e0; while k < e1.len;
          out' = out.push(e1[k] else #outOfBounds -> 0);
        }.out;
        match verify_machine_code(code, [], bitOr(TIER_V4_SKYLAKE_MASK, FEAT_AVX512VBMI), false, 0, 0) {
          #isaViolation -> 8, _ -> 0,
        }
      },
    },
  };

  b4a = match x64_relax_and_emit(x64_bbuf_jmp(x64_bbuf_push_nops(x64_bbuf_new(1), 4), 0)) {
    #invalidBranch -> 16, _ -> 0
  };
  b4b = match x64_relax_and_emit(x64_bbuf_label(x64_bbuf_label(x64_bbuf_new(1), 0), 0)) {
    #invalidBranch -> 32, _ -> 0
  };
  b1a + b1b + b2 + b3 + b4a + b4b
}
"#;
    let mask = compile_and_run_i64("zed/backend/x64_full", "x64_audit", driver)?;
    assert_eq!(mask, 63, "x64_full audit bitmask failed: {mask:#b}");
    Ok(())
}

#[test]
fn repro_arm64_full_audit_bugs() -> TestRes {
    let driver = r#"
import ct_verify.{verify_ct_dit_with_relocs};
import decode.{decode_word};
import encode.{encode_inst, mk_inst};
import ir.{IrFunc, vty_i64, vty_void, vty_word_pair};
import isa_tiers.{feat_dit};
import lower.{arm64_compile_cfg_fn};
import mop_verify.{verify_meets};
import superopt.{arm64_lower_dit_clamp};

audit_main() -> int {
  f_wp = IrFunc(
    num_blocks: 1, cryptosafe: true, host_feats: feat_dit(), max_gpr: 8, max_fp: 4,
    ops: [2, 2, 45, 50], a0: [-1, -1, 0, 2], a1: [-1, -1, 1, -1], a2: [-1, -1, -1, -1],
    imm: [0, 1, 0, 0], aux: [0, 0, 0, 0], blk: [0, 0, 0, 0],
    vty: [vty_i64(), vty_i64(), vty_word_pair(), vty_void()],
    is_secret: [0, 0, 0, 0], edge_start: [], edge_len: [], edge_srcs: [], edge_dsts: [],
    call_args: [], rodata_words: [], switch_targets: [],
  );
  img_wp = arm64_compile_cfg_fn(f_wp);
  wiped_x1 = loop i {
    initial .hit = false; while i < img_wp.words.len;
    d = decode_word(img_wp.words[i] else #outOfBounds -> -1);
    if d.op == 17 && d.rd == 1 && d.rn == 1 && d.rm == 1 { hit' = true; };
  }.hit;
  b5 = if img_wp.status == 0 && !wiped_x1 then 1 else 0;

  f_clob = IrFunc(
    num_blocks: 1, cryptosafe: false, host_feats: 0, max_gpr: 8, max_fp: 4,
    ops: [2, 0, 12, 40, 5, 50], a0: [-1, -1, 0, 0, 3, 4], a1: [-1, -1, 1, 0, 2, -1],
    a2: [-1, -1, -1, 0, -1, -1], imm: [0, 3, 0, 1004, 0, 0], aux: [0, 0, 0, 0, 0, 0],
    blk: [0, 0, 0, 0, 0, 0], vty: [vty_i64(), vty_i64(), vty_i64(), vty_i64(), vty_i64(), vty_void()],
    is_secret: [0, 0, 0, 0, 0, 0], edge_start: [], edge_len: [], edge_srcs: [], edge_dsts: [],
    call_args: [], rodata_words: [], switch_targets: [],
  );
  img_clob = arm64_compile_cfg_fn(f_clob);
  has_shifted_add = loop i {
    initial .hit = false; while i < img_clob.words.len;
    d = decode_word(img_clob.words[i] else #outOfBounds -> -1);
    if d.op == 1 && d.shift == 3 { hit' = true; };
  }.hit;
  b6 = if img_clob.status == 0 && !has_shifted_add then 2 else 0;

  cw = arm64_lower_dit_clamp(3, 1, 2, 3);
  d0 = decode_word(cw[0] else #outOfBounds -> -1);
  d1 = decode_word(cw[1] else #outOfBounds -> -1);
  d2 = decode_word(cw[2] else #outOfBounds -> -1);
  d3 = decode_word(cw[3] else #outOfBounds -> -1);
  b7 = if cw.len == 4 && d0.op == 9 && d0.rm == 3 && d1.op == 21
    && d2.op == 9 && d2.rm == 2 && d3.op == 21 then 4 else 0;

  bad_sdiv = [
    encode_inst(mk_inst(34, 29, 31, 0, 30, -16, 0, 0)),
    encode_inst(mk_inst(0, 29, 31, 0, 0, 0, 0, 0)),
    encode_inst(mk_inst(69, 17, 0, 0, 0, 12, 0, 0)),
    encode_inst(mk_inst(23, 0, 0, 0, 0, 101, 0, 0)),
    encode_inst(mk_inst(73, 0, 0, 0, 0, 101, 0, 0)),
    encode_inst(mk_inst(23, 17, 0, 0, 0, 0, 0, 0)),
    encode_inst(mk_inst(67, 0, 0, 0, 0, 24, 14, 0)),
    encode_inst(mk_inst(75, 0, 0, 0, 0, 0, 0, 0)),
    encode_inst(mk_inst(75, 0, 0, 0, 0, 0, 0, 0)),
    encode_inst(mk_inst(67, 0, 0, 0, 0, 12, 14, 0)),
    encode_inst(mk_inst(75, 0, 0, 0, 0, 0, 0, 0)),
    encode_inst(mk_inst(73, 0, 0, 0, 0, 102, 0, 0)),
    encode_inst(mk_inst(13, 16, 16, 17, 0, 0, 0, 0)),
    encode_inst(mk_inst(35, 29, 31, 0, 30, 16, 0, 0)),
    encode_inst(mk_inst(72, 0, 30, 0, 0, 0, 0, 0)),
  ];
  b8 = if !verify_meets(bad_sdiv).ok then 8 else 0;

  // Test x18 (bit 18) is NOT tainted on BL in ct_verify (x1..x17 scrubbed; x18 untouched).
  ct_bl_ws = loop r {
    initial .w = [
      encode_inst(mk_inst(34, 29, 31, 0, 30, -16, 0, 0)),
      encode_inst(mk_inst(0, 29, 31, 0, 0, 0, 0, 0)),
      encode_inst(mk_inst(74, 0, 0, 0, 0, 1, 0, 0)),
      encode_inst(mk_inst(66, 0, 0, 0, 0, 0, 0, 0)),
      encode_inst(mk_inst(74, 0, 0, 0, 0, 1, 0, 0)),
    ];
    while r < 17;
    reg = r + 1;
    w' = w.push(encode_inst(mk_inst(17, reg, reg, reg, 0, 0, 0, 0)));
  }.w.push(encode_inst(mk_inst(74, 0, 0, 0, 0, 0, 0, 0)))
    .push(encode_inst(mk_inst(35, 29, 31, 0, 30, 16, 0, 0)))
    .push(encode_inst(mk_inst(72, 0, 30, 0, 0, 0, 0, 0)));
  b9 = if verify_ct_dit_with_relocs(ct_bl_ws, [12], 0).ok then 16 else 0;

  b5 + b6 + b7 + b8 + b9
}
"#;
    let mask = compile_and_run_i64("zed/backend/arm64_full", "arm64_audit", driver)?;
    assert_eq!(mask, 31, "arm64_full audit bitmask failed: {mask:#b}");
    Ok(())
}

#[test]
fn repro_wasm_full_audit_bugs() -> TestRes {
    let driver = r#"
import leb128.{append_bytes};
import lower.{lower_zir_module};
import lower_ir.{ZIR_I64_CONST, ZIR_I64_MUL, ZIR_LOCAL_GET, ZirFunc, ZirModule};
import sections.{
  VAL_I32, emit_code_section, emit_data_section, emit_export_section, emit_function_section,
  emit_import_section, emit_memory_section, emit_type_section, encode_code_body,
  encode_export_entry, encode_func_import, encode_func_type, validate_core_module, wasm_core_header,
};
import validate_ct.{verify_wasm_module_ct};
import wasip2.{emit_wasip2_component};

audit_main() -> int {
  f_oob = ZirFunc(
    export_name: "oob", param_types: [], local_types: [], ret_type: 126,
    ops: [ZIR_LOCAL_GET, ZIR_I64_CONST, ZIR_I64_MUL], arg0: [99, 0, 0], arg1: [0, 0, 0],
  );
  m_oob = ZirModule(
    funcs: [f_oob], mem_pages: 0, data_bytes: [], br_tables: [],
    is_cryptosafe: false, use_gc: false,
  );
  b10 = match lower_zir_module(m_oob) { #wasmInvalidZirOp -> 1, _ -> 0 };

  t0 = encode_func_type([], [VAL_I32(), VAL_I32()]);
  t1 = encode_func_type([], [VAL_I32()]);
  mv_mod = append_bytes(
    append_bytes(
      append_bytes(
        append_bytes(wasm_core_header(), emit_type_section(2, append_bytes(t0, t1))),
        emit_import_section(1, encode_func_import("env", "pair", 0)),
      ),
      emit_function_section([1]),
    ),
    emit_code_section(1, encode_code_body([0, 16, 0, 106, 11])),
  );
  b11a = match verify_wasm_module_ct(mv_mod, 0) { #cryptosafeViolation -> 0, _ -> 2 };

  ps32 = loop i { initial .out: [int] = []; while i < 32; out' = out.push(VAL_I32()); }.out;
  m32 = append_bytes(
    append_bytes(
      append_bytes(wasm_core_header(), emit_type_section(1, encode_func_type(ps32, [VAL_I32()]))),
      emit_function_section([0]),
    ),
    emit_code_section(1, encode_code_body([0, 32, 31, 4, VAL_I32(), 65, 1, 5, 65, 2, 11, 11])),
  );
  b11b = match verify_wasm_module_ct(m32, 2147483648) { #cryptosafeViolation -> 4, _ -> 0 };

  m_hi = append_bytes(
    append_bytes(
      append_bytes(wasm_core_header(), emit_memory_section(1, 0)),
      emit_export_section(1, encode_export_entry("memory", 2, 0)),
    ),
    emit_data_section(2147483648, [1]),
  );
  b12 = match validate_core_module(m_hi) {
    #wasmBadHeader -> 0, #wasmBadSection -> 0, #wasmBadOrder -> 0, #wasmTruncated -> 0, _ -> 8,
  };

  b13 = match emit_wasip2_component(7, false) {
    #permissionDenied -> 0,
    #cryptosafeViolation -> 0,
    comp -> {
      has_ge_u = loop i {
        initial .hit = false; while i + 4 < comp.len && !hit;
        if (comp[i] else #outOfBounds -> 0) == 16 && (comp[i + 1] else #outOfBounds -> 0) == 0
          && (comp[i + 2] else #outOfBounds -> 0) == 66 && (comp[i + 3] else #outOfBounds -> 0) == 0
          && (comp[i + 4] else #outOfBounds -> 0) == 90 { hit' = true; };
      }.hit;
      if has_ge_u then 16 else 0
    },
  };
  b10 + b11a + b11b + b12 + b13
}
"#;
    let mask = compile_and_run_i64("zed/backend/wasm_full", "wasm_audit", driver)?;
    assert_eq!(mask, 31, "wasm_full audit bitmask failed: {mask:#b}");
    Ok(())
}

#[test]
fn repro_lib_arch_audit_bugs() -> TestRes {
    let driver = r#"
import arch.ffi_bridge.{utf8_to_utf16le_checked};
import arch.macos.{macos_check_confined_path};
import arch.windows.{windows_check_confined_path};

audit_main() -> int {
  b14 = match utf8_to_utf16le_checked([-1]) { #invalidUtf8 -> 1, _ -> 0 };
  b15a = match macos_check_confined_path([47], [47, 97], false) { #ok -> 2, _ -> 0 };
  b15b = match windows_check_confined_path([67, 58, 92], [67, 58, 92, 97], false) { #ok -> 4, _ -> 0 };
  nc_mac = match macos_check_confined_path([47, 116, 109, 112], [47, 116, 109, 112, 50], false) {
    #pathTraversal -> 8, _ -> 0,
  };
  nc_win = match windows_check_confined_path([67, 58, 92, 97], [67, 58, 92, 97, 50], false) {
    #pathTraversal -> 16, _ -> 0,
  };
  b14 + b15a + b15b + nc_mac + nc_win
}
"#;
    let mask = compile_and_run_i64("zed/lib/arch", "arch_audit", driver)?;
    assert_eq!(mask, 31, "lib/arch audit bitmask failed: {mask:#b}");
    Ok(())
}

#[test]
fn audit_backends_4way_parity_and_aot_size() -> TestRes {
    let driver = r#"
import arch.ffi_bridge.{utf8_to_utf16le_checked};
import arch.macos.{macos_check_confined_path};
import arch.windows.{windows_check_confined_path};

main() -> int {
  a = match utf8_to_utf16le_checked([-1]) { #invalidUtf8 -> 10, _ -> 0 };
  b = match macos_check_confined_path([47], [47, 97], false) { #ok -> 20, _ -> 0 };
  c = match windows_check_confined_path([67, 58, 92], [67, 58, 92, 97], false) { #ok -> 12, _ -> 0 };
  a + b + c
}
"#;
    let (_tmp, entry) = stage_dir_with_driver("zed/lib/arch", "4way_arch", driver)?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(!ws.has_errors());
    let linked = link_workspace_to_source(&ws);
    let report =
        verify_differential_with_mode("audit_4way", &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(report.kernel_canonical, "int:42");
    assert_eq!(report.jit_pre_pe_canonical, "int:42");
    assert_eq!(report.jit_post_pe_canonical, "int:42");
    assert_eq!(report.aot_canonical, "int:42");
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF exceeded 1 MB: {} bytes",
        report.aot_size_bytes
    );
    Ok(())
}
