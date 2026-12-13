//! Wave O5-A end-to-end integration tests proving Z3-verified ISA superopt rules are wired into
//! all three pure-Zed backends (`x64_full`, `arm64_full`, `wasm_full`) with strict CPU-tier gating,
//! `@cryptosafe` DOIT/DIT/CT preservation, native x86-64 hardware execution, and 4-way differential
//! parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `live_objects == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_o5a_{tag}_{}_{}",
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

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn stage_backend_driver(
    backend: &str,
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join("zed/backend").join(backend);
    fs::copy(
        src_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            let name = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    let driver = tmp.path().join("_o5a_driver.zed");
    fs::write(&driver, driver_src)?;
    Ok((tmp, driver))
}

fn compile_driver(tag: &str, driver: &Path) -> Result<(String, CompiledUnit), Box<dyn Error>> {
    let ws = load_workspace_from_file(driver, &dot_pkg_config())?;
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
    Ok((linked, unit))
}

fn compile_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?)
}

fn run_jit_int(unit: &CompiledUnit, fn_name: &str) -> Result<i64, Box<dyn Error>> {
    let jit = compile_jit(unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let args: [&OwnedWord; 0] = [];
    let out = jit.call_by_name_owned(sym, &mut ctx, &args)?;
    let v = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or_else(|| format!("`{fn_name}` did not return int"))?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in {fn_name}");
    Ok(v)
}

fn run_jit_bytes(unit: &CompiledUnit, fn_name: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let jit = compile_jit(unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let args: [&OwnedWord; 0] = [];
    let out = jit.call_by_name_owned(sym, &mut ctx, &args)?;
    let bytes = {
        let wref = out.as_ref(&ctx.heap)?;
        let items = match ctx.heap.inspect_obj_tag(wref)? {
            ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                ctx.heap.inspect_pvec_items(wref)?
            }
            ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
            ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(wref)?,
            other => return Err(format!("unexpected tag {other:?} from `{fn_name}`").into()),
        };
        let mut buf = Vec::with_capacity(items.len());
        for item in items {
            let v = item
                .as_word()
                .as_int()
                .ok_or("non-int element in byte array")?;
            buf.push(u8::try_from(v)?);
        }
        buf
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in {fn_name}");
    Ok(bytes)
}

#[test]
fn wave_o5a_x64_full_superopt_tiers_cryptosafe_and_native_hw_exec() -> TestRes {
    let driver_src = r#"
import bytes_util.{OP_BMI_ANDN, OP_BMI_BLSR, OP_LEA_SIB};
import decode.{decode_inst};
import elf64.{Elf64Input, compose_units, elf64_emit_object};
import inst.{CC_L};
import ir.{IR_AND, IR_CMP, IR_CONST_I64, IR_MUL, IR_NEG, IR_PARAM, IR_RET, IR_SELECT, IR_SUB, IR_WIPE, IR_XOR, IrFunc, TY_I64};
import isa_tiers.{FEAT_BMI1, FEAT_BMI2, TIER_BASELINE_MASK};
import mop_verify.{verify_machine_code};
import pipeline.{compile_and_verify_fn, compile_ir_func};
import superopt_peephole.{x64_superopt_roundtrip_check};

local count_op(bytes: [int], target_op: int) -> int = loop {
  initial pos = 0;
  initial .cnt = 0;
  while pos < bytes.len;
  (op, nxt) = match decode_inst(bytes, pos) {
    #decodeError -> (-1, pos),
    d -> (d.inst.op, d.next_off),
  };
  if op < 0 || nxt <= pos {
    break;
  };
  if op == target_op {
    cnt' = cnt + 1;
  };
  pos' = nxt;
}.cnt;

local count_bmi_ops(bytes: [int]) -> int = loop {
  initial pos = 0;
  initial .cnt = 0;
  while pos < bytes.len;
  (op, nxt) = match decode_inst(bytes, pos) {
    #decodeError -> (-1, pos),
    d -> (d.inst.op, d.next_off),
  };
  if op < 0 || nxt <= pos {
    break;
  };
  if op >= 71 && op <= 76 {
    cnt' = cnt + 1;
  };
  pos' = nxt;
}.cnt;

local mk_mul9(feats: int) -> IrFunc = IrFunc(
  num_blocks: 1,
  block_start: [0],
  block_len: [4],
  ops: [IR_PARAM, IR_CONST_I64, IR_MUL, IR_RET],
  types: [TY_I64, TY_I64, TY_I64, TY_I64],
  a0: [0, 0, 0, 2],
  a1: [0, 0, 1, 0],
  a2: [0, 0, 0, 0],
  imm: [0, 9, 0, 0],
  secret: [0, 0, 0, 0],
  call_args: [],
  phi_dsts: [],
  phi_srcs: [],
  cryptosafe: false,
  host_features: feats,
);

local mk_andnot(feats: int) -> IrFunc = IrFunc(
  num_blocks: 1,
  block_start: [0],
  block_len: [6],
  ops: [IR_PARAM, IR_PARAM, IR_CONST_I64, IR_XOR, IR_AND, IR_RET],
  types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
  a0: [0, 0, 0, 1, 0, 4],
  a1: [0, 0, 0, 2, 3, 0],
  a2: [0, 0, 0, 0, 0, 0],
  imm: [0, 1, -1, 0, 0, 0],
  secret: [0, 0, 0, 0, 0, 0],
  call_args: [],
  phi_dsts: [],
  phi_srcs: [],
  cryptosafe: false,
  host_features: feats,
);

local mk_blsr(feats: int) -> IrFunc = IrFunc(
  num_blocks: 1,
  block_start: [0],
  block_len: [5],
  ops: [IR_PARAM, IR_CONST_I64, IR_SUB, IR_AND, IR_RET],
  types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
  a0: [0, 0, 0, 0, 3],
  a1: [0, 0, 1, 2, 0],
  a2: [0, 0, 0, 0, 0],
  imm: [0, 1, 0, 0, 0],
  secret: [0, 0, 0, 0, 0],
  call_args: [],
  phi_dsts: [],
  phi_srcs: [],
  cryptosafe: false,
  host_features: feats,
);

local mk_ct_abs() -> IrFunc = IrFunc(
  num_blocks: 1,
  block_start: [0],
  block_len: [9],
  ops: [IR_PARAM, IR_CONST_I64, IR_CMP, IR_NEG, IR_SELECT, IR_WIPE, IR_WIPE, IR_WIPE, IR_RET],
  types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
  a0: [0, 0, 0, 0, 2, 0, 2, 3, 4],
  a1: [0, 0, 1, 0, 3, 0, 0, 0, 0],
  a2: [0, 0, CC_L, 0, 0, 0, 0, 0, 0],
  imm: [0, 0, 0, 0, 0, 0, 0, 0, 0],
  secret: [1, 0, 0, 0, 0, 0, 0, 0, 0],
  call_args: [],
  phi_dsts: [],
  phi_srcs: [],
  cryptosafe: true,
  host_features: TIER_BASELINE_MASK,
);

check_x64_o5a() -> int {
  rt_ok = x64_superopt_roundtrip_check() == 7;
  m9_ok = match compile_and_verify_fn(mk_mul9(0), 5, 4, 4, 0, 0) {
    #invalidIr -> false, #cryptoViolation -> false, #decodeError -> false, #isaViolation -> false, #meetsViolation -> false, #ctViolation -> false,
    cu -> count_op(cu.unit.code, OP_LEA_SIB) >= 1 && count_bmi_ops(cu.unit.code) == 0,
  };
  v3_feats = bitOr(FEAT_BMI1, FEAT_BMI2);
  andn_base_ok = match compile_and_verify_fn(mk_andnot(0), 5, 4, 4, 0, 0) {
    #invalidIr -> false, #cryptoViolation -> false, #decodeError -> false, #isaViolation -> false, #meetsViolation -> false, #ctViolation -> false,
    cu -> count_bmi_ops(cu.unit.code) == 0,
  };
  andn_v3_bytes = match compile_and_verify_fn(mk_andnot(v3_feats), 5, 4, 4, 0, 0) {
    #invalidIr -> [], #cryptoViolation -> [], #decodeError -> [], #isaViolation -> [], #meetsViolation -> [], #ctViolation -> [],
    cu -> if count_op(cu.unit.code, OP_BMI_ANDN) >= 1 then cu.unit.code else [],
  };
  blsr_base_ok = match compile_and_verify_fn(mk_blsr(0), 5, 4, 4, 0, 0) {
    #invalidIr -> false, #cryptoViolation -> false, #decodeError -> false, #isaViolation -> false, #meetsViolation -> false, #ctViolation -> false,
    cu -> count_bmi_ops(cu.unit.code) == 0,
  };
  blsr_v3_ok = match compile_and_verify_fn(mk_blsr(v3_feats), 5, 4, 4, 0, 0) {
    #invalidIr -> false, #cryptoViolation -> false, #decodeError -> false, #isaViolation -> false, #meetsViolation -> false, #ctViolation -> false,
    cu -> count_op(cu.unit.code, OP_BMI_BLSR) >= 1,
  };
  tier_neg_ok = andn_v3_bytes.len > 0 && match verify_machine_code(andn_v3_bytes, [], 0, false, 0, 0) {
    #isaViolation -> true,
    #decodeError -> false, #meetsViolation -> false, #ctViolation -> false,
    _ -> false,
  };
  ct_abs_ok = match compile_and_verify_fn(mk_ct_abs(), 5, 4, 4, 128, 0) {
    #invalidIr -> false, #cryptoViolation -> false, #decodeError -> false, #isaViolation -> false, #meetsViolation -> false, #ctViolation -> false,
    cu -> cu.report.cmov_count >= 1 && count_bmi_ops(cu.unit.code) == 0,
  };
  (if rt_ok then 1 else 0)
    + (if m9_ok then 2 else 0)
    + (if andn_base_ok then 4 else 0)
    + (if andn_v3_bytes.len > 0 then 8 else 0)
    + (if blsr_base_ok then 16 else 0)
    + (if blsr_v3_ok then 32 else 0)
    + (if tier_neg_ok then 64 else 0)
    + (if ct_abs_ok then 128 else 0)
}

emit_x64_hw_elf() -> [int] = match compile_ir_func(mk_mul9(0), 5, 4, 4) {
  #invalidIr -> [], #cryptoViolation -> [],
  u0 -> match compile_ir_func(mk_andnot(0), 5, 4, 4) {
    #invalidIr -> [], #cryptoViolation -> [],
    u1 -> match compile_ir_func(mk_ct_abs(), 5, 4, 4) {
      #invalidIr -> [], #cryptoViolation -> [],
      u2 -> {
        cu = compose_units([u0, u1, u2]);
        elf64_emit_object(Elf64Input(
          code: cu.code,
          rodata: [],
          fn_names: ["o5a_mul9", "o5a_andnot", "o5a_ct_abs"],
          fn_offs: cu.fn_offs,
          fn_lens: cu.fn_lens,
          ro_sym_names: [],
          ro_sym_offs: [],
          ro_sym_lens: [],
          reloc_offs: cu.reloc_offs,
          reloc_kinds: cu.reloc_kinds,
          reloc_syms: cu.reloc_syms,
          reloc_addends: cu.reloc_addends,
          ext_names: [],
        )) else #elfError -> []
      },
    },
  },
};
"#;
    let (_tmp, driver) = stage_backend_driver("x64_full", "x64", driver_src)?;
    let (_linked, unit) = compile_driver("o5a_x64", &driver)?;
    assert_eq!(
        run_jit_int(&unit, "check_x64_o5a")?,
        255,
        "x64_full superopt/tier/CT bitmask failed"
    );

    let elf_bytes = run_jit_bytes(&unit, "emit_x64_hw_elf")?;
    assert!(elf_bytes.len() > 64 && &elf_bytes[0..4] == b"\x7fELF");
    let hw_tmp = TempDirGuard::new("x64_hw")?;
    let obj_path = hw_tmp.path().join("o5a.o");
    let c_path = hw_tmp.path().join("main.c");
    let bin_path = hw_tmp.path().join("o5a_test");
    fs::write(&obj_path, &elf_bytes)?;
    fs::write(
        &c_path,
        r#"
#include <stdint.h>
#include <stdio.h>
extern int64_t o5a_mul9(int64_t x);
extern int64_t o5a_andnot(int64_t a, int64_t b);
extern int64_t o5a_ct_abs(int64_t x);
int main(void) {
    if (o5a_mul9(0) != 0 || o5a_mul9(7) != 63 || o5a_mul9(-13) != -117) return 1;
    if (o5a_andnot(0xF0F0, 0x0FF0) != 0xF000) return 2;
    if (o5a_ct_abs(0) != 0 || o5a_ct_abs(42) != 42 || o5a_ct_abs(-99) != 99) return 3;
    puts("O5A_X64_HW_OK");
    return 0;
}
"#,
    )?;
    let cc = Command::new("cc")
        .arg(&c_path)
        .arg(&obj_path)
        .arg("-o")
        .arg(&bin_path)
        .output()?;
    assert!(
        cc.status.success(),
        "cc link failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&bin_path).output()?;
    assert!(run.status.success(), "hw exec failed: {:?}", run.status);
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "O5A_X64_HW_OK");
    Ok(())
}

#[test]
fn wave_o5a_arm64_full_superopt_and_dit_cryptosafe() -> TestRes {
    let driver_src = r#"
import ct_verify.{verify_ct_dit};
import decode.{decode_word};
import ir.{IrFunc, vty_void};
import isa_tiers.{gi, tier_armv8_4_dit};
import lower.{arm64_compile_cfg_fn};
import mop_verify.{verify_meets};
import superopt_peephole.{arm64_superopt_roundtrip_check};

local count_word_op(words: [int], target_op: int) -> int = loop i {
  initial .cnt = 0;
  while i < words.len;
  if decode_word(gi(words, i, -1)).op == target_op {
    cnt' = cnt + 1;
  };
}.cnt;

local has_add_lsl(words: [int], sh: int) -> bool = loop i {
  initial .ok = false;
  while i < words.len && !ok;
  d = decode_word(gi(words, i, -1));
  if d.op == 5 && d.shift == sh {
    ok' = true;
  };
}.ok;

local mk_fn(
  ops: [int],
  vty: [int],
  blk: [int],
  a0: [int],
  a1: [int],
  a2: [int],
  imm: [int],
  sec: [int],
  cs: bool,
) -> IrFunc = IrFunc(
  num_blocks: 1,
  ops:,
  vty:,
  blk:,
  a0:,
  a1:,
  a2:,
  imm:,
  aux: loop i { initial .out: [int] = []; while i < ops.len; out' = out.push(-1); }.out,
  is_secret: sec,
  call_args: [],
  edge_start: [],
  edge_len: [],
  edge_dsts: [],
  edge_srcs: [],
  switch_targets: [],
  rodata_words: [],
  cryptosafe: cs,
  host_feats: tier_armv8_4_dit(),
  max_gpr: 17,
  max_fp: 21,
);

check_arm64_o5a() -> int {
  rt_ok = arm64_superopt_roundtrip_check() == 9;
  f_mul9 = mk_fn(
    [2, 0, 7, 50],
    [0, 0, 0, vty_void()],
    [0, 0, 0, 0],
    [0, 0, 0, 2],
    [0, 0, 1, -1],
    [0, 0, 0, 0],
    [0, 9, 0, 0],
    [0, 0, 0, 0],
    false,
  );
  img_m9 = arm64_compile_cfg_fn(f_mul9);
  m9_ok = img_m9.status == 0
    && has_add_lsl(img_m9.words, 3)
    && count_word_op(img_m9.words, 11) == 0
    && verify_meets(img_m9.words).ok;
  f_bic = mk_fn(
    [2, 2, 0, 11, 9, 50],
    [0, 0, 0, 0, 0, vty_void()],
    [0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 4],
    [0, 0, 0, 2, 3, -1],
    [0, 0, 0, 0, 0, 0],
    [0, 1, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0],
    false,
  );
  img_bic = arm64_compile_cfg_fn(f_bic);
  bic_ok = img_bic.status == 0 && count_word_op(img_bic.words, 76) >= 1 && verify_meets(img_bic.words).ok;
  f_ror = mk_fn(
    [2, 0, 0, 12, 13, 10, 50],
    [0, 0, 0, 0, 0, 0, vty_void()],
    [0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 3, 5],
    [0, 0, 0, 1, 2, 4, -1],
    [0, 0, 0, 0, 0, 0, 0],
    [0, 48, 16, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0],
    false,
  );
  img_ror = arm64_compile_cfg_fn(f_ror);
  ror_ok = img_ror.status == 0 && count_word_op(img_ror.words, 83) >= 1 && verify_meets(img_ror.words).ok;
  f_ubfx = mk_fn(
    [2, 0, 0, 13, 9, 50],
    [0, 0, 0, 0, 0, vty_void()],
    [0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 3, 4],
    [0, 0, 0, 1, 2, -1],
    [0, 0, 0, 0, 0, 0],
    [0, 8, 255, 0, 0, 0],
    [0, 0, 0, 0, 0, 0],
    false,
  );
  img_ubfx = arm64_compile_cfg_fn(f_ubfx);
  ubfx_ok = img_ubfx.status == 0
    && count_word_op(img_ubfx.words, 81) >= 1
    && verify_meets(img_ubfx.words).ok;
  f_abs = mk_fn(
    [2, 0, 18, 15, 21, 46, 46, 46, 50],
    [0, 0, 0, 0, 0, 0, 0, 0, vty_void()],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 2, 3, 4],
    [0, 0, 1, 0, 3, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0],
    true,
  );
  img_abs = arm64_compile_cfg_fn(f_abs);
  ct_rep = verify_ct_dit(img_abs.words, 1);
  abs_ok = img_abs.status == 0
    && count_word_op(img_abs.words, 79) >= 1
    && verify_meets(img_abs.words).ok
    && ct_rep.ok
    && ct_rep.dit_enable_count == 1
    && ct_rep.dit_disable_count == 1
    && ct_rep.csel_count == 1;
  (if rt_ok then 1 else 0)
    + (if m9_ok then 2 else 0)
    + (if bic_ok then 4 else 0)
    + (if ror_ok then 8 else 0)
    + (if ubfx_ok then 16 else 0)
    + (if abs_ok then 32 else 0)
}
"#;
    let (_tmp, driver) = stage_backend_driver("arm64_full", "arm64", driver_src)?;
    let (_linked, unit) = compile_driver("o5a_arm64", &driver)?;
    assert_eq!(
        run_jit_int(&unit, "check_arm64_o5a")?,
        63,
        "arm64_full superopt/DIT bitmask failed"
    );
    Ok(())
}

#[test]
fn wave_o5a_wasm_full_superopt_rot_mul_tee_cryptosafe_and_simd_gate() -> TestRes {
    let driver_src = r#"
import facade.{wf_superopt_simd128_gated, wf_superopt_zir_module, wf_validate_core};
import leb128.{get_byte};
import lower.{lower_zir_module};
import lower_ir.{
  ZIR_I64_ADD,
  ZIR_I64_CONST,
  ZIR_I64_MUL,
  ZIR_I64_OR,
  ZIR_I64_ROTL,
  ZIR_I64_SHL,
  ZIR_I64_SHR_U,
  ZIR_LOCAL_GET,
  ZIR_LOCAL_SET,
  ZIR_LOCAL_TEE,
  ZirModule,
  zb_finish,
  zb_new,
  zb_op,
  zb_op1,
};
import sections.{VAL_I64};
import validate_ct.{verify_wasm_module_ct};

local contains_byte(bs: [int], target: int) -> bool = loop i {
  initial .found = false;
  while i < bs.len && !found;
  if get_byte(bs, i, -1) == target {
    found' = true;
  };
}.found;

check_wasm_o5a() -> int {
  b_rot = zb_op(
    zb_op(
      zb_op1(
        zb_op1(
          zb_op(zb_op1(zb_op1(zb_new(), ZIR_LOCAL_GET, 0), ZIR_I64_CONST, 13), ZIR_I64_SHL),
          ZIR_LOCAL_GET,
          0,
        ),
        ZIR_I64_CONST,
        51,
      ),
      ZIR_I64_SHR_U,
    ),
    ZIR_I64_OR,
  );
  b_mul = zb_op1(
    zb_op1(
      zb_op(
        zb_op1(
          zb_op(zb_op1(zb_op1(zb_new(), ZIR_LOCAL_GET, 0), ZIR_I64_CONST, 15), ZIR_I64_MUL),
          ZIR_I64_CONST,
          0,
        ),
        ZIR_I64_ADD,
      ),
      ZIR_LOCAL_SET,
      1,
    ),
    ZIR_LOCAL_GET,
    1,
  );
  f_rot = zb_finish("rotl13", [VAL_I64()], VAL_I64(), [], b_rot);
  f_mul = zb_finish("mul15_tee", [VAL_I64()], VAL_I64(), [VAL_I64()], b_mul);
  m = ZirModule(
    funcs: [f_rot, f_mul],
    use_gc: false,
    mem_pages: 0,
    data_bytes: [],
    br_tables: [],
    is_cryptosafe: true,
  );
  m_opt = wf_superopt_zir_module(m);
  of0 = m_opt.funcs[0] else #outOfBounds -> f_rot;
  of1 = m_opt.funcs[1] else #outOfBounds -> f_mul;
  peep_ok = of0.ops.len == 3
    && get_byte(of0.ops, 2, -1) == ZIR_I64_ROTL
    && of1.ops.len == 6
    && get_byte(of1.ops, 5, -1) == ZIR_LOCAL_TEE;
  lower_ok = match lower_zir_module(m) {
    #cryptosafeViolation -> false, #wasmGcRequired -> false, #wasmInvalidBrTable -> false, #wasmInvalidZirOp -> false,
    bs -> match wf_validate_core(bs) {
      #wasmBadHeader -> false, #wasmBadSection -> false, #wasmBadOrder -> false, #wasmTruncated -> false, #wasmFuncCodeMismatch -> false,
      n -> n >= 4 && contains_byte(bs, 137) && match verify_wasm_module_ct(bs, 1) {
        #cryptosafeViolation -> false,
        _ -> true,
      },
    },
  };
  b_bad = zb_op(zb_op1(zb_op1(zb_new(), ZIR_LOCAL_GET, 0), ZIR_LOCAL_GET, 1), ZIR_I64_ROTL);
  f_bad = zb_finish("bad_rot", [VAL_I64(), VAL_I64()], VAL_I64(), [], b_bad);
  m_bad = ZirModule(
    funcs: [f_bad],
    use_gc: false,
    mem_pages: 0,
    data_bytes: [],
    br_tables: [],
    is_cryptosafe: true,
  );
  ct_neg_ok = match lower_zir_module(m_bad) {
    #cryptosafeViolation -> true,
    #wasmGcRequired -> false, #wasmInvalidBrTable -> false, #wasmInvalidZirOp -> false,
    _ -> false,
  };
  simd_neg = match wf_superopt_simd128_gated(false) {
    #wasmSimdRequired -> true,
    _ -> false,
  };
  simd_pos = match wf_superopt_simd128_gated(true) {
    #wasmSimdRequired -> false,
    bs -> match wf_validate_core(bs) {
      #wasmBadHeader -> false, #wasmBadSection -> false, #wasmBadOrder -> false, #wasmTruncated -> false, #wasmFuncCodeMismatch -> false,
      n -> n >= 4,
    },
  };
  (if peep_ok then 1 else 0)
    + (if lower_ok then 2 else 0)
    + (if ct_neg_ok then 4 else 0)
    + (if simd_neg then 8 else 0)
    + (if simd_pos then 16 else 0)
}
"#;
    let (_tmp, driver) = stage_backend_driver("wasm_full", "wasm", driver_src)?;
    let (_linked, unit) = compile_driver("o5a_wasm", &driver)?;
    assert_eq!(
        run_jit_int(&unit, "check_wasm_o5a")?,
        31,
        "wasm_full superopt/CT/SIMD128 bitmask failed"
    );
    Ok(())
}

#[test]
fn wave_o5a_four_way_differential_parity_and_hygiene() -> TestRes {
    let touched = [
        "zed/backend/x64_full/bytes_util.zed",
        "zed/backend/x64_full/isa_tiers.zed",
        "zed/backend/x64_full/encode.zed",
        "zed/backend/x64_full/encode_simd.zed",
        "zed/backend/x64_full/decode.zed",
        "zed/backend/x64_full/decode_simd.zed",
        "zed/backend/x64_full/mop_lower.zed",
        "zed/backend/x64_full/mop_checks.zed",
        "zed/backend/x64_full/lower.zed",
        "zed/backend/x64_full/superopt_peephole.zed",
        "zed/backend/arm64_full/encode.zed",
        "zed/backend/arm64_full/encode_ext.zed",
        "zed/backend/arm64_full/decode.zed",
        "zed/backend/arm64_full/isa_tiers.zed",
        "zed/backend/arm64_full/mop_rules.zed",
        "zed/backend/arm64_full/mop_verify.zed",
        "zed/backend/arm64_full/ct_verify_rules.zed",
        "zed/backend/arm64_full/ct_verify.zed",
        "zed/backend/arm64_full/lower.zed",
        "zed/backend/arm64_full/superopt_peephole.zed",
        "zed/backend/wasm_full/lower_ir.zed",
        "zed/backend/wasm_full/lower_validate.zed",
        "zed/backend/wasm_full/lower.zed",
        "zed/backend/wasm_full/facade.zed",
        "zed/backend/wasm_full/superopt_peephole.zed",
    ];
    for (idx, rel) in touched.iter().enumerate() {
        let p = repo_root().join(rel);
        let src = fs::read_to_string(&p)?;
        let lines = src.lines().count();
        assert!(lines <= 500, "{rel} exceeds 500 LOC ({lines})");
        let canon =
            format_source_canonical_with_mode(FileId(u32::try_from(idx)?), &src, DotAssign)?;
        assert_eq!(
            src, canon.formatted,
            "{rel} is not canonical DotAssign formatted"
        );
    }

    let driver_src = r#"
import superopt_peephole.{x64_superopt_roundtrip_check};
main() -> int = x64_superopt_roundtrip_check();
"#;
    let (_tmp, driver) = stage_backend_driver("x64_full", "parity", driver_src)?;
    let (linked, unit) = compile_driver("o5a_parity", &driver)?;
    let rep =
        verify_differential_with_mode("o5a_parity", &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, "int:7");
    assert_eq!(rep.jit_pre_pe_canonical, "int:7");
    assert_eq!(rep.jit_post_pe_canonical, "int:7");
    assert_eq!(rep.aot_canonical, "int:7");

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let aot_tmp = TempDirGuard::new("aot")?;
    let exe_path = aot_tmp.path().join("o5a_bin");
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &AotConfig {
            output_mode: AotOutputMode::PrintResult,
            opt_level: OptLevel::Speed,
            ..AotConfig::default()
        },
    )?;
    let mut lcfg = LinkConfig::new(&exe_path);
    lcfg.strip = true;
    let linked_exe = link_executable(&obj, &lcfg)?;
    assert!(linked_exe.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked_exe.path)?;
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
                "compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run = Command::new(&linked_exe.path).output()?;
    assert!(run.status.success(), "AOT ELF failed: {:?}", run.status);
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "int:7");
    Ok(())
}
