//! End-to-end verification, 4-way differential parity, `llvm-mc`/single-bit-flip oracle,
//! and real Linux x86-64 hardware execution tests for the full Pure-Zed x86-64 native backend
//! (`zed/backend/x64_full/`, `R9-02c/pure-zed-be`, `design/05-04`, `docs/FUTURE_TODO.md §2`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, inspect_elf_summary, link_executable, list_elf_symbols,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_x64_full_{tag}_{}_{}",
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

fn x64_full_dir() -> PathBuf {
    repo_root().join("zed/backend/x64_full")
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn sorted_zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    out.sort();
    Ok(out)
}

fn stage_with_driver(
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::copy(
        x64_full_dir().join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for path in sorted_zed_files(&x64_full_dir())? {
        let fname = path.file_name().ok_or("missing file name")?;
        fs::copy(&path, tmp.path().join(fname))?;
    }
    let entry = tmp.path().join("_driver_entry.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

fn link_and_compile_dot(tag: &str, entry: &Path) -> Result<(String, CompiledUnit), Box<dyn Error>> {
    let ws = load_workspace_from_file(entry, &dot_pkg_config())?;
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

fn compile_unit_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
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

fn call_jit_int(
    jit: &JitModule,
    unit: &CompiledUnit,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, ctx, &refs)?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or_else(|| format!("`{fn_name}` did not return int"))?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after `{fn_name}`");
    Ok(val)
}

fn call_jit_bytes(
    jit: &JitModule,
    unit: &CompiledUnit,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[OwnedWord],
) -> Result<Vec<u8>, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, ctx, &refs)?;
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
            let b = u8::try_from(v)
                .map_err(|_| format!("byte out of range 0..=255 in `{fn_name}`: {v}"))?;
            buf.push(b);
        }
        buf
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after `{fn_name}`");
    Ok(bytes)
}

fn verify_four_way_target(tag: &str, drv_src: &str, expected: &str) -> TestRes {
    let (_tmp_d, entry) = stage_with_driver(tag, drv_src)?;
    let (linked, unit) = link_and_compile_dot(tag, &entry)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    if !expected.is_empty() {
        assert_eq!(rep.aot_canonical, expected, "[{tag}] unexpected digest");
    } else {
        let n: i64 = rep
            .aot_canonical
            .strip_prefix("int:")
            .ok_or("non-int digest")?
            .parse()?;
        assert!(n > 10_000, "[{tag}] unexpected low digest {n}");
    }
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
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

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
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
                "[{tag}] compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run = Command::new(&linked_exe.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.aot_canonical);
    eprintln!(
        "[x64_full] 4-way parity OK ({tag}): {} ({} B stripped ELF < 1 MB)",
        rep.aot_canonical, linked_exe.size_bytes
    );
    Ok(())
}

#[test]
fn x64_full_modules_pass_canonical_dot_assign_hygiene_and_four_way_parity() -> TestRes {
    let files = sorted_zed_files(&x64_full_dir())?;
    assert!(files.len() >= 18, "expected full modular backend tree");
    for (idx, path) in files.iter().enumerate() {
        let src = fs::read_to_string(path)?;
        let rel = path.strip_prefix(repo_root())?;
        assert!(
            src.lines().count() <= 500,
            "{rel:?} has {} lines > 500",
            src.lines().count()
        );
        for (lno, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel:?}:{} exceeds 110 cols ({})",
                lno + 1,
                line.chars().count()
            );
            assert!(
                !line.contains("else _ ->")
                    && !(line.starts_with(' ') && line.trim_start().starts_with("local ")),
                "{rel:?}:{} violates DotAssign hygiene: {line}",
                lno + 1
            );
        }
        let fid = FileId(u32::try_from(idx)?);
        let mut interner = zed_intern::Interner::new();
        let parsed = parse_module_with_mode(fid, &src, &mut interner, DotAssign);
        assert!(parsed.errors.is_empty(), "{rel:?}: {:?}", parsed.errors);
        for decl_id in &parsed.top_decls {
            if matches!(parsed.arena.decl(*decl_id), Some(Decl::Function { .. })) {
                let sp = parsed.arena.decl_span(*decl_id).ok_or("missing span")?;
                let fn_lines = src[sp.start.as_usize()..sp.end.as_usize()].lines().count();
                assert!(
                    fn_lines <= 85,
                    "{rel:?} has overlong function ({fn_lines} lines)"
                );
            }
        }
        let fmt1 = format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{rel:?} fmt error: {e:?}"))?;
        let fmt2 = format_source_canonical_with_mode(fid, &fmt1.formatted, DotAssign)
            .map_err(|e| format!("{rel:?} fmt2 error: {e:?}"))?;
        assert_eq!(fmt1.formatted, fmt2.formatted, "{rel:?} fmt not idempotent");
        assert_eq!(
            src, fmt1.formatted,
            "{rel:?} drifts from CanonFmt(DotAssign)"
        );
    }

    // 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
    verify_four_way_target(
        "x64_full_enc_dec_tiers",
        r#"
import isa_tiers.{isa_o1_tier_doit_probe};
import samples.{verify_all_opcodes_roundtrip};
main() -> int = verify_all_opcodes_roundtrip() * 1000 + isa_o1_tier_doit_probe(4);
"#,
        "int:80249",
    )?;
    verify_four_way_target(
        "x64_full_ir_regalloc_elf64",
        r#"
import bytes_util.{push_u64};
import elf64.{Elf64Input, elf64_emit_object, unit_patch_abs64, unit_patch_rel32};
import ir_validate.{ir_build_block_map, ir_validate};
import regalloc.{regalloc_fn};
import suite_ir.{ir_fact};
main() -> int = match ir_validate(ir_fact()) {
  #invalidIr -> -1,
  #cryptoViolation -> -2,
  _t -> match ir_build_block_map(ir_fact()) {
    #invalidIr -> -3,
    vblk -> {
      ra = regalloc_fn(ir_fact(), vblk, 5, 4, 13);
      stub = [232, 0, 0, 0, 0, 72, 184, 0, 0, 0, 0, 0, 0, 0, 0, 195];
      p1 = unit_patch_rel32(stub, 1, 32, -4) else #patchError -> [];
      p2 = unit_patch_abs64(p1, 7, 123456) else #patchError -> [];
      ro = push_u64([], 42);
      elf = elf64_emit_object(Elf64Input(
        code: stub, rodata: ro, fn_offs: [0], fn_lens: [16], fn_names: ["zed_f"],
        ext_names: ["zed_rt_ext"], ro_sym_names: ["zed_ro"], ro_sym_offs: [0], ro_sym_lens: [8],
        reloc_offs: [1, 7], reloc_kinds: [4, 1], reloc_syms: [1, -1], reloc_addends: [-4, 0],
      )) else #elfError -> [];
      if p2.len == 16 && elf.len > 256 && ((ra.callee_count * 8 + ra.sub_rsp) mod 16) == 0 {
        10000 + elf.len + ra.callee_count
      } else { -4 }
    },
  },
};
"#,
        "",
    )?;
    verify_four_way_target(
        "x64_full_lower_cfg",
        r#"
import inst.{CC_G};
import ir.{
  IR_ADD, IR_BLOCK_PARAM, IR_BR_IF, IR_CMP, IR_CONST_I64, IR_JMP, IR_PARAM, IR_RET,
  IrFunc, RegAllocPlan, TY_I64,
};
import isa_tiers.{TIER_V3_PLUS_MASK};
import lower.{lower_plan};
main() -> int {
  f_cfg = IrFunc(
    cryptosafe: false, host_features: TIER_V3_PLUS_MASK, num_blocks: 4,
    block_start: [0, 4, 6, 8], block_len: [4, 2, 2, 2],
    ops: [IR_PARAM, IR_CONST_I64, IR_CMP, IR_BR_IF, IR_ADD, IR_JMP, IR_CONST_I64, IR_JMP, IR_BLOCK_PARAM, IR_RET],
    types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
    a0: [0, 0, 0, 2, 0, 3, 0, 3, 0, 8], a1: [0, 0, 1, 1, 1, 0, 0, 1, 0, 0],
    a2: [0, 0, CC_G, 2, 0, 1, 0, 1, 0, 0], imm: [0, 7, 0, 0, 0, 0, 99, 0, 0, 0],
    secret: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], call_args: [], phi_dsts: [8, 8], phi_srcs: [4, 6],
  );
  ra_cfg = RegAllocPlan(
    vreg_reg: [3, 12, 13, -1, 14, -1, 14, -1, 15, -1],
    vreg_spill: [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
    callee_regs: [3, 12, 13, 14, 15], callee_count: 5, spill_slots: 0, max_out_stack: 0, sub_rsp: 8,
  );
  match lower_plan(f_cfg, [0, 0, 0, 0, 1, 1, 2, 2, 3, 3], ra_cfg) {
    #invalidIr -> -1,
    u0 -> 10000 + u0.code.len,
  }
}
"#,
        "",
    )?;
    verify_four_way_target(
        "x64_full_lower_ct",
        r#"
import ir.{IR_PARAM, IR_RET, IR_SELECT, IR_WIPE, IrFunc, RegAllocPlan, TY_I64};
import isa_tiers.{TIER_V3_PLUS_MASK};
import lower.{lower_plan};
main() -> int {
  f_ct = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 1,
    block_start: [0], block_len: [6],
    ops: [IR_PARAM, IR_PARAM, IR_PARAM, IR_SELECT, IR_WIPE, IR_RET],
    types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
    a0: [0, 0, 0, 0, 0, 3], a1: [0, 0, 0, 1, 0, 0], a2: [0, 0, 0, 2, 0, 0],
    imm: [0, 1, 2, 0, 0, 0], secret: [1, 1, 1, 0, 0, 0], call_args: [], phi_dsts: [], phi_srcs: [],
  );
  ra_ct = RegAllocPlan(
    vreg_reg: [3, -1, -1, 3, -1, -1], vreg_spill: [-1, 0, 1, -1, -1, -1],
    callee_regs: [3], callee_count: 1, spill_slots: 2, max_out_stack: 0, sub_rsp: 24,
  );
  match lower_plan(f_ct, [0, 0, 0, 0, 0, 0], ra_ct) {
    #invalidIr -> -2,
    u1 -> 10000 + u1.code.len,
  }
}
"#,
        "",
    )?;
    verify_four_way_target(
        "x64_full_mop_verify",
        r#"
import isa_tiers.{TIER_V3_PLUS_MASK};
import mop_verify.{verify_machine_code};
main() -> int {
  code = [85, 72, 137, 229, 72, 133, 255, 72, 15, 69, 198, 72, 49, 255, 93, 195];
  match verify_machine_code(code, [], TIER_V3_PLUS_MASK, true, 192, 0) {
    #decodeError -> -1, #isaViolation -> -2, #meetsViolation -> -3, #ctViolation -> -4,
    r -> r.inst_count * 100 + r.cmov_count * 10 + r.wipe_count,
  }
}
"#,
        "int:711",
    )?;

    let enc_verify_drv = r#"
import encode.{encode_inst_into};
import inst.{
  CC_NE, OP_CMOVCC, OP_MOV_RR, OP_POP_R, OP_PUSH_R, OP_RET, OP_TEST_RR, OP_XOR_RR, REG_RAX,
  REG_RBP, REG_RDI, REG_RSI, REG_RSP, inst_rr, inst_zero, mk_inst,
};
import isa_tiers.{TIER_V3_PLUS_MASK};
import mop_verify.{verify_machine_code};
encode_ct_probe() -> [int] {
  b0 = encode_inst_into([], mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0)) else #invalidInst -> [];
  b1 = encode_inst_into(b0, inst_rr(OP_MOV_RR, REG_RBP, REG_RSP)) else #invalidInst -> [];
  b2 = encode_inst_into(b1, inst_rr(OP_TEST_RR, REG_RDI, REG_RDI)) else #invalidInst -> [];
  cm = mk_inst(OP_CMOVCC, REG_RAX, REG_RSI, 0, 0, CC_NE, 0, 0);
  b3 = encode_inst_into(b2, cm) else #invalidInst -> [];
  b4 = encode_inst_into(b3, inst_rr(OP_XOR_RR, REG_RDI, REG_RDI)) else #invalidInst -> [];
  b5 = encode_inst_into(b4, mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0)) else #invalidInst -> [];
  encode_inst_into(b5, inst_zero(OP_RET)) else #invalidInst -> []
}
main() -> int {
  code = encode_ct_probe();
  match verify_machine_code(code, [], TIER_V3_PLUS_MASK, true, 192, 0) {
    #decodeError -> -1, #isaViolation -> -2, #meetsViolation -> -3, #ctViolation -> -4,
    r -> r.inst_count * 100 + r.cmov_count * 10 + r.wipe_count,
  }
}
"#;
    let (_enc_tmp, enc_entry) = stage_with_driver("x64_full_mop_verify_enc", enc_verify_drv)?;
    let (_enc_linked, enc_unit) = link_and_compile_dot("x64_full_mop_verify_enc", &enc_entry)?;
    let enc_jit = compile_unit_jit(&enc_unit)?;
    let mut enc_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(
        call_jit_bytes(&enc_jit, &enc_unit, &mut enc_ctx, "encode_ct_probe", &[])?,
        vec![
            85, 72, 137, 229, 72, 133, 255, 72, 15, 69, 198, 72, 49, 255, 93, 195
        ]
    );
    assert_eq!(
        call_jit_int(&enc_jit, &enc_unit, &mut enc_ctx, "main", &[])?,
        711
    );

    // Also verify full composed `pipeline.zed` JIT + zero heap leaks (`int:8011349`).
    let entry = x64_full_dir().join("pipeline.zed");
    let (_linked, unit) = link_and_compile_dot("x64_full_pipeline", &entry)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(call_jit_int(&jit, &unit, &mut ctx, "main", &[])?, 8_011_349);
    Ok(())
}

#[test]
fn x64_full_roundtrip_llvm_mc_single_bit_flip_and_lemire_tiers() -> TestRes {
    let driver = r#"
import bytes_util.{gi, si};
import decode.{decode_inst};
import encode.{encode_inst};
import inst.{OP_NOP, inst_zero, x64_inst_eq};
import isa_tiers.{
  FEAT_SHA, TIER_BASELINE, TIER_BASELINE_MASK, TIER_V2_PLUS, TIER_V2_PLUS_MASK, TIER_V3_PLUS,
  TIER_V3_PLUS_MASK, TIER_V4_PLUS, TIER_V4_PLUS_MASK, TIER_V4_SKYLAKE_MASK, isa_allows_evex_vl,
  isa_allows_zmm512, isa_has_sha, isa_select_tier,
};
import samples.{all_opcode_samples, encode_all_opcode_samples, verify_all_opcodes_roundtrip};

check_lemire_tiers() -> int {
  t0 = isa_select_tier(TIER_BASELINE_MASK) == TIER_BASELINE;
  t1 = isa_select_tier(TIER_V2_PLUS_MASK) == TIER_V2_PLUS;
  t2 = isa_select_tier(TIER_V3_PLUS_MASK) == TIER_V3_PLUS;
  t_skx = isa_select_tier(TIER_V4_SKYLAKE_MASK) == TIER_V3_PLUS
    && !isa_allows_zmm512(TIER_V4_SKYLAKE_MASK)
    && isa_allows_evex_vl(TIER_V4_SKYLAKE_MASK);
  t3 = isa_select_tier(TIER_V4_PLUS_MASK) == TIER_V4_PLUS
    && isa_allows_zmm512(TIER_V4_PLUS_MASK)
    && !isa_has_sha(TIER_V4_PLUS_MASK);
  t_sha = isa_has_sha(bitOr(TIER_V3_PLUS_MASK, FEAT_SHA));
  if t0 && t1 && t2 && t_skx && t3 && t_sha then 1 else 0
}

check_single_bit_flips() -> int {
  samples = all_opcode_samples();
  empty = inst_zero(OP_NOP);
  res = loop i {
    initial .flips = 0;
    initial .caught = 0;
    while i < samples.len;
    inst = samples[i] else #outOfBounds -> empty;
    enc = encode_inst(inst) else #invalidInst -> [];
    sub = loop b {
      initial .f = 0;
      initial .c = 0;
      while b < enc.len;
      orig_b = gi(enc, b, 0);
      bits = loop bit {
        initial .bf = 0;
        initial .bc = 0;
        while bit < 8;
        flipped = si(enc, b, bitXor(orig_b, shl(1, bit)));
        ok_caught = match decode_inst(flipped, 0) {
          #decodeError -> true,
          dec -> dec.next_off != flipped.len || !x64_inst_eq(dec.inst, inst),
        };
        bf' = bf + 1;
        bc' = bc + (if ok_caught then 1 else 0);
      };
      f' = f + bits.bf;
      c' = c + bits.bc;
    };
    flips' = flips + sub.f;
    caught' = caught + sub.c;
  };
  if res.flips > 0 && res.flips == res.caught then res.caught else -1
}

run_roundtrip() -> int = verify_all_opcodes_roundtrip();
run_encode_samples() -> [int] = encode_all_opcode_samples();
main() -> int = run_roundtrip();
"#;
    let (_tmp, entry) = stage_with_driver("roundtrip_oracle", driver)?;
    let (_linked, unit) = link_and_compile_dot("roundtrip_oracle", &entry)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "check_lemire_tiers", &[])?,
        1
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "run_roundtrip", &[])?,
        80
    );
    let caught = call_jit_int(&jit, &unit, &mut ctx, "check_single_bit_flips", &[])?;
    assert!(
        caught >= 2_500,
        "expected >= 2500 single-bit flips caught, got {caught}"
    );
    eprintln!(
        "[x64_full] 80/80 canonical round-trip OK; {caught}/{caught} single-bit flips caught!"
    );

    let encoded = call_jit_bytes(&jit, &unit, &mut ctx, "run_encode_samples", &[])?;
    let hex_input: String = encoded
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(" ");
    let mut child = Command::new("/usr/bin/llvm-mc")
        .args([
            "--disassemble",
            "--triple=x86_64-unknown-linux-gnu",
            "--mcpu=icelake-server",
            "--output-asm-variant=1",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(hex_input.as_bytes())?;
    }
    let out = child.wait_with_output()?;
    assert!(
        out.status.success(),
        "llvm-mc failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        String::from_utf8(out.stderr)?.trim().is_empty(),
        "llvm-mc warnings/errors"
    );
    let asm = String::from_utf8(out.stdout)?;
    for needle in [
        "add\trax, r10",
        "imul\tr15, rdi",
        "cqo",
        "idiv\tr10",
        "cmovne\trax, r11",
        "addsd\txmm0, xmm14",
        "sqrtsd\txmm0, xmm15",
        "ucomisd\txmm14, xmm15",
        "cvtsi2sd\txmm14, r10",
        "cvttsd2si\trax, xmm14",
        "popcnt\trax, r10",
        "lzcnt\tr11, rdi",
        "tzcnt\tr12, r13",
        "pclmulqdq\txmm1, xmm10, 17",
        "pshufb\txmm2, xmm9",
        "vxorpd\txmm1, xmm2, xmm3",
        "vfmadd213sd\txmm13, xmm14, xmm15",
        "vgf2p8affineqb\txmm1, xmm2, xmm9, 27",
        "vpermb\txmm3, xmm4, xmm11",
        "vpdpbusd\tzmm5, zmm6, zmm12",
        "call\tr11",
        "jmp\tr11",
        "ret",
        "ud2",
        "nop",
    ] {
        assert!(
            asm.contains(needle),
            "llvm-mc disassembly missing `{needle}`:\n{asm}"
        );
    }
    Ok(())
}

const C_HARNESS: &str = r#"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { int64_t tag; int64_t payload; } ZedWord;
typedef struct { int64_t a; int64_t b; int64_t rc; } PairObj;
static int64_t g_live_objs = 0;

ZedWord zed_rt_alloc_pair(int64_t a, int64_t b) {
    PairObj *p = (PairObj *)malloc(sizeof(PairObj));
    p->a = a; p->b = b; p->rc = 1; g_live_objs += 1;
    ZedWord w = { 42, (int64_t)(uintptr_t)p };
    return w;
}
int64_t zed_rt_rc_inc(int64_t ptr) { PairObj *p = (PairObj *)(uintptr_t)ptr; return ++p->rc; }
int64_t zed_rt_rc_dec(int64_t ptr) {
    PairObj *p = (PairObj *)(uintptr_t)ptr;
    if (--p->rc == 0) { free(p); g_live_objs -= 1; return 0; }
    return p->rc;
}

extern int64_t zed_classify(int64_t x);
extern int64_t zed_fact(int64_t n);
extern int64_t zed_fib(int64_t n);
extern int64_t zed_collatz(int64_t n);
extern double zed_hypot_cmp(double a, double b, int64_t thresh);
extern int64_t zed_sum8(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
extern int64_t zed_caller8(int64_t base);
extern int64_t zed_tail_sum(int64_t n, int64_t acc);
extern int64_t zed_even_tail(int64_t n);
extern int64_t zed_odd_tail(int64_t n);
extern int64_t zed_apply_closure(int64_t x);
extern ZedWord zed_rt_pipeline(int64_t val);
extern int64_t zed_lut_lookup(int64_t idx);
extern int64_t zed_crypto_select(int64_t cond, int64_t t, int64_t f);

int main(void) {
    if (zed_classify(-5) != 15 || zed_classify(0) != 77) return 1;
    if (zed_classify(6) != 12 || zed_classify(25) != 125) return 2;
    if (zed_fact(0) != 1 || zed_fact(12) != 479001600LL) return 3;
    if (zed_fib(0) != 0 || zed_fib(1) != 1 || zed_fib(30) != 832040LL) return 4;
    if (zed_collatz(1) != 0 || zed_collatz(27) != 111) return 5;
    if (zed_hypot_cmp(3.0, 4.0, 4) != 5.5 || zed_hypot_cmp(3.0, 4.0, 6) != 5.0) return 6;
    if (zed_sum8(1, 2, 3, 4, 5, 6, 7, 8) != 44 || zed_caller8(10) != 125) return 7;
    if (zed_tail_sum(200000, 0) != 20000100000LL) return 8;
    if (zed_even_tail(100000) != 1 || zed_even_tail(100001) != 0 || zed_odd_tail(100001) != 1) return 9;
    if (zed_apply_closure(-9) != 27 || zed_apply_closure(40) != 140) return 10;
    ZedWord rw = zed_rt_pipeline(100);
    if (rw.tag != 44 || rw.payload != 210 || g_live_objs != 0) return 11;
    for (int64_t i = 0; i < 8; i++) { if (zed_lut_lookup(i) != (i + 1) * 11) return 12; }
    if (zed_crypto_select(1, 1337, 9999) != 1337 || zed_crypto_select(0, 1337, 9999) != 9999) return 13;
    if (zed_crypto_select(-42, -555, 777) != -555) return 14;
    puts("PURE_ZED_X64_FULL_HW_OK");
    return 0;
}
"#;

#[test]
fn x64_full_emits_real_elf64_links_with_cc_and_lld_and_executes_on_hardware() -> TestRes {
    let driver = r#"
import suite_emit.{emit_full_suite_elf64, verify_patch_and_fail_closed};
run_emit_elf() -> [int] = emit_full_suite_elf64();
run_fail_closed() -> int = verify_patch_and_fail_closed();
main() -> int = run_fail_closed();
"#;
    let (_tmp_ws, entry) = stage_with_driver("full_native", driver)?;
    let (_linked, unit) = link_and_compile_dot("full_native", &entry)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "run_fail_closed", &[])?,
        13
    );

    let elf_bytes = call_jit_bytes(&jit, &unit, &mut ctx, "run_emit_elf", &[])?;
    assert!(elf_bytes.len() > 1024 && &elf_bytes[0..4] == b"\x7fELF");
    assert_eq!((elf_bytes[4], elf_bytes[18]), (2, 62));

    let summary = inspect_elf_summary(&elf_bytes)?;
    assert!(summary.text_bytes >= 500);
    let syms = list_elf_symbols(&elf_bytes)?;
    for req in [
        "zed_classify",
        "zed_fact",
        "zed_fib",
        "zed_collatz",
        "zed_hypot_cmp",
        "zed_sum8",
        "zed_caller8",
        "zed_tail_sum",
        "zed_even_tail",
        "zed_odd_tail",
        "zed_apply_closure",
        "zed_rt_pipeline",
        "zed_lut_lookup",
        "zed_crypto_select",
        "zed_rt_alloc_pair",
        "zed_rt_rc_inc",
        "zed_rt_rc_dec",
    ] {
        assert!(syms.iter().any(|s| s == req), "missing symbol `{req}`");
    }
    let elf_info = inspect_elf64(&elf_bytes)?;
    assert!(elf_info.undefined.iter().any(|u| u == "zed_rt_alloc_pair"));

    let tmp = TempDirGuard::new("hw_exec")?;
    let obj_path = tmp.path().join("pure_zed_x64_full.o");
    fs::write(&obj_path, &elf_bytes)?;

    let readelf = Command::new("/usr/bin/readelf")
        .args(["-h", "-S", "-s", "-r"])
        .arg(&obj_path)
        .output()?;
    assert!(readelf.status.success(), "readelf failed: {readelf:?}");
    let re_txt = String::from_utf8(readelf.stdout)?;
    for needle in [
        ".text",
        ".rodata",
        ".rela.text",
        ".note.GNU-stack",
        "R_X86_64_PLT32",
        "R_X86_64_PC32",
        "R_X86_64_64",
        "zed_ro_lut8",
        "zed_rt_alloc_pair",
    ] {
        assert!(
            re_txt.contains(needle),
            "readelf missing `{needle}`:\n{re_txt}"
        );
    }

    let objdump = Command::new("/usr/bin/objdump")
        .args(["-d", "-r", "-M", "intel"])
        .arg(&obj_path)
        .output()?;
    assert!(objdump.status.success(), "objdump failed: {objdump:?}");
    let disasm = String::from_utf8(objdump.stdout)?;
    for needle in [
        "sqrtsd",
        "cvtsi2sd",
        "ucomisd",
        "idiv",
        "ud2",
        "cmovne",
        "call   r11",
    ] {
        assert!(
            disasm.contains(needle),
            "objdump missing `{needle}`:\n{disasm}"
        );
    }

    let ts_start = disasm
        .find("<zed_tail_sum>:")
        .ok_or("missing zed_tail_sum")?;
    let ts_end = disasm[ts_start..]
        .find("<zed_even_tail>:")
        .ok_or("missing zed_even_tail")?;
    let ts_asm = &disasm[ts_start..ts_start + ts_end];
    assert!(
        ts_asm.contains("\tjmp ") && !ts_asm.contains("\tcall "),
        "bad tail_sum:\n{ts_asm}"
    );

    let cs_start = disasm
        .find("<zed_crypto_select>:")
        .ok_or("missing zed_crypto_select")?;
    let cs_rest = &disasm[cs_start..];
    let cs_asm = cs_rest[1..]
        .find("\n00000000")
        .map_or(cs_rest, |end| &cs_rest[..end + 1]);
    assert!(
        cs_asm.contains("cmovne") && cs_asm.contains("QWORD PTR [rbp-") && cs_asm.contains("xor")
    );
    for bad in [
        "\tje ",
        "\tjne ",
        "\tjz ",
        "\tjnz ",
        "\tjl ",
        "\tjg ",
        "\tjle ",
        "\tjge ",
        "\tjb ",
        "\tjae ",
        "\tja ",
        "\tjbe ",
        "\tjs ",
        "\tjns ",
        "\tjo ",
        "\tjno ",
        "\tjp ",
        "\tjnp ",
        "\tidiv ",
        "\tdiv ",
        "\tpopcnt ",
        "\tlzcnt ",
        "\ttzcnt ",
    ] {
        assert!(
            !cs_asm.contains(bad),
            "@cryptosafe emitted `{bad}`:\n{cs_asm}"
        );
    }

    let c_path = tmp.path().join("harness.c");
    fs::write(&c_path, C_HARNESS)?;
    for (tag, extra) in [("gnu_ld", &[][..]), ("lld", &["-fuse-ld=lld"][..])] {
        let exe_path = tmp.path().join(format!("run_x64_full_{tag}"));
        let cc = Command::new("/usr/bin/cc")
            .args(["-O2", "-no-pie"])
            .args(extra)
            .arg(&c_path)
            .arg(&obj_path)
            .args(["-lm", "-o"])
            .arg(&exe_path)
            .output()?;
        assert!(
            cc.status.success(),
            "cc ({tag}) failed: {}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = Command::new(&exe_path).output()?;
        assert!(
            run.status.success(),
            "hw run ({tag}) failed: {:?}",
            run.status
        );
        assert_eq!(
            String::from_utf8(run.stdout)?.trim(),
            "PURE_ZED_X64_FULL_HW_OK"
        );
        eprintln!(
            "[x64_full] native x86-64 hardware execution via {tag}: PURE_ZED_X64_FULL_HW_OK!"
        );
    }
    Ok(())
}

const CR1_HW_HARNESS: &str = r#"
#include <math.h>
#include <stdint.h>
#include <stdio.h>

extern int64_t zed_dowhile_keep(int64_t x, int64_t *buf);
extern int64_t zed_swap_cycle_reg(int64_t a, int64_t b, int64_t k);
extern int64_t zed_swap_cycle_spill(int64_t a, int64_t b, int64_t k);
extern int64_t zed_fcmp_ordered(double a, double b);

int main(void) {
    int64_t buf[2] = { 5, 0 };
    if (zed_dowhile_keep(42, buf) != 210 || buf[0] != 0 || buf[1] != 210) return 1;
    if (zed_swap_cycle_reg(10, 3, 0) != 7 || zed_swap_cycle_reg(10, 3, 1) != -7) return 2;
    if (zed_swap_cycle_reg(10, 3, 2) != 7 || zed_swap_cycle_reg(10, 3, 5) != -7) return 3;
    if (zed_swap_cycle_spill(10, 3, 0) != 7 || zed_swap_cycle_spill(10, 3, 1) != -7) return 4;
    if (zed_swap_cycle_spill(10, 3, 2) != 7 || zed_swap_cycle_spill(10, 3, 5) != -7) return 5;
    if (zed_fcmp_ordered(1.0, 1.0) != 1 || zed_fcmp_ordered(NAN, 1.0) != 0) return 6;
    puts("PURE_ZED_X64_CR1_HW_OK");
    return 0;
}
"#;

#[test]
fn x64_full_cr1_adversarial_ct_ir_liveness_and_live_hw_regressions() -> TestRes {
    let driver = r#"
import decode.{decode_inst};
import elf64.{Elf64Input, compose_units, elf64_emit_object};
import encode.{encode_inst_into};
import inst.{
  CC_AE, CC_E, CC_G, CC_NP, CC_P, OP_ADD_RI, OP_ADD_RR, OP_CALL_REG, OP_CALL_REL32, OP_CMOVCC, OP_CMP_RR,
  OP_IMUL_RR, OP_JCC_REL32, OP_JMP_REG, OP_JMP_REL32, OP_LEA_MEM, OP_LEA_RIP, OP_LOAD_MEM, OP_LOAD_SIB,
  OP_LZCNT, OP_MOVQ_GPR_XMM, OP_MOVSD_LOAD, OP_MOVSD_RIP, OP_MOV_RI32, OP_MOV_RR, OP_NEG_R, OP_NOP, OP_PCLMULQDQ, OP_POPCNT, OP_POP_R, OP_PSHUFB,
  OP_PUSH_R, OP_RET, OP_SETCC, OP_SHL_CL, OP_SHL_RI, OP_STORE_MEM, OP_STORE_ZERO_MEM, OP_SUB_RI,
  OP_SUB_RR, OP_TEST_RR, OP_TZCNT, OP_XOR_RR, REG_R10, REG_R11, REG_R12, REG_R14, REG_R8, REG_RAX,
  REG_RBP, REG_RBX, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP, X64Inst, inst_mem, inst_ri, inst_rr,
  inst_zero, mk_inst,
};
import ir.{
  IR_ADD, IR_BLOCK_PARAM, IR_BR_IF, IR_CALL, IR_CALL_INDIRECT, IR_CALL_WORD, IR_CMP, IR_CONST_I64,
  IR_FCMP, IR_JMP, IR_LOAD_I64, IR_PARAM, IR_POPCNT, IR_RET, IR_SHL, IR_STORE_I64, IR_SUB, IR_WORD_HI,
  IrFunc, TY_F64, TY_I64,
};
import ir_validate.{ir_validate};
import isa_tiers.{TIER_BASELINE_MASK, TIER_V3_PLUS_MASK};
import lower.{UnitImage};
import mop_verify.{verify_machine_code};
import par_copy.{emit1};
import pipeline.{compile_and_verify_fn, compile_ir_func};

local enc_seq(xs: [X64Inst]) -> [int] = loop i {
  initial .b: [int] = [];
  while i < xs.len;
  ins = xs[i] else #outOfBounds -> inst_zero(OP_RET);
  b' = encode_inst_into(b, ins) else #invalidInst -> b.push(6);
}.b;

local ct_code(
  xs: [X64Inst],
  rels: [int],
  feats: int,
  cs: bool,
  sg: int,
  sx: int,
) -> int = match verify_machine_code(enc_seq(xs), rels, feats, cs, sg, sx) {
  #decodeError -> 1,
  #isaViolation -> 2,
  #meetsViolation -> 3,
  #ctViolation -> 4,
  _ -> 0,
};

// Verifies ALL 9 adversarial CT probes (A..I), variable shift, C1-14 non-DOIT popcnt/lzcnt/tzcnt,
// call return conservative taint, and valid positive controls (returns 18 on 100% pass).
check_ct_probes() -> int {
  p0 = [mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP)];
  ep = [mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)];
  // A: direct secret load -> 4
  pa = ct_code([inst_mem(OP_LOAD_MEM, REG_RAX, REG_RDI, 0), inst_zero(OP_RET)], [], TIER_V3_PLUS_MASK, true, 128, 0);
  // B: spill reload taint laundering -> 4
  pb = ct_code(
    p0.concat([
      inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, -8),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RAX, 0),
      inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
    ]).concat(ep),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // C: intra-fn jmp skipping xor clear -> 4
  pc = ct_code(
    [
      mk_inst(OP_JMP_REL32, 0, 0, 0, 0, 0, 3, 0),
      inst_rr(OP_XOR_RR, REG_RDI, REG_RDI),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RDI, 0),
      inst_zero(OP_RET),
    ],
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // D: MOP_OPAQUE (pclmulqdq -> pshufb control) taint propagation -> 4; public ctrl -> 0
  pd = ct_code(
    [mk_inst(OP_PCLMULQDQ, 2, 1, 0, 0, 0, 0, 0), inst_rr(OP_PSHUFB, 3, 2), inst_zero(OP_RET)],
    [], TIER_V3_PLUS_MASK, true, 0, 2,
  );
  pd_ok = ct_code(
    [mk_inst(OP_PCLMULQDQ, 2, 4, 0, 0, 0, 0, 0), inst_rr(OP_PSHUFB, 3, 2), inst_zero(OP_RET)],
    [], TIER_V3_PLUS_MASK, true, 0, 2,
  );
  // E: ALU flag taint -> cmove -> load -> 4
  pe = ct_code(
    [
      inst_ri(OP_MOV_RI32, REG_RAX, 0),
      inst_ri(OP_MOV_RI32, REG_RCX, 4096),
      inst_rr(OP_ADD_RR, REG_RDI, REG_RDI),
      mk_inst(OP_CMOVCC, REG_RAX, REG_RCX, 0, 0, CC_E, 0, 0),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RAX, 0),
      inst_zero(OP_RET),
    ],
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // F: push/pop taint laundering -> 4
  pf = ct_code(
    [
      mk_inst(OP_PUSH_R, 0, REG_RDI, 0, 0, 0, 0, 0),
      mk_inst(OP_POP_R, REG_RAX, 0, 0, 0, 0, 0, 0),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RAX, 0),
      inst_zero(OP_RET),
    ],
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // G: neg r14 taint erasure -> 4
  pg = ct_code(
    [
      inst_rr(OP_MOV_RR, REG_R14, REG_RDI),
      mk_inst(OP_NEG_R, REG_R14, 0, 0, 0, 0, 0, 0),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_R14, 0),
      inst_zero(OP_RET),
    ],
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // H: setcc partial-byte taint erasure -> 4
  ph = ct_code(
    [
      inst_rr(OP_MOV_RR, REG_RAX, REG_RDI),
      inst_rr(OP_TEST_RR, REG_RCX, REG_RCX),
      mk_inst(OP_SETCC, REG_RAX, 0, 0, 0, CC_E, 0, 0),
      inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
      inst_zero(OP_RET),
    ],
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // I: skipped spill wipe -> 4; valid wipe -> 0; dirty tail jmp r11 / rel32 -> 4
  pi1 = ct_code(
    p0.concat([
      inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
      mk_inst(OP_JMP_REL32, 0, 0, 0, 0, 0, 8, 0),
      inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
    ]).concat(ep),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  pi_ok = ct_code(
    p0.concat([
      inst_ri(OP_SUB_RI, REG_RSP, 16),
      inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
      inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
      inst_ri(OP_ADD_RI, REG_RSP, 16),
    ]).concat(ep),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  pi_tail_reg = ct_code(
    p0.concat([
      inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
      mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
      mk_inst(OP_JMP_REG, 0, REG_R11, 0, 0, 0, 0, 0),
    ]),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  pi_tail_rel_code = p0.concat([
    inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    mk_inst(OP_JMP_REL32, 0, 0, 0, 0, 0, 0, 0),
  ]);
  pi_tail_rel_bytes = enc_seq(pi_tail_rel_code);
  pi_tail_rel = match verify_machine_code(
    pi_tail_rel_bytes, [pi_tail_rel_bytes.len - 4], TIER_V3_PLUS_MASK, true, 128, 0,
  ) { #ctViolation -> 4, _ -> 0 };
  // J: secret shift count rcx -> 4; public rcx + secret rax -> 0
  pj_bad = ct_code([mk_inst(OP_SHL_CL, REG_RAX, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)], [], TIER_V3_PLUS_MASK, true, 2, 0);
  pj_ok = ct_code([mk_inst(OP_SHL_CL, REG_RAX, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)], [], TIER_V3_PLUS_MASK, true, 1, 0);
  // K (C1-14): POPCNT/LZCNT/TZCNT rejected in @cryptosafe even on public regs, allowed in non-@cryptosafe
  pk_pop = ct_code([inst_rr(OP_POPCNT, REG_RAX, REG_RCX), inst_zero(OP_RET)], [], TIER_V3_PLUS_MASK, true, 0, 0);
  pk_lz = ct_code([inst_rr(OP_LZCNT, REG_RAX, REG_RCX), inst_zero(OP_RET)], [], TIER_V3_PLUS_MASK, true, 0, 0);
  pk_tz = ct_code([inst_rr(OP_TZCNT, REG_RAX, REG_RCX), inst_zero(OP_RET)], [], TIER_V3_PLUS_MASK, true, 0, 0);
  pk_noncs = ct_code([inst_rr(OP_POPCNT, REG_RAX, REG_RCX), inst_zero(OP_RET)], [], TIER_V3_PLUS_MASK, false, 0, 0);
  // L: call return conservatively taints rax -> load from [rax] fails closed
  pl_seq = p0.concat([
    mk_inst(OP_CALL_REL32, 0, 0, 0, 0, 0, 0, 0),
    inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
  ]).concat(ep);
  pl_bytes = enc_seq(pl_seq);
  pl = match verify_machine_code(pl_bytes, [5], TIER_V3_PLUS_MASK, true, 0, 0) { #ctViolation -> 4, _ -> 0 };

  (if pa == 4 then 1 else 0) + (if pb == 4 then 1 else 0) + (if pc == 4 then 1 else 0)
    + (if pd == 4 && pd_ok == 0 then 1 else 0) + (if pe == 4 then 1 else 0) + (if pf == 4 then 1 else 0)
    + (if pg == 4 then 1 else 0) + (if ph == 4 then 1 else 0) + (if pi1 == 4 && pi_ok == 0 then 1 else 0)
    + (if pi_tail_reg == 4 && pi_tail_rel == 4 then 1 else 0) + (if pj_bad == 4 && pj_ok == 0 then 1 else 0)
    + (if pk_pop == 4 && pk_lz == 4 && pk_tz == 4 && pk_noncs == 0 then 1 else 0) + (if pl == 4 then 1 else 0)
}

// Verifies 8-hop backward phi chain, secret IR_SHL, IR_POPCNT in @cryptosafe, def-before-use,
// duplicate phi_dsts, non-prefix IR_PARAM, emit1 fail-closed 0x06, and out-of-range decode bytes.
check_ir_and_enc_regressions() -> int {
  // Legal reducible RPO 8-hop cyclic phi loop: B0(p0=sec,c0=0) -> B1 -> ... -> B7(br_if) -> B8 -> B1[p0]
  phi8 = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 10,
    block_start: [0, 3, 5, 7, 9, 11, 13, 15, 17, 18],
    block_len: [3, 2, 2, 2, 2, 2, 2, 2, 1, 2],
    ops: [
      IR_PARAM, IR_CONST_I64, IR_JMP,
      IR_BLOCK_PARAM, IR_JMP, IR_BLOCK_PARAM, IR_JMP, IR_BLOCK_PARAM, IR_JMP,
      IR_BLOCK_PARAM, IR_JMP, IR_BLOCK_PARAM, IR_JMP, IR_BLOCK_PARAM, IR_JMP,
      IR_BLOCK_PARAM, IR_BR_IF, IR_JMP, IR_CONST_I64, IR_RET,
    ],
    types: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    a0: [0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 15, 1, 0, 18],
    a1: [0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 7, 0, 0],
    a2: [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 9, 1, 0, 0],
    imm: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    secret: [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [3, 5, 7, 9, 11, 13, 15, 3], phi_srcs: [1, 3, 5, 7, 9, 11, 13, 0],
  );
  r_phi8 = match compile_ir_func(phi8, 5, 4, 13) { #cryptoViolation -> 1, _ -> 0 };
  // Secret shift count & non-DOIT IR_POPCNT in @cryptosafe
  sh_fn = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 1, block_start: [0], block_len: [4],
    ops: [IR_PARAM, IR_PARAM, IR_SHL, IR_RET], types: [0, 0, 0, 0],
    a0: [0, 0, 0, 2], a1: [0, 0, 1, 0], a2: [0, 0, 0, 0], imm: [0, 1, 0, 0], secret: [0, 1, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  r_sh = match ir_validate(sh_fn) { #cryptoViolation -> 1, _ -> 0 };
  pop_fn = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 1, block_start: [0], block_len: [3],
    ops: [IR_PARAM, IR_POPCNT, IR_RET], types: [0, 0, 0],
    a0: [0, 0, 1], a1: [0, 0, 0], a2: [0, 0, 0], imm: [0, 0, 0], secret: [0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  r_pop = match ir_validate(pop_fn) { #cryptoViolation -> 1, _ -> 0 };
  // Non-phi def-before-use, duplicate phi_dsts, non-prefix IR_PARAM
  ubd_fn = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 1, block_start: [0], block_len: [3],
    ops: [IR_ADD, IR_CONST_I64, IR_RET], types: [0, 0, 0],
    a0: [1, 0, 0], a1: [1, 0, 0], a2: [0, 0, 0], imm: [0, 5, 0], secret: [0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  r_ubd = match ir_validate(ubd_fn) { #invalidIr -> 1, _ -> 0 };
  dup_phi = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 2, block_start: [0, 2], block_len: [2, 2],
    ops: [IR_CONST_I64, IR_JMP, IR_BLOCK_PARAM, IR_RET], types: [0, 0, 0, 0],
    a0: [0, 1, 0, 2], a1: [0, 0, 0, 0], a2: [0, 2, 0, 0], imm: [1, 0, 0, 0], secret: [0, 0, 0, 0],
    call_args: [], phi_dsts: [2, 2], phi_srcs: [0, 0],
  );
  r_dup = match ir_validate(dup_phi) { #invalidIr -> 1, _ -> 0 };
  mid_par = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 1, block_start: [0], block_len: [3],
    ops: [IR_CONST_I64, IR_PARAM, IR_RET], types: [0, 0, 0],
    a0: [0, 0, 1], a1: [0, 0, 0], a2: [0, 0, 0], imm: [99, 0, 0], secret: [0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  r_par = match ir_validate(mid_par) { #invalidIr -> 1, _ -> 0 };
  // emit1 fail-closed 0x06 -> #decodeError; out-of-range VEX/imm32 byte -> #decodeError
  bad_emit = emit1([], inst_rr(OP_MOV_RR, 99, 0));
  r_emit = match verify_machine_code(bad_emit, [], TIER_BASELINE_MASK, false, 0, 0) { #decodeError -> 1, _ -> 0 };
  r_oob = match decode_inst([197, 256 + 249, 87, 195], 0) { #decodeError -> 1, _ -> 0 };
  r_phi8 + r_sh + r_pop + r_ubd + r_dup + r_par + r_emit + r_oob
}

// Verifies ALL Round-2 adversarial @cryptosafe & IR/Meets probes (returns 15 on 100% pass).
check_r2_ct_and_ir_regressions() -> int {
  pr = [
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0),
    inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16),
  ];
  ep = [inst_ri(OP_ADD_RI, REG_RSP, 16), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)];
  p0 = [mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP)];
  e0 = [mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)];
  // R2-B1a: [rbp-8] -> [rsp+8] alias -> #ctViolation (4)
  b1a = ct_code(
    pr.concat([
      inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RSP, 8),
      inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
      inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
    ]).concat(ep),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B1b: lea r10, [rbp-8]; mov [r10], rdi; mov rax, [rbp-8] -> #ctViolation (4)
  b1b = ct_code(
    pr.concat([
      inst_mem(OP_LEA_MEM, REG_R10, REG_RBP, -8),
      inst_mem(OP_STORE_MEM, REG_R10, REG_RDI, 0),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, -8),
      inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
    ]).concat(ep),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B1c: [rbp-8] -> OP_LOAD_SIB [rbp + r10*1 - 8] -> #ctViolation (4)
  b1c = ct_code(
    pr.concat([
      inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
      inst_rr(OP_XOR_RR, REG_R10, REG_R10),
      mk_inst(OP_LOAD_SIB, REG_RAX, REG_RBP, REG_R10, 1, 0, -8, 0),
      inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
      inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
    ]).concat(ep),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B1d: unaligned 7-byte overlap [rbp-8] -> [rbp-7] -> #ctViolation (4)
  b1d = ct_code(
    pr.concat([
      inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, -7),
      inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
      inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
    ]).concat(ep),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B1e: rbp mutation fake wipe + taint laundering -> #ctViolation (4)
  b1e = ct_code(
    pr.concat([
      inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
      inst_ri(OP_SUB_RI, REG_RBP, 8),
      inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
      inst_ri(OP_ADD_RI, REG_RBP, 8),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, -8),
      inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
    ]).concat(ep),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B1f: push rdi -> [rbp-8] alias + unwiped stack spill -> #ctViolation (4)
  b1f = ct_code(
    p0.concat([
      mk_inst(OP_PUSH_R, 0, REG_RDI, 0, 0, 0, 0, 0),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, -8),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RAX, 0),
      mk_inst(OP_POP_R, REG_RCX, 0, 0, 0, 0, 0, 0),
    ]).concat(e0),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B2a: shl rax, 0 preserves secret RFLAGS -> #ctViolation (4)
  b2a = ct_code(
    [
      inst_ri(OP_MOV_RI32, REG_RAX, 0),
      inst_ri(OP_MOV_RI32, REG_R8, 4096),
      inst_rr(OP_TEST_RR, REG_RDI, REG_RDI),
      inst_ri(OP_SHL_RI, REG_RAX, 0),
      mk_inst(OP_CMOVCC, REG_RAX, REG_R8, 0, 0, CC_E, 0, 0),
      inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
      inst_zero(OP_RET),
    ],
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B2b: shl rax, cl with cl==0 preserves secret RFLAGS -> #ctViolation (4)
  b2b = ct_code(
    [
      inst_rr(OP_XOR_RR, REG_RCX, REG_RCX),
      inst_rr(OP_XOR_RR, REG_RAX, REG_RAX),
      inst_ri(OP_MOV_RI32, REG_R8, 4096),
      inst_rr(OP_TEST_RR, REG_RDI, REG_RDI),
      mk_inst(OP_SHL_CL, REG_RAX, 0, 0, 0, 0, 0, 0),
      mk_inst(OP_CMOVCC, REG_RAX, REG_R8, 0, 0, CC_E, 0, 0),
      inst_mem(OP_LOAD_MEM, REG_RDX, REG_RAX, 0),
      inst_zero(OP_RET),
    ],
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B2c: imul rax, rcx leaves ZF undefined (must not erase secret flags_sec) -> #ctViolation (4)
  b2_imul = ct_code(
    [
      inst_ri(OP_MOV_RI32, REG_RAX, 1),
      inst_ri(OP_MOV_RI32, REG_RCX, 2),
      inst_ri(OP_MOV_RI32, REG_R8, 4096),
      inst_rr(OP_TEST_RR, REG_RDI, REG_RDI),
      inst_rr(OP_IMUL_RR, REG_RAX, REG_RCX),
      mk_inst(OP_CMOVCC, REG_RAX, REG_R8, 0, 0, CC_E, 0, 0),
      inst_mem(OP_LOAD_MEM, REG_RDX, REG_RAX, 0),
      inst_zero(OP_RET),
    ],
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B2d: relocated call taints flags_sec AND SysV caller-saved r8 -> #ctViolation (4)
  b2c_bytes = enc_seq(p0.concat([
    mk_inst(OP_CALL_REL32, 0, 0, 0, 0, 0, 0, 0),
    inst_ri(OP_MOV_RI32, REG_RCX, 0),
    inst_ri(OP_MOV_RI32, REG_R8, 4096),
    mk_inst(OP_CMOVCC, REG_RCX, REG_R8, 0, 0, CC_E, 0, 0),
    inst_mem(OP_LOAD_MEM, REG_R10, REG_RCX, 0),
  ]).concat(e0));
  b2c = match verify_machine_code(b2c_bytes, [5], TIER_V3_PLUS_MASK, true, 128, 0) { #ctViolation -> 4, _ -> 0 };
  b2d_bytes = enc_seq(p0.concat([
    mk_inst(OP_CALL_REL32, 0, 0, 0, 0, 0, 0, 0),
    inst_mem(OP_LOAD_MEM, REG_R10, REG_R8, 0),
  ]).concat(e0));
  b2d = match verify_machine_code(b2d_bytes, [5], TIER_V3_PLUS_MASK, true, 128, 0) { #ctViolation -> 4, _ -> 0 };
  // R2-B3a: unrelocated call +3 skipping xor rdi, rdi in @cryptosafe -> #ctViolation (4)
  b3a = ct_code(
    p0.concat([
      mk_inst(OP_CALL_REL32, 0, 0, 0, 0, 0, 3, 0),
      inst_rr(OP_XOR_RR, REG_RDI, REG_RDI),
      inst_mem(OP_LOAD_MEM, REG_RAX, REG_RDI, 0),
    ]).concat(e0),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R2-B3b: unrelocated call +1 targeting mid-instruction -> #meetsViolation (3)
  b3b = ct_code(
    p0.concat([
      mk_inst(OP_CALL_REL32, 0, 0, 0, 0, 0, 1, 0),
      inst_rr(OP_XOR_RR, REG_RDI, REG_RDI),
    ]).concat(e0),
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  // R2-B4: IR_STORE_I64 -> IR_LOAD_I64 secret laundering in @cryptosafe -> #cryptoViolation
  mem_launder = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 1, block_start: [0], block_len: [6],
    ops: [IR_PARAM, IR_PARAM, IR_STORE_I64, IR_LOAD_I64, IR_SHL, IR_RET],
    types: [0, 0, 0, 0, 0, 0],
    a0: [0, 0, 1, 1, 1, 4], a1: [0, 0, 0, 0, 3, 0], a2: [0, 0, 0, 0, 0, 0],
    imm: [0, 1, 0, 0, 0, 0], secret: [1, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  b4 = match ir_validate(mem_launder) { #cryptoViolation -> 1, _ -> 0 };
  // Forward phi_src defined after IR_JMP -> #invalidIr
  fwd_phi = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 2,
    block_start: [0, 1], block_len: [1, 3],
    ops: [IR_JMP, IR_BLOCK_PARAM, IR_CONST_I64, IR_RET],
    types: [0, 0, 0, 0],
    a0: [1, 0, 0, 1], a1: [0, 0, 0, 0], a2: [1, 0, 0, 0],
    imm: [0, 0, 42, 0], secret: [0, 0, 0, 0],
    call_args: [], phi_dsts: [1], phi_srcs: [2],
  );
  b_fwd = match ir_validate(fwd_phi) { #invalidIr -> 1, _ -> 0 };

  (if b1a == 4 then 1 else 0) + (if b1b == 4 then 1 else 0) + (if b1c == 4 then 1 else 0)
    + (if b1d == 4 then 1 else 0) + (if b1e == 3 || b1e == 4 then 1 else 0) + (if b1f == 4 then 1 else 0)
    + (if b2a == 4 then 1 else 0) + (if b2b == 4 then 1 else 0) + (if b2_imul == 4 then 1 else 0)
    + (if b2c == 4 then 1 else 0) + (if b2d == 4 then 1 else 0) + (if b3a == 3 || b3a == 4 then 1 else 0)
    + (if b3b == 3 then 1 else 0) + b4 + b_fwd
}

// Verifies all 16 Round-3 soundness regressions (R3-B1..R3-B5) fail closed.
check_r3_soundness_regressions() -> int {
  // R3-B1a/b/c: early add rsp, 0 / add rsp, 8 / push r12; pop r12 must lock frame_locked
  r3_1a = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16), inst_ri(OP_ADD_RI, REG_RSP, 0),
    inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16), inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
    inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, 8), inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
    inst_ri(OP_ADD_RI, REG_RSP, 32), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  r3_1b = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16), inst_ri(OP_ADD_RI, REG_RSP, 8),
    inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, 0), inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
    inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8), inst_ri(OP_ADD_RI, REG_RSP, 8),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  r3_1c = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    mk_inst(OP_PUSH_R, 0, REG_R12, 0, 0, 0, 0, 0), mk_inst(OP_POP_R, REG_R12, 0, 0, 0, 0, 0, 0),
    inst_ri(OP_SUB_RI, REG_RSP, 16), inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
    inst_rr(OP_MOV_RR, REG_RBP, REG_RSP), inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, 8),
    inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0), inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
    inst_ri(OP_ADD_RI, REG_RSP, 16), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  // R3-B2a..e: mov r10, rbp / mov r10, rsp / [rbp+0] / [rbp+16] / mid-frame push rbp; pop r10
  r3_2a = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16), inst_rr(OP_MOV_RR, REG_R10, REG_RBP),
    inst_mem(OP_STORE_MEM, REG_R10, REG_RDI, -8), inst_ri(OP_ADD_RI, REG_RSP, 16),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  r3_2b = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16), inst_rr(OP_MOV_RR, REG_R10, REG_RSP),
    inst_mem(OP_STORE_MEM, REG_R10, REG_RDI, 8), inst_ri(OP_ADD_RI, REG_RSP, 16),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  r3_2c = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, 0), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  r3_2d = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, 16), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  r3_2e = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), mk_inst(OP_POP_R, REG_R10, 0, 0, 0, 0, 0, 0),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  // R3-B3a/b/c: sub rsp, r10 / pop rsp / mov rsp, r10 -> #meetsViolation (3)
  r3_3a_seq = [
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_MOV_RI32, REG_R10, 8), inst_rr(OP_SUB_RR, REG_RSP, REG_R10),
    mk_inst(OP_CALL_REL32, 0, 0, 0, 0, 0, 0, 0), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ];
  r3_3a_pre = enc_seq([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_MOV_RI32, REG_R10, 8), inst_rr(OP_SUB_RR, REG_RSP, REG_R10),
  ]);
  r3_3a = ct_code(r3_3a_seq, [r3_3a_pre.len + 1], TIER_V3_PLUS_MASK, false, 0, 0);
  r3_3b = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), mk_inst(OP_POP_R, REG_RSP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 0, 0);
  r3_3c = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_rr(OP_MOV_RR, REG_RSP, REG_R10), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, false, 0, 0);
  // R3-B4a/b/c: IR_CALL / IR_CALL_INDIRECT / IR_CALL_WORD -> virtual mem_node -> IR_LOAD_I64 -> IR_SHL
  c_dir = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 1, block_start: [0], block_len: [6],
    ops: [IR_PARAM, IR_PARAM, IR_CALL, IR_LOAD_I64, IR_SHL, IR_RET],
    types: [0, 0, 0, 0, 0, 0], a0: [0, 0, 0, 1, 1, 4], a1: [0, 0, 0, 0, 3, 0], a2: [0, 0, 2, 0, 0, 0],
    imm: [0, 1, 0, 0, 0, 0], secret: [1, 0, 0, 0, 0, 0], call_args: [0, 1], phi_dsts: [], phi_srcs: [],
  );
  c_ind = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 1, block_start: [0], block_len: [6],
    ops: [IR_PARAM, IR_PARAM, IR_CALL_INDIRECT, IR_LOAD_I64, IR_SHL, IR_RET],
    types: [0, 0, 0, 0, 0, 0], a0: [0, 0, 1, 1, 1, 4], a1: [0, 0, 0, 0, 3, 0], a2: [0, 0, 2, 0, 0, 0],
    imm: [0, 1, 0, 0, 0, 0], secret: [1, 0, 0, 0, 0, 0], call_args: [0, 1], phi_dsts: [], phi_srcs: [],
  );
  c_wrd = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 1, block_start: [0], block_len: [6],
    ops: [IR_PARAM, IR_PARAM, IR_CALL_WORD, IR_LOAD_I64, IR_SHL, IR_RET],
    types: [0, 0, 0, 0, 0, 0], a0: [0, 0, 0, 1, 1, 4], a1: [0, 0, 0, 0, 3, 0], a2: [0, 0, 2, 0, 0, 0],
    imm: [0, 1, 0, 0, 0, 0], secret: [1, 0, 0, 0, 0, 0], call_args: [0, 1], phi_dsts: [], phi_srcs: [],
  );
  r3_4a = match ir_validate(c_dir) { #cryptoViolation -> 1, _ -> 0 };
  r3_4b = match ir_validate(c_ind) { #cryptoViolation -> 1, _ -> 0 };
  r3_4c = match ir_validate(c_wrd) { #cryptoViolation -> 1, _ -> 0 };
  // R3-B5a/b: IR_BR_IF -> block with IR_BLOCK_PARAM & incomplete IR_JMP phi slice -> #invalidIr
  br_bp = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 2,
    block_start: [0, 2], block_len: [2, 2],
    ops: [IR_PARAM, IR_BR_IF, IR_BLOCK_PARAM, IR_RET], types: [0, 0, 0, 0],
    a0: [0, 0, 0, 2], a1: [0, 1, 0, 0], a2: [0, 1, 0, 0], imm: [0, 0, 0, 0], secret: [0, 0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  jmp_part = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 2,
    block_start: [0, 2], block_len: [2, 3],
    ops: [IR_PARAM, IR_JMP, IR_BLOCK_PARAM, IR_BLOCK_PARAM, IR_RET], types: [0, 0, 0, 0, 0],
    a0: [0, 1, 0, 0, 3], a1: [0, 0, 0, 0, 0], a2: [0, 1, 0, 0, 0], imm: [0, 0, 0, 0, 0],
    secret: [0, 0, 0, 0, 0], call_args: [], phi_dsts: [2], phi_srcs: [0],
  );
  r3_5a = match ir_validate(br_bp) { #invalidIr -> 1, _ -> 0 };
  r3_5b = match ir_validate(jmp_part) { #invalidIr -> 1, _ -> 0 };
  (if r3_1a == 3 || r3_1a == 4 then 1 else 0) + (if r3_1b == 3 || r3_1b == 4 then 1 else 0)
    + (if r3_1c == 3 || r3_1c == 4 then 1 else 0)
    + (if r3_2a == 4 then 1 else 0) + (if r3_2b == 4 then 1 else 0) + (if r3_2c == 4 then 1 else 0)
    + (if r3_2d == 4 then 1 else 0) + (if r3_2e == 4 then 1 else 0) + (if r3_3a == 3 then 1 else 0)
    + (if r3_3b == 3 then 1 else 0) + (if r3_3c == 3 then 1 else 0) + r3_4a + r3_4b + r3_4c + r3_5a + r3_5b
}

// Verifies all 15 Round-4 soundness regressions (R4-B1..R4-B6) fail closed.
check_r4_soundness_regressions() -> int {
  // R4-B1: unrelocated OP_LEA_RIP + jmp/call r11 & post-is_term continuation & [rbp-8] without rbp_set
  p1 = ct_code([
    inst_mem(OP_LEA_RIP, REG_R11, 0, 6), mk_inst(OP_JMP_REG, 0, REG_R11, 0, 0, 0, 0, 0),
    inst_rr(OP_XOR_RR, REG_RDI, REG_RDI), inst_mem(OP_LOAD_MEM, REG_RAX, REG_RDI, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  p2 = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    mk_inst(OP_PUSH_R, 0, REG_RBX, 0, 0, 0, 0, 0), inst_ri(OP_SUB_RI, REG_RSP, 8),
    inst_rr(OP_MOV_RR, REG_RBX, REG_RDI), inst_mem(OP_LEA_RIP, REG_R11, 0, 8),
    mk_inst(OP_CALL_REG, 0, REG_R11, 0, 0, 0, 0, 0), inst_rr(OP_XOR_RR, REG_RBX, REG_RBX),
    mk_inst(OP_PUSH_R, 0, REG_R12, 0, 0, 0, 0, 0), inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBX, 0),
    inst_ri(OP_ADD_RI, REG_RSP, 16), mk_inst(OP_POP_R, REG_RBX, 0, 0, 0, 0, 0, 0),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  p_post = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
    inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, -8), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  p_no_rbp = ct_code([
    inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8), inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  // R4-B2: MOP_FLAGS cmp/test rbp binary-search aliasing in @cryptosafe -> #ctViolation (4)
  p_cmp = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_rr(OP_CMP_RR, REG_RBP, REG_R11), mk_inst(OP_CMOVCC, REG_R10, REG_R11, 0, 0, CC_AE, 0, 0),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  p_tst = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_rr(OP_TEST_RR, REG_RBP, REG_R11), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  // R4-B3: Meets post-lock sub rsp / jmp-over-ret / negative sub rsp / non-CT mov rbp, rax -> #meetsViolation (3)
  p6a = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_zero(OP_NOP), inst_rr(OP_TEST_RR, REG_RDI, REG_RDI),
    mk_inst(OP_JCC_REL32, 0, 0, 0, 0, CC_E, 4, 0), inst_ri(OP_SUB_RI, REG_RSP, 8),
    inst_ri(OP_ADD_RI, REG_RSP, 8), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, false, 0, 0);
  p6c = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16), inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
    inst_ri(OP_SUB_RI, REG_RSP, -16), inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -8),
    inst_ri(OP_SUB_RI, REG_RSP, -8), inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  p_rbp_m = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_rr(OP_MOV_RR, REG_RBP, REG_RAX), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, false, 0, 0);
  // R4-B4: symmetric mem_node -> IR_CALL / IR_CALL_WORD+IR_WORD_HI -> #cryptoViolation
  p7a = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 1, block_start: [0], block_len: [6],
    ops: [IR_PARAM, IR_PARAM, IR_STORE_I64, IR_CALL, IR_SHL, IR_RET],
    types: [0, 0, 0, 0, 0, 0], a0: [0, 0, 1, 0, 1, 4], a1: [0, 0, 0, 0, 3, 0], a2: [0, 0, 0, 1, 0, 0],
    imm: [0, 1, 0, 0, 0, 0], secret: [1, 0, 0, 0, 0, 0], call_args: [1], phi_dsts: [], phi_srcs: [],
  );
  p7c = IrFunc(
    cryptosafe: true, host_features: TIER_V3_PLUS_MASK, num_blocks: 1, block_start: [0], block_len: [7],
    ops: [IR_PARAM, IR_PARAM, IR_STORE_I64, IR_CALL_WORD, IR_WORD_HI, IR_LOAD_I64, IR_RET],
    types: [0, 0, 0, 0, 0, 0, 0], a0: [0, 0, 1, 0, 3, 4, 5], a1: [0, 0, 0, 0, 0, 0, 0],
    a2: [0, 0, 0, 1, 0, 0, 0], imm: [0, 1, 0, 0, 0, 0, 0], secret: [1, 0, 0, 0, 0, 0, 0],
    call_args: [1], phi_dsts: [], phi_srcs: [],
  );
  r4_7a = match ir_validate(p7a) { #cryptoViolation -> 1, _ -> 0 };
  r4_7c = match ir_validate(p7c) { #cryptoViolation -> 1, _ -> 0 };
  // R4-B5: GPR op typed TY_F64 (XMM5 -> RBP alias) -> #invalidIr
  p8c = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 1, block_start: [0], block_len: [7],
    ops: [IR_PARAM, IR_PARAM, IR_PARAM, IR_PARAM, IR_PARAM, IR_CONST_I64, IR_RET],
    types: [TY_F64, TY_F64, TY_F64, TY_F64, TY_F64, TY_F64, TY_F64],
    a0: [0, 0, 0, 0, 0, 0, 5], a1: [0, 0, 0, 0, 0, 0, 0], a2: [0, 0, 0, 0, 0, 0, 0],
    imm: [0, 1, 2, 3, 4, 0, 0], secret: [0, 0, 0, 0, 0, 0, 0], call_args: [], phi_dsts: [], phi_srcs: [],
  );
  r4_8c = match ir_validate(p8c) { #invalidIr -> 1, _ -> 0 };
  // R4-B6: sibling-block non-dominated use + unreachable block -> #invalidIr
  p8a = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 3,
    block_start: [0, 2, 4], block_len: [2, 2, 2],
    ops: [IR_PARAM, IR_BR_IF, IR_CONST_I64, IR_RET, IR_ADD, IR_RET],
    types: [0, 0, 0, 0, 0, 0], a0: [0, 0, 0, 2, 0, 4], a1: [0, 1, 0, 0, 2, 0], a2: [0, 2, 0, 0, 0, 0],
    imm: [0, 0, 42, 0, 0, 0], secret: [0, 0, 0, 0, 0, 0], call_args: [], phi_dsts: [], phi_srcs: [],
  );
  p_unreach = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 2,
    block_start: [0, 2], block_len: [2, 2],
    ops: [IR_PARAM, IR_RET, IR_CONST_I64, IR_RET], types: [0, 0, 0, 0],
    a0: [0, 0, 0, 2], a1: [0, 0, 0, 0], a2: [0, 0, 0, 0], imm: [0, 0, 7, 0], secret: [0, 0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  r4_8a = match ir_validate(p8a) { #invalidIr -> 1, _ -> 0 };
  r4_un = match ir_validate(p_unreach) { #invalidIr -> 1, _ -> 0 };
  // R4-B6b: diamond CFG reading sibling block via phi_src -> #invalidIr
  p9 = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 4,
    block_start: [0, 2, 4, 6], block_len: [2, 2, 2, 2],
    ops: [IR_PARAM, IR_BR_IF, IR_CONST_I64, IR_JMP, IR_CONST_I64, IR_JMP, IR_BLOCK_PARAM, IR_RET],
    types: [0, 0, 0, 0, 0, 0, 0, 0], a0: [0, 0, 0, 3, 0, 3, 0, 6], a1: [0, 1, 0, 0, 0, 1, 0, 0],
    a2: [0, 2, 0, 1, 0, 1, 0, 0], imm: [0, 0, 11, 0, 22, 0, 0, 0], secret: [0, 0, 0, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [6, 6], phi_srcs: [2, 2],
  );
  r4_9 = match ir_validate(p9) { #invalidIr -> 1, _ -> 0 };
  (if p1 == 3 || p1 == 4 then 1 else 0) + (if p2 == 3 || p2 == 4 then 1 else 0)
    + (if p_post == 3 || p_post == 4 then 1 else 0) + (if p_no_rbp == 4 then 1 else 0)
    + (if p_cmp == 4 then 1 else 0) + (if p_tst == 4 then 1 else 0)
    + (if p6a == 3 then 1 else 0) + (if p6c == 3 then 1 else 0) + (if p_rbp_m == 3 then 1 else 0)
    + r4_7a + r4_7c + r4_8c + r4_8a + r4_un + r4_9
}

// Verifies ALL 16 Round-5 adversarial regressions (R5-B1..R5-B6, returns 16 on 100% pass).
check_r5_soundness_regressions() -> int {
  pr = [
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0),
    inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16),
  ];
  ep = [inst_ri(OP_ADD_RI, REG_RSP, 16), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)];
  p0 = [mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP)];
  // R5-B1: unrelocated intra-fn OP_CALL_REL32 in Meets (call +0) -> #meetsViolation (3)
  b1_call = ct_code(
    pr.concat([inst_zero(OP_NOP), mk_inst(OP_CALL_REL32, 0, 0, 0, 0, 0, 0, 0), inst_zero(OP_NOP)]).concat(ep),
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  // R5-B2a..d: RBP clobber / caller-RBP leak / forged pop rbp / fake rbp_set (Meets & CT)
  b2a_m = ct_code(p0.concat([inst_ri(OP_ADD_RI, REG_RSP, 8), inst_zero(OP_RET)]), [], TIER_V3_PLUS_MASK, false, 0, 0);
  b2a_c = ct_code(p0.concat([inst_ri(OP_ADD_RI, REG_RSP, 8), inst_zero(OP_RET)]), [], TIER_V3_PLUS_MASK, true, 128, 0);
  b2b_m = ct_code(p0.concat([mk_inst(OP_POP_R, REG_RAX, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)]), [], TIER_V3_PLUS_MASK, false, 0, 0);
  b2b_c = ct_code(p0.concat([mk_inst(OP_POP_R, REG_RAX, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)]), [], TIER_V3_PLUS_MASK, true, 128, 0);
  b2c_m = ct_code(
    [mk_inst(OP_PUSH_R, 0, REG_RDI, 0, 0, 0, 0, 0), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)],
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  b2d_c = ct_code(
    [inst_ri(OP_SUB_RI, REG_RSP, 8), inst_rr(OP_MOV_RR, REG_RBP, REG_RSP), mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0), inst_zero(OP_RET)],
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R5-B4: non-RPO acyclic 0->2->1->3, non-RPO loop, and irreducible 2-entry loop -> #invalidIr
  f_nonrpo = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 4,
    block_start: [0, 2, 4, 6], block_len: [2, 2, 2, 2],
    ops: [IR_PARAM, IR_JMP, IR_CONST_I64, IR_JMP, IR_ADD, IR_JMP, IR_ADD, IR_RET],
    types: [0, 0, 0, 0, 0, 0, 0, 0], a0: [0, 2, 0, 3, 0, 1, 4, 6],
    a1: [0, 0, 0, 0, 0, 0, 0, 0], a2: [0, 0, 0, 0, 0, 0, 0, 0],
    imm: [0, 0, 999, 0, 0, 0, 0, 0], secret: [0, 0, 0, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  f_irred = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 4,
    block_start: [0, 2, 4, 6], block_len: [2, 2, 2, 2],
    ops: [IR_PARAM, IR_BR_IF, IR_CONST_I64, IR_BR_IF, IR_CONST_I64, IR_JMP, IR_CONST_I64, IR_RET],
    types: [0, 0, 0, 0, 0, 0, 0, 0], a0: [0, 0, 0, 0, 0, 1, 0, 6],
    a1: [0, 1, 0, 2, 0, 0, 0, 0], a2: [0, 2, 0, 3, 0, 0, 0, 0],
    imm: [0, 0, 1, 0, 2, 0, 3, 0], secret: [0, 0, 0, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  r5_nr = match ir_validate(f_nonrpo) { #invalidIr -> 1, _ -> 0 };
  r5_ir = match ir_validate(f_irred) { #invalidIr -> 1, _ -> 0 };
  // R5-B5: [rsp+16] saved-RBP overwrite (CT & Meets), unaligned [rbp-4] zero-store, [rbp+0] & [rsp+16] read
  b5_rsp_c = ct_code(pr.concat([inst_ri(OP_MOV_RI32, REG_RAX, 1), inst_mem(OP_STORE_MEM, REG_RSP, REG_RAX, 16)]).concat(ep), [], TIER_V3_PLUS_MASK, true, 128, 0);
  b5_rsp_m = ct_code(pr.concat([inst_ri(OP_MOV_RI32, REG_RAX, 1), inst_mem(OP_STORE_MEM, REG_RSP, REG_RAX, 16)]).concat(ep), [], TIER_V3_PLUS_MASK, false, 0, 0);
  b5_unal = ct_code(pr.concat([inst_mem(OP_STORE_ZERO_MEM, REG_RBP, 0, -4)]).concat(ep), [], TIER_V3_PLUS_MASK, true, 128, 0);
  b5_ld_rbp = ct_code(pr.concat([inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, 0)]).concat(ep), [], TIER_V3_PLUS_MASK, true, 128, 0);
  b5_ld_rsp = ct_code(pr.concat([inst_mem(OP_LOAD_MEM, REG_RAX, REG_RSP, 16)]).concat(ep), [], TIER_V3_PLUS_MASK, true, 128, 0);
  // R5-B6: sub rsp, 16 -> setp al / cmove RSP-flags ASLR leak -> #ctViolation (4)
  b6_setp = ct_code(pr.concat([mk_inst(OP_SETCC, REG_RAX, 0, 0, 0, CC_P, 0, 0)]).concat(ep), [], TIER_V3_PLUS_MASK, true, 128, 0);
  b6_cmov = ct_code(pr.concat([mk_inst(OP_CMOVCC, REG_RAX, REG_R8, 0, 0, CC_E, 0, 0)]).concat(ep), [], TIER_V3_PLUS_MASK, true, 128, 0);
  (if b1_call == 3 then 1 else 0)
    + (if b2a_m == 3 then 1 else 0) + (if b2a_c == 3 || b2a_c == 4 then 1 else 0)
    + (if b2b_m == 3 then 1 else 0) + (if b2b_c == 3 || b2b_c == 4 then 1 else 0)
    + (if b2c_m == 3 then 1 else 0) + (if b2d_c == 3 || b2d_c == 4 then 1 else 0)
    + r5_nr + r5_ir
    + (if b5_rsp_c == 4 then 1 else 0) + (if b5_rsp_m == 3 then 1 else 0)
    + (if b5_unal == 4 then 1 else 0) + (if b5_ld_rbp == 4 then 1 else 0) + (if b5_ld_rsp == 4 then 1 else 0)
    + (if b6_setp == 4 then 1 else 0) + (if b6_cmov == 4 then 1 else 0)
}

// Verifies all 15 Round-6 soundness regressions (R6-B1..R6-B3 + red-zone loads) fail closed.
check_r6_soundness_regressions() -> int {
  p16 = [
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0),
    inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16),
  ];
  e16 = [
    inst_ri(OP_ADD_RI, REG_RSP, 16),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ];
  // R6-B1a..d: @cryptosafe OP_LOAD_SIB off RBP/RSP -> #ctViolation (4)
  r6_1a = ct_code(
    p16.concat([
      inst_ri(OP_MOV_RI32, REG_R10, 16),
      mk_inst(OP_LOAD_SIB, REG_RAX, REG_RBP, REG_R10, 1, 0, -16, 0),
    ]).concat(e16),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  r6_1b = ct_code(
    p16.concat([
      inst_ri(OP_MOV_RI32, REG_R10, 24),
      mk_inst(OP_LOAD_SIB, REG_RAX, REG_RBP, REG_R10, 1, 0, -16, 0),
    ]).concat(e16),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  r6_1c = ct_code(
    p16.concat([
      inst_ri(OP_MOV_RI32, REG_R10, 16),
      mk_inst(OP_LOAD_SIB, REG_RAX, REG_RSP, REG_R10, 1, 0, 0, 0),
    ]).concat(e16),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  r6_1d = ct_code([
    inst_ri(OP_MOV_RI32, REG_R10, 8),
    mk_inst(OP_LOAD_SIB, REG_RAX, REG_RSP, REG_R10, 1, 0, -8, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 128, 0);
  // R6-B1e/f: @cryptosafe red-zone loads below RSP ([rbp-24], [rsp-8]) -> #ctViolation (4)
  r6_1e = ct_code(
    p16.concat([inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, -24)]).concat(e16),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  r6_1f = ct_code(
    p16.concat([inst_mem(OP_LOAD_MEM, REG_RAX, REG_RSP, -8)]).concat(e16),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  // R6-B2a..d: @cryptosafe post-call flags_fp & uncleared entry RFLAGS -> #ctViolation (4)
  c_pre = enc_seq(p16);
  r6_2a = ct_code(
    p16.concat([
      mk_inst(OP_CALL_REL32, 0, 0, 0, 0, 0, 0, 0),
      mk_inst(OP_SETCC, REG_RAX, 0, 0, 0, CC_P, 0, 0),
    ]).concat(e16),
    [c_pre.len + 1], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  r6_2b = ct_code(
    p16.concat([
      mk_inst(OP_CALL_REG, 0, REG_R8, 0, 0, 0, 0, 0),
      mk_inst(OP_CMOVCC, REG_RAX, REG_R8, 0, 0, CC_P, 0, 0),
    ]).concat(e16),
    [], TIER_V3_PLUS_MASK, true, 128, 0,
  );
  r6_2c = ct_code([
    inst_ri(OP_MOV_RI32, REG_RAX, 0),
    mk_inst(OP_SETCC, REG_RAX, 0, 0, 0, CC_P, 0, 0),
    inst_mem(OP_LOAD_MEM, REG_RCX, REG_RAX, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 0, 0);
  r6_2d = ct_code([
    mk_inst(OP_CMOVCC, REG_RDI, REG_RSI, 0, 0, CC_E, 0, 0),
    inst_mem(OP_LOAD_MEM, REG_RAX, REG_RDI, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, true, 0, 0);
  // R6-B3a..e: Meets caller-frame store without rbp_set & RBP/RSP pointer escape -> #meetsViolation (3)
  r6_3a = ct_code([
    inst_ri(OP_SUB_RI, REG_RSP, 16),
    inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
    inst_ri(OP_ADD_RI, REG_RSP, 16),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, false, 0, 0);
  r6_3b = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0),
    inst_ri(OP_SUB_RI, REG_RSP, 16),
    inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
    inst_ri(OP_ADD_RI, REG_RSP, 16),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, false, 0, 0);
  r6_3c = ct_code(
    p16.concat([
      inst_mem(OP_LEA_MEM, REG_R10, REG_RBP, 8),
      inst_mem(OP_STORE_MEM, REG_R10, REG_RAX, 0),
    ]).concat(e16),
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  r6_3d = ct_code(
    p16.concat([
      inst_rr(OP_MOV_RR, REG_R10, REG_RSP),
      inst_mem(OP_STORE_MEM, REG_R10, REG_RAX, 24),
    ]).concat(e16),
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  r6_3e = ct_code([
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0),
    inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16),
    inst_ri(OP_ADD_RI, REG_RSP, 16),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_mem(OP_STORE_MEM, REG_RBP, REG_RDI, -8),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, false, 0, 0);
  (if r6_1a == 4 then 1 else 0) + (if r6_1b == 4 then 1 else 0) + (if r6_1c == 4 then 1 else 0)
    + (if r6_1d == 4 then 1 else 0) + (if r6_1e == 4 then 1 else 0) + (if r6_1f == 4 then 1 else 0)
    + (if r6_2a == 4 then 1 else 0) + (if r6_2b == 4 then 1 else 0) + (if r6_2c == 4 then 1 else 0)
    + (if r6_2d == 4 then 1 else 0) + (if r6_3a == 3 then 1 else 0) + (if r6_3b == 3 then 1 else 0)
    + (if r6_3c == 3 then 1 else 0) + (if r6_3d == 3 then 1 else 0) + (if r6_3e == 3 then 1 else 0)
}

// Verifies all 7 Round-7 Meets regressions (R7-B1 saved-RBP/ret-addr/red-zone loads & R7-B2 MOVSD_RIP).
check_r7_soundness_regressions() -> int {
  p16 = [
    mk_inst(OP_PUSH_R, 0, REG_RBP, 0, 0, 0, 0, 0),
    inst_rr(OP_MOV_RR, REG_RBP, REG_RSP),
    inst_ri(OP_SUB_RI, REG_RSP, 16),
  ];
  e16 = [
    inst_ri(OP_ADD_RI, REG_RSP, 16),
    mk_inst(OP_POP_R, REG_RBP, 0, 0, 0, 0, 0, 0),
    inst_zero(OP_RET),
  ];
  // R7-B1a/b/c: Meets saved-RBP load -> caller ret-addr hijack via [rbp+0], [rsp+16], or XMM movsd/movq
  r7_1a = ct_code(
    p16.concat([
      inst_mem(OP_LOAD_MEM, REG_R10, REG_RBP, 0),
      inst_mem(OP_STORE_MEM, REG_R10, REG_RDI, 8),
    ]).concat(e16),
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  r7_1b = ct_code(
    p16.concat([
      inst_mem(OP_LOAD_MEM, REG_R10, REG_RSP, 16),
      inst_mem(OP_STORE_MEM, REG_R10, REG_RDI, 8),
    ]).concat(e16),
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  r7_1c = ct_code(
    p16.concat([
      inst_mem(OP_MOVSD_LOAD, 0, REG_RBP, 0),
      inst_rr(OP_MOVQ_GPR_XMM, REG_R10, 0),
      inst_mem(OP_STORE_MEM, REG_R10, REG_RDI, 8),
    ]).concat(e16),
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  // R7-B1d/e: Meets red-zone loads below RSP ([rbp-24], [rsp-8]) -> #meetsViolation (3)
  r7_1d = ct_code(
    p16.concat([inst_mem(OP_LOAD_MEM, REG_RAX, REG_RBP, -24)]).concat(e16),
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  r7_1e = ct_code(
    p16.concat([inst_mem(OP_LOAD_MEM, REG_RAX, REG_RSP, -8)]).concat(e16),
    [], TIER_V3_PLUS_MASK, false, 0, 0,
  );
  // R7-B2a/b: unrelocated OP_MOVSD_RIP rejected (#meetsViolation=3); relocated OP_MOVSD_RIP accepted (0)
  r7_2a = ct_code([
    inst_mem(OP_MOVSD_RIP, 0, 0, 123456),
    inst_zero(OP_RET),
  ], [], TIER_V3_PLUS_MASK, false, 0, 0);
  m_pre = enc_seq([inst_mem(OP_MOVSD_RIP, 0, 0, 0)]);
  r7_2b = ct_code([
    inst_mem(OP_MOVSD_RIP, 0, 0, 0),
    inst_zero(OP_RET),
  ], [m_pre.len - 4], TIER_V3_PLUS_MASK, false, 0, 0);
  (if r7_1a == 3 then 1 else 0) + (if r7_1b == 3 then 1 else 0) + (if r7_1c == 3 then 1 else 0)
    + (if r7_1d == 3 then 1 else 0) + (if r7_1e == 3 then 1 else 0) + (if r7_2a == 3 then 1 else 0)
    + (if r7_2b == 0 then 1 else 0)
}

local unwrap_u(fn: IrFunc, mc: int, mclr: int) -> UnitImage = match compile_and_verify_fn(fn, mc, mclr, 13, 0, 0) {
  #invalidIr -> UnitImage(code: [], reloc_offs: [], reloc_kinds: [], reloc_syms: [], reloc_addends: [], callee_count: 0, spill_slots: 0, sub_rsp: 0, cryptosafe: false, host_features: 0),
  #cryptoViolation -> UnitImage(code: [], reloc_offs: [], reloc_kinds: [], reloc_syms: [], reloc_addends: [], callee_count: 0, spill_slots: 0, sub_rsp: 0, cryptosafe: false, host_features: 0),
  #decodeError -> UnitImage(code: [], reloc_offs: [], reloc_kinds: [], reloc_syms: [], reloc_addends: [], callee_count: 0, spill_slots: 0, sub_rsp: 0, cryptosafe: false, host_features: 0),
  #isaViolation -> UnitImage(code: [], reloc_offs: [], reloc_kinds: [], reloc_syms: [], reloc_addends: [], callee_count: 0, spill_slots: 0, sub_rsp: 0, cryptosafe: false, host_features: 0),
  #meetsViolation -> UnitImage(code: [], reloc_offs: [], reloc_kinds: [], reloc_syms: [], reloc_addends: [], callee_count: 0, spill_slots: 0, sub_rsp: 0, cryptosafe: false, host_features: 0),
  #ctViolation -> UnitImage(code: [], reloc_offs: [], reloc_kinds: [], reloc_syms: [], reloc_addends: [], callee_count: 0, spill_slots: 0, sub_rsp: 0, cryptosafe: false, host_features: 0),
  c -> c.unit,
};

// Emits ELF64 containing do-while IR_BR_IF loop, reg+spill 2-cycle swaps, and CC_NP fcmp.
emit_cr1_hw_elf() -> [int] {
  dowhile = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 3,
    block_start: [0, 5, 19], block_len: [5, 14, 2],
    ops: [
      IR_PARAM, IR_PARAM, IR_CONST_I64, IR_CONST_I64, IR_JMP,
      IR_LOAD_I64, IR_LOAD_I64, IR_ADD, IR_STORE_I64, IR_SUB, IR_STORE_I64,
      IR_ADD, IR_ADD, IR_ADD, IR_ADD, IR_ADD, IR_ADD, IR_CMP, IR_BR_IF,
      IR_LOAD_I64, IR_RET,
    ],
    types: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    a0: [0, 0, 0, 0, 1, 1, 1, 6, 1, 5, 1, 9, 11, 12, 13, 14, 15, 9, 17, 1, 19],
    a1: [0, 0, 0, 0, 0, 0, 0, 0, 7, 2, 9, 2, 2, 2, 2, 2, 2, 3, 1, 0, 0],
    a2: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, CC_G, 2, 0, 0],
    imm: [0, 1, 1, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0],
    secret: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [],
  );
  swap_cyc = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 4,
    block_start: [0, 6, 11, 13], block_len: [6, 5, 2, 2],
    ops: [
      IR_PARAM, IR_PARAM, IR_PARAM, IR_CONST_I64, IR_CONST_I64, IR_JMP,
      IR_BLOCK_PARAM, IR_BLOCK_PARAM, IR_BLOCK_PARAM, IR_CMP, IR_BR_IF,
      IR_SUB, IR_JMP, IR_SUB, IR_RET,
    ],
    types: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    a0: [0, 0, 0, 0, 0, 1, 0, 0, 0, 8, 9, 8, 1, 6, 13],
    a1: [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 4, 3, 7, 0],
    a2: [0, 0, 0, 0, 0, 3, 0, 0, 0, CC_G, 3, 0, 3, 0, 0],
    imm: [0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    secret: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [6, 7, 8, 6, 7, 8], phi_srcs: [0, 1, 2, 7, 6, 11],
  );
  fcmp_np = IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 1,
    block_start: [0], block_len: [4],
    ops: [IR_PARAM, IR_PARAM, IR_FCMP, IR_RET],
    types: [TY_F64, TY_F64, TY_I64, TY_I64],
    a0: [0, 0, 0, 2], a1: [0, 0, 1, 0], a2: [0, 0, CC_NP, 0], imm: [0, 1, 0, 0],
    secret: [0, 0, 0, 0], call_args: [], phi_dsts: [], phi_srcs: [],
  );
  u0 = unwrap_u(dowhile, 0, 2);
  u1 = unwrap_u(swap_cyc, 5, 4);
  u2 = unwrap_u(swap_cyc, 0, 0);
  u3 = unwrap_u(fcmp_np, 5, 4);
  comp = compose_units([u0, u1, u2, u3]);
  inp = Elf64Input(
    code: comp.code, rodata: [], fn_offs: comp.fn_offs, fn_lens: comp.fn_lens,
    fn_names: ["zed_dowhile_keep", "zed_swap_cycle_reg", "zed_swap_cycle_spill", "zed_fcmp_ordered"],
    ext_names: [], ro_sym_names: [], ro_sym_offs: [], ro_sym_lens: [],
    reloc_offs: comp.reloc_offs, reloc_kinds: comp.reloc_kinds,
    reloc_syms: comp.reloc_syms, reloc_addends: comp.reloc_addends,
  );
  elf64_emit_object(inp) else #elfError -> []
}

main() -> int = check_ct_probes() * 100 + check_ir_and_enc_regressions();
"#;
    let (_tmp_ws, entry) = stage_with_driver("cr1_regressions", driver)?;
    let (_linked, unit) = link_and_compile_dot("cr1_regressions", &entry)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "check_ct_probes", &[])?,
        13,
        "all 9 CT probes + tail-wipe + shift-cnt + C1-14 popcnt/lzcnt/tzcnt + call-taint must pass"
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "check_ir_and_enc_regressions", &[])?,
        8,
        "all 8 IR/encoder/decoder CR1 regressions must fail closed"
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "check_r2_ct_and_ir_regressions", &[])?,
        15,
        "all 15 CR2 memory/spill/shift/call/IR-mem/fwd-phi adversarial regressions must fail closed"
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "check_r3_soundness_regressions", &[])?,
        16,
        "all 16 CR3 frame-lock/stack-alias/RSP-meets/IR-call-mem/block-param regressions must fail closed"
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "check_r4_soundness_regressions", &[])?,
        15,
        "all 15 CR4 LEA-RIP/post-term/MOP_FLAGS-cmp/CFG-RSP/mem->call/type-class/SSA-dom probes must fail closed"
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "check_r5_soundness_regressions", &[])?,
        16,
        "all 16 CR5 intra-call/RBP-integrity/non-RPO/frame-store-load/RSP-RFLAGS probes must fail closed"
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "check_r6_soundness_regressions", &[])?,
        15,
        "all 15 CR6 SIB-load/red-zone/post-call+entry-RFLAGS/Meets-frame+escape probes must fail closed"
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "check_r7_soundness_regressions", &[])?,
        7,
        "all 7 CR7 Meets saved-RBP/ret-addr/red-zone loads & OP_MOVSD_RIP reloc probes must pass"
    );

    let elf_bytes = call_jit_bytes(&jit, &unit, &mut ctx, "emit_cr1_hw_elf", &[])?;
    assert!(elf_bytes.len() > 256 && &elf_bytes[0..4] == b"\x7fELF");
    let tmp = TempDirGuard::new("cr1_hw")?;
    let obj_path = tmp.path().join("cr1_hw.o");
    let c_path = tmp.path().join("cr1_harness.c");
    fs::write(&obj_path, &elf_bytes)?;
    fs::write(&c_path, CR1_HW_HARNESS)?;
    for (tag, extra) in [("gnu_ld", &[][..]), ("lld", &["-fuse-ld=lld"][..])] {
        let exe_path = tmp.path().join(format!("run_cr1_hw_{tag}"));
        let cc = Command::new("/usr/bin/cc")
            .args(["-O2", "-no-pie"])
            .args(extra)
            .arg(&c_path)
            .arg(&obj_path)
            .args(["-lm", "-o"])
            .arg(&exe_path)
            .output()?;
        assert!(
            cc.status.success(),
            "cc ({tag}) failed: {}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = Command::new(&exe_path).output()?;
        assert!(
            run.status.success(),
            "CR1 hw run ({tag}) failed: {:?}",
            run.status
        );
        assert_eq!(
            String::from_utf8(run.stdout)?.trim(),
            "PURE_ZED_X64_CR1_HW_OK"
        );
        eprintln!("[x64_full] CR1 live x86-64 hw regression via {tag}: PURE_ZED_X64_CR1_HW_OK!");
    }
    Ok(())
}
