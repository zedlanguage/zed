//! End-to-end verification of the Pure-Zed x86-64 and ARM64 native backends
//! (`R9-02c/pure-zed-be`, `design/05-04 §§2.2, 3, 6`):
//!
//! 1. All four `.zed` backend modules (`zed/backend/native_x64.zed`,
//!    `zed/backend/x64/elf64.zed`, `zed/backend/native_arm64.zed`,
//!    `zed/backend/arm64/macho64.zed`) parse with zero errors, format idempotently,
//!    pass `zed-check` under `CheckConfig::UNIFORM_BLOCKS`, and pass 4-way
//!    differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//!    AOT ELF < 1 MB`, zero compiler symbols, zero host rpaths, `live_objects() == 0`).
//! 2. Composed `native_x64.zed + x64/elf64.zed` emits real multi-function binary
//!    ELF64 `.o` bytes (`EM_X86_64 = 62`) verified independently via
//!    `object::File::parse`, `inspect_elf64`, `/usr/bin/readelf`, `/usr/bin/objdump`
//!    (including `@cryptosafe` branchless `cmovne` + `Wipe` and zero conditional jumps
//!    or `idiv`), AND live native hardware execution via `/usr/bin/cc`.
//! 3. Composed `native_arm64.zed + arm64/macho64.zed` emits real multi-function binary
//!    Mach-O 64-bit `.o` bytes (`0xFEEDFACF`, `CPU_TYPE_ARM64`, `LC_SEGMENT_64`,
//!    `__TEXT,__text`, `ARM64_RELOC_BRANCH26`, `LC_SYMTAB`) verified via
//!    `object::File::parse`, header/relocation checks, and exact 4-byte ARMv8-A
//!    instruction-word decoding (`STP`/`LDP`, `MSR DIT`, `CSEL`, `EOR` wipe, `BL`, `RET`).
//! 4. Single-function `UnitImage` hot-patching (`x64_patch_rel32`, `arm64_patch_bl26`)
//!    and fail-closed IR/`@cryptosafe`/frame validation are explicitly verified.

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
    emit_module_object, inspect_elf_summary, link_executable, list_elf_symbols,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_pure_be_{tag_name}_{}_{}",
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

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    const { assert!(CheckConfig::DOT_ASSIGN.dot_assign) };
    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "[{name}] parse errors: {:?}",
        parsed.errors
    );
    let fmt1 = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)?;
    let fmt2 =
        format_source_canonical_with_mode(FileId(1), &fmt1.formatted, SyntaxMode::DotAssign)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{name}] formatter not idempotent"
    );

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] zed-check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn verify_four_way_and_elf_audit(tag_name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked_default(&format!("{tag_name}.zed"), src)?;
    let rep = verify_differential_with_mode(
        tag_name,
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1, "[{tag_name}] duplicated check");
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "[{tag_name}] kernel vs pre-PE mismatch"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "[{tag_name}] pre-PE vs post-PE mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "[{tag_name}] post-PE vs AOT mismatch"
    );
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
                "[{tag_name}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag_name}] AOT run failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.aot_canonical);
    Ok(rep.aot_canonical)
}

fn compile_unit_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let cfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(&elab.module, &elab.rc_plan, cfg)?)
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
        .ok_or_else(|| format!("symbol `{fn_name}` not interned"))?;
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
        .ok_or_else(|| format!("symbol `{fn_name}` not interned"))?;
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
            other => {
                return Err(format!("unexpected sequence tag {other:?} from `{fn_name}`").into());
            }
        };
        let mut buf = Vec::with_capacity(items.len());
        for item in items {
            let v = item
                .as_word()
                .as_int()
                .ok_or("non-int element in byte vector")?;
            let byte = u8::try_from(v)
                .map_err(|_| format!("byte out of range 0..=255 in `{fn_name}`: {v}"))?;
            buf.push(byte);
        }
        buf
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after `{fn_name}`");
    Ok(bytes)
}

fn read_le_u32(bytes: &[u8], off: usize) -> Result<u32, Box<dyn Error>> {
    let slice: [u8; 4] = bytes
        .get(off..off + 4)
        .ok_or("unexpected EOF reading u32")?
        .try_into()?;
    Ok(u32::from_le_bytes(slice))
}

fn read_le_u64(bytes: &[u8], off: usize) -> Result<u64, Box<dyn Error>> {
    let slice: [u8; 8] = bytes
        .get(off..off + 8)
        .ok_or("unexpected EOF reading u64")?
        .try_into()?;
    Ok(u64::from_le_bytes(slice))
}

#[test]
fn all_four_pure_zed_backend_modules_pass_uniform_blocks_and_four_way_parity() -> TestRes {
    let common = read_zed_file("zed/backend/lowzir_common.zed")?;
    let common_fmt = format_source_canonical_with_mode(FileId(0), &common, SyntaxMode::DotAssign)?;
    assert!(
        !common_fmt.changed,
        "lowzir_common.zed: CanonFmt(DotAssign) drift"
    );
    for (tag_name, rel, min_result) in [
        ("r9_native_x64", "zed/backend/native_x64.zed", 40_000i64),
        ("r9_x64_elf64", "zed/backend/x64/elf64.zed", 10_000i64),
        ("r9_native_arm64", "zed/backend/native_arm64.zed", 40_000i64),
        (
            "r9_arm64_macho64",
            "zed/backend/arm64/macho64.zed",
            10_000i64,
        ),
    ] {
        let raw = read_zed_file(rel)?;
        let raw_fmt = format_source_canonical_with_mode(FileId(0), &raw, SyntaxMode::DotAssign)?;
        assert!(!raw_fmt.changed, "{rel}: CanonFmt(DotAssign) drift");
        let src = if rel.ends_with("native_x64.zed") || rel.ends_with("native_arm64.zed") {
            format!("{common}\n\n{raw}")
        } else {
            raw
        };
        let canon = verify_four_way_and_elf_audit(tag_name, &src)?;
        let n: i64 = canon
            .strip_prefix("int:")
            .ok_or_else(|| format!("[{tag_name}] non-int result {canon}"))?
            .parse()?;
        assert!(
            n >= min_result,
            "[{tag_name}] self-check result {n} < {min_result}"
        );
    }
    Ok(())
}

#[test]
fn x64_pure_zed_backend_emits_real_elf64_and_executes_on_hardware() -> TestRes {
    let common_src = read_zed_file("zed/backend/lowzir_common.zed")?;
    let x64_src = read_zed_file("zed/backend/native_x64.zed")?;
    let elf_src = read_zed_file("zed/backend/x64/elf64.zed")?;
    let driver = r#"
local append_vec(dst: Vec(int), src: Vec(int)) -> Vec(int) =
    loop i {
        while i < src.len;
        initial .out = dst;
        out' = out.push(x64_get(src, i, 0));
    }.out;

local build_fn0() -> X64UnitImage =
    x64_compile_fn(
        [1, 1, 2, 0, 4, 3, 10],
        [0, 0, 0, 0, 2, 4, 5],
        [0, 0, 1, 0, 3, 1, 0],
        [0, 1, 0, 3, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
        false,
        5,
    );

local build_fn1_spill() -> X64UnitImage =
    x64_compile_fn(
        [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 10],
        [0, 0, 0, 0, 0, 0, 0, 6, 7, 8, 9, 10],
        [0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 0],
        [0, 1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        false,
        2,
    );

local build_fn2_crypto() -> X64UnitImage =
    x64_compile_fn(
        [1, 1, 1, 7, 8, 8, 8, 10],
        [0, 0, 0, 0, 0, 1, 2, 3],
        [0, 0, 0, 1, 0, 0, 0, 0],
        [0, 1, 2, 2, 0, 0, 0, 0],
        [1, 1, 1, 1, 0, 0, 0, 0],
        true,
        5,
    );

local build_fn3_call() -> X64UnitImage =
    x64_compile_fn(
        [1, 9, 10],
        [0, 0, 1],
        [0, 0, 0],
        [0, 0, 0],
        [0, 0, 0],
        false,
        5,
    );

emit_four_fn_elf64() -> Vec(int) {
    im0 = build_fn0();
    im1 = build_fn1_spill();
    im2 = build_fn2_crypto();
    im3 = build_fn3_call();
    off0 = 0;
    off1 = im0.code.len;
    off2 = off1 + im1.code.len;
    off3 = off2 + im2.code.len;
    c1 = append_vec(im0.code, im1.code);
    c2 = append_vec(c1, im2.code);
    all_code = append_vec(c2, im3.code);
    r0 = off3 + x64_get(im3.reloc_offs, 0, 0);
    x64_emit_elf64(
        all_code,
        [off0, off1, off2, off3],
        [im0.code.len, im1.code.len, im2.code.len, im3.code.len],
        [r0],
        true,
    )
}

verify_x64_unit_hot_patch() -> int {
    im3 = build_fn3_call();
    roff = x64_get(im3.reloc_offs, 0, -1);
    patched = x64_patch_rel32(im3.code, roff, 96, -4);
    b0 = x64_get(patched, roff, 0);
    b1 = x64_get(patched, roff + 1, 0);
    b2 = x64_get(patched, roff + 2, 0);
    b3 = x64_get(patched, roff + 3, 0);
    disp = b0 + b1 * 256 + b2 * 65536 + b3 * 16777216;
    if roff > 0 && disp == (96 - roff - 4) { 1 } else { 0 }
}

verify_x64_stats() -> int {
    im1 = build_fn1_spill();
    im2 = build_fn2_crypto();
    ok_spill = if im1.status == 0 && im1.callee_count == 2 && im1.spill_slots >= 4 && ((im1.callee_count * 8 + im1.sub_rsp) mod 16) == 0 { 1 } else { 0 };
    ok_crypto = if im2.status == 0 && im2.cmov_count == 1 && im2.wipe_count == 3 && im2.branch_count == 0 { 1 } else { 0 };
    ok_spill * 10 + ok_crypto
}

verify_x64_fail_closed() -> int {
    bad_op = x64_compile_fn([99, 10], [0, 0], [0, 0], [0, 0], [0, 0], false, 5);
    bad_oob = x64_compile_fn([1, 2, 10], [0, 99, 1], [0, 0, 0], [0, 0, 0], [0, 0, 0], false, 5);
    bad_div = x64_compile_fn([1, 1, 5, 8, 10], [0, 0, 0, 0, 2], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 1, 1, 0, 0], true, 5);
    bad_br = x64_compile_fn([1, 15, 8, 10], [0, 0, 0, 0], [0, 0, 0, 0], [0, 4, 0, 0], [1, 0, 0, 0], true, 5);
    bad_nowipe = x64_compile_fn([1, 1, 1, 7, 10], [0, 0, 0, 0, 3], [0, 0, 0, 1, 0], [0, 1, 2, 2, 0], [1, 1, 1, 1, 0], true, 5);
    // Derived secret taint -> BranchIf rejected even when derived op had is_secret=0; dummy Wipe on public op rejected
    bad_taint = x64_compile_fn([1, 0, 2, 15, 8, 10], [0, 0, 0, 2, 0, 2], [0, 0, 1, 0, 0, 0], [0, 1, 0, 4, 0, 0], [1, 0, 0, 0, 0, 0], true, 5);
    bad_dummy_wipe = x64_compile_fn([1, 0, 8, 10], [0, 0, 1, 0], [0, 0, 0, 0], [0, 7, 0, 0], [1, 0, 0, 0], true, 5);
    // Non-value op (BranchIf) referenced as operand, Param after non-Param, Const > i64::MAX, BranchIf > i32::MAX
    bad_nonval = x64_compile_fn([1, 15, 2, 10], [0, 0, 1, 2], [0, 0, 0, 0], [0, 4, 0, 0], [0, 0, 0, 0], false, 5);
    bad_param_pos = x64_compile_fn([0, 1, 10], [0, 0, 1], [0, 0, 0], [5, 0, 0], [0, 0, 0], false, 5);
    bad_const = x64_compile_fn([0, 10], [0, 0], [0, 0], [9223372036854775808, 0], [0, 0], false, 5);
    bad_br_ovf = x64_compile_fn([1, 15, 10], [0, 0, 0], [0, 0, 0], [0, 3000000000, 0], [0, 0, 0], false, 5);
    // Patch overflow & ELF64 fail-closed checks (dangling reloc with has_ext=false, OOB byte)
    bad_patch = x64_patch_rel32([232, 0, 0, 0, 0, 195], 1, 3000000000, -4);
    bad_elf_rel = x64_emit_elf64([232, 0, 0, 0, 0, 195], [0], [6], [1], false);
    bad_elf_byte = x64_emit_elf64([256, 195], [0], [2], [], false);
    (if bad_op.status == -1 { 1 } else { 0 })
        + (if bad_oob.status == -1 { 1 } else { 0 })
        + (if bad_div.status == -1 { 1 } else { 0 })
        + (if bad_br.status == -1 { 1 } else { 0 })
        + (if bad_nowipe.status == -1 { 1 } else { 0 })
        + (if bad_taint.status == -1 { 1 } else { 0 })
        + (if bad_dummy_wipe.status == -1 { 1 } else { 0 })
        + (if bad_nonval.status == -1 { 1 } else { 0 })
        + (if bad_param_pos.status == -1 { 1 } else { 0 })
        + (if bad_const.status == -1 { 1 } else { 0 })
        + (if bad_br_ovf.status == -1 { 1 } else { 0 })
        + (if bad_patch.len == 0 { 1 } else { 0 })
        + (if bad_elf_rel.len == 0 { 1 } else { 0 })
        + (if bad_elf_byte.len == 0 { 1 } else { 0 })
}

main() -> int = verify_x64_stats() * 100 + verify_x64_unit_hot_patch() * 10 + verify_x64_fail_closed();
"#;
    let combined = format!(
        "{}\n\n{}\n\n{}\n\n{}",
        common_src,
        strip_main(&x64_src),
        strip_main(&elf_src),
        driver
    );
    let unit = compile_checked_default("r9_x64_combined.zed", &combined)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "verify_x64_stats", &[])?,
        11
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "verify_x64_unit_hot_patch", &[])?,
        1
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "verify_x64_fail_closed", &[])?,
        14
    );

    let elf_bytes = call_jit_bytes(&jit, &unit, &mut ctx, "emit_four_fn_elf64", &[])?;
    assert!(elf_bytes.len() > 256);
    assert_eq!(&elf_bytes[0..4], b"\x7fELF");
    assert_eq!(elf_bytes[4], 2, "expected ELFCLASS64");
    assert_eq!(elf_bytes[18], 62, "expected EM_X86_64");

    // 1. Verify via Rust `object::File::parse` (`zed_codegen`).
    let summary = inspect_elf_summary(&elf_bytes)?;
    assert!(
        summary.text_bytes >= 120,
        "unexpectedly small .text: {}",
        summary.text_bytes
    );
    assert!(summary.symbol_count >= 5);
    let syms = list_elf_symbols(&elf_bytes)?;
    for required in ["zed_fn0", "zed_fn1", "zed_fn2", "zed_fn3", "zed_ext0"] {
        assert!(
            syms.iter().any(|s| s == required),
            "missing ELF64 symbol `{required}` in {syms:?}"
        );
    }
    for s in &syms {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !s.to_ascii_lowercase().contains(bad),
                "unexpected compiler symbol `{s}` in pure-Zed ELF64"
            );
        }
    }

    // 2. Verify via `zed_driver::inspect_elf64`.
    let elf_info = inspect_elf64(&elf_bytes)?;
    for def in ["zed_fn0", "zed_fn1", "zed_fn2", "zed_fn3"] {
        assert!(
            elf_info.defined.iter().any(|s| s.name == def),
            "missing defined symbol `{def}`"
        );
    }
    assert!(
        elf_info.undefined.iter().any(|u| u == "zed_ext0"),
        "missing undefined external symbol `zed_ext0`"
    );

    // 3. Verify via system `/usr/bin/readelf` and `/usr/bin/objdump`.
    let tmp = TempDirGuard::new("x64_elf64")?;
    let obj_path = tmp.path().join("pure_zed_x64.o");
    fs::write(&obj_path, &elf_bytes)?;

    let readelf = Command::new("/usr/bin/readelf")
        .args(["-h", "-S", "-s", "-r"])
        .arg(&obj_path)
        .output()?;
    assert!(readelf.status.success(), "readelf failed: {readelf:?}");
    let readelf_txt = String::from_utf8(readelf.stdout)?;
    for needle in [
        "ELF64",
        "Advanced Micro Devices X86-64",
        "REL",
        ".text",
        ".rela.text",
        "R_X86_64_PLT32",
        "zed_fn0",
        "zed_fn1",
        "zed_fn2",
        "zed_fn3",
        "zed_ext0",
    ] {
        assert!(
            readelf_txt.contains(needle),
            "readelf output missing `{needle}`:\n{readelf_txt}"
        );
    }

    let objdump = Command::new("/usr/bin/objdump")
        .args(["-d", "-r", "-M", "intel"])
        .arg(&obj_path)
        .output()?;
    assert!(objdump.status.success(), "objdump failed: {objdump:?}");
    let disasm = String::from_utf8(objdump.stdout)?;
    for needle in [
        "push   rbp",
        "mov    rbp,rsp",
        "imul",
        "cmovne",
        "xor",
        "call",
        "ret",
    ] {
        assert!(
            disasm.contains(needle),
            "objdump missing `{needle}`:\n{disasm}"
        );
    }

    // Isolate `@cryptosafe` function `zed_fn2` disassembly: must have `cmovne` + `xor`, ZERO branches/div!
    let fn2_start = disasm
        .find("<zed_fn2>:")
        .ok_or("missing <zed_fn2>: in objdump output")?;
    let fn2_rest = &disasm[fn2_start..];
    let fn2_end = fn2_rest.find("<zed_fn3>:").unwrap_or(fn2_rest.len());
    let fn2_asm = &fn2_rest[..fn2_end];
    assert!(
        fn2_asm.contains("cmovne"),
        "zed_fn2 missing cmovne:\n{fn2_asm}"
    );
    assert!(
        fn2_asm.contains("xor"),
        "zed_fn2 missing Wipe xor:\n{fn2_asm}"
    );
    for forbidden in [
        "\tje ", "\tjne ", "\tjz ", "\tjnz ", "\tjg ", "\tjl ", "\tidiv ", "\tdiv ",
    ] {
        assert!(
            !fn2_asm.contains(forbidden),
            "@cryptosafe zed_fn2 emitted forbidden instruction `{forbidden}`:\n{fn2_asm}"
        );
    }

    // 4. Link pure-Zed-emitted `.o` with a C harness and execute natively on x86-64 hardware!
    let c_path = tmp.path().join("harness.c");
    let exe_path = tmp.path().join("run_pure_x64");
    fs::write(
        &c_path,
        r#"#include <stdint.h>
#include <stdio.h>
extern int64_t zed_fn0(int64_t a, int64_t b);
extern int64_t zed_fn1(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f);
extern int64_t zed_fn2(int64_t cond, int64_t t, int64_t f);
extern int64_t zed_fn3(int64_t x);
int64_t zed_ext0(int64_t x) { return x * 5 + 1; }
int main(void) {
    if (zed_fn0(10, 4) != 38) return 1;
    if (zed_fn0(-7, 5) != -11) return 2;
    if (zed_fn1(1, 2, 3, 4, 5, 6) != 21) return 3;
    if (zed_fn1(100, -20, 30, -40, 50, -60) != 60) return 4;
    if (zed_fn2(1, 77, 99) != 77) return 5;
    if (zed_fn2(0, 77, 99) != 99) return 6;
    if (zed_fn3(12) != 61) return 7;
    if (zed_fn3(-3) != -14) return 8;
    puts("PURE_ZED_X64_HW_OK");
    return 0;
}
"#,
    )?;
    let cc = Command::new("/usr/bin/cc")
        .args(["-O2", "-no-pie"])
        .arg(&c_path)
        .arg(&obj_path)
        .arg("-o")
        .arg(&exe_path)
        .output()?;
    assert!(
        cc.status.success(),
        "cc link of pure-Zed ELF64 .o failed: stderr={}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&exe_path).output()?;
    assert!(
        run.status.success(),
        "hardware execution of pure-Zed x86-64 code failed: status={:?}",
        run.status
    );
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "PURE_ZED_X64_HW_OK");
    Ok(())
}

#[test]
fn arm64_pure_zed_backend_emits_real_macho64_and_verifies_instructions() -> TestRes {
    let common_src = read_zed_file("zed/backend/lowzir_common.zed")?;
    let arm_src = read_zed_file("zed/backend/native_arm64.zed")?;
    let mo_src = read_zed_file("zed/backend/arm64/macho64.zed")?;
    let driver = r#"
local a64_append(dst: Vec(int), src: Vec(int)) -> Vec(int) =
    loop i {
        while i < src.len;
        initial .out = dst;
        out' = out.push(a64_get(src, i, 0));
    }.out;

local a64_build_fn0() -> Arm64UnitImage =
    arm64_compile_fn(
        [1, 1, 2, 0, 4, 3, 10],
        [0, 0, 0, 0, 2, 4, 5],
        [0, 0, 1, 0, 3, 1, 0],
        [0, 1, 0, 3, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
        false,
        8,
    );

local a64_build_fn1_spill() -> Arm64UnitImage =
    arm64_compile_fn(
        [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 10],
        [0, 0, 0, 0, 0, 0, 0, 6, 7, 8, 9, 10],
        [0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 0],
        [0, 1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        false,
        2,
    );

local a64_build_fn2_crypto() -> Arm64UnitImage =
    arm64_compile_fn(
        [1, 1, 1, 7, 8, 8, 8, 10],
        [0, 0, 0, 0, 0, 1, 2, 3],
        [0, 0, 0, 1, 0, 0, 0, 0],
        [0, 1, 2, 2, 0, 0, 0, 0],
        [1, 1, 1, 1, 0, 0, 0, 0],
        true,
        8,
    );

local a64_build_fn3_call() -> Arm64UnitImage =
    arm64_compile_fn(
        [1, 9, 10],
        [0, 0, 1],
        [0, 0, 0],
        [0, 0, 0],
        [0, 0, 0],
        false,
        8,
    );

emit_four_fn_macho64() -> Vec(int) {
    im0 = a64_build_fn0();
    im1 = a64_build_fn1_spill();
    im2 = a64_build_fn2_crypto();
    im3 = a64_build_fn3_call();
    off0 = 0;
    off1 = im0.code.len;
    off2 = off1 + im1.code.len;
    off3 = off2 + im2.code.len;
    all_code = a64_append(a64_append(a64_append(im0.code, im1.code), im2.code), im3.code);
    r0 = off3 + a64_get(im3.reloc_offs, 0, 0);
    arm64_emit_macho64(all_code, [off0, off1, off2, off3], [r0], true)
}

emit_arm64_crypto_code() -> Vec(int) = a64_build_fn2_crypto().code;

verify_arm64_hot_patch() -> int {
    im3 = a64_build_fn3_call();
    roff = a64_get(im3.reloc_offs, 0, -1);
    patched = arm64_patch_bl26(im3.code, roff, roff + 64);
    b0 = a64_get(patched, roff, 0);
    b1 = a64_get(patched, roff + 1, 0);
    b2 = a64_get(patched, roff + 2, 0);
    b3 = a64_get(patched, roff + 3, 0);
    word = b0 + b1 * 256 + b2 * 65536 + b3 * 16777216;
    if roff >= 0 && (roff mod 4) == 0 && word == (2483027968 + 16) { 1 } else { 0 }
}

verify_arm64_stats() -> int {
    im1 = a64_build_fn1_spill();
    im2 = a64_build_fn2_crypto();
    ok_spill = if im1.status == 0 && im1.callee_count == 2 && im1.spill_slots >= 4 && (im1.frame_bytes mod 16) == 0 { 1 } else { 0 };
    ok_crypto = if im2.status == 0 && im2.csel_count == 1 && im2.wipe_count == 3 && im2.dit_count == 2 && im2.branch_count == 0 { 1 } else { 0 };
    ok_spill * 10 + ok_crypto
}

verify_arm64_fail_closed() -> int {
    bad_op = arm64_compile_fn([99, 10], [0, 0], [0, 0], [0, 0], [0, 0], false, 8);
    bad_oob = arm64_compile_fn([1, 2, 10], [0, 99, 1], [0, 0, 0], [0, 0, 0], [0, 0, 0], false, 8);
    bad_div = arm64_compile_fn([1, 1, 5, 8, 10], [0, 0, 0, 0, 2], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 1, 1, 0, 0], true, 8);
    bad_br = arm64_compile_fn([1, 15, 8, 10], [0, 0, 0, 0], [0, 0, 0, 0], [0, 4, 0, 0], [1, 0, 0, 0], true, 8);
    bad_nowipe = arm64_compile_fn([1, 1, 1, 7, 10], [0, 0, 0, 0, 3], [0, 0, 0, 1, 0], [0, 1, 2, 2, 0], [1, 1, 1, 1, 0], true, 8);
    bad_taint = arm64_compile_fn([1, 0, 2, 15, 8, 10], [0, 0, 0, 2, 0, 2], [0, 0, 1, 0, 0, 0], [0, 1, 0, 4, 0, 0], [1, 0, 0, 0, 0, 0], true, 8);
    bad_dummy_wipe = arm64_compile_fn([1, 0, 8, 10], [0, 0, 1, 0], [0, 0, 0, 0], [0, 7, 0, 0], [1, 0, 0, 0], true, 8);
    bad_nonval = arm64_compile_fn([1, 15, 2, 10], [0, 0, 1, 2], [0, 0, 0, 0], [0, 4, 0, 0], [0, 0, 0, 0], false, 8);
    bad_param_pos = arm64_compile_fn([0, 1, 10], [0, 0, 1], [0, 0, 0], [5, 0, 0], [0, 0, 0], false, 8);
    bad_const = arm64_compile_fn([0, 10], [0, 0], [0, 0], [9223372036854775808, 0], [0, 0], false, 8);
    bad_br_ovf = arm64_compile_fn([1, 15, 10], [0, 0, 0], [0, 0, 0], [0, 300000, 0], [0, 0, 0], false, 8);
    big = loop i {
        while i < 128;
        initial .ops: Vec(int) = [];
        initial .a0: Vec(int) = [];
        initial .a1: Vec(int) = [];
        initial .imm: Vec(int) = [];
        initial .sec: Vec(int) = [];
        if i < 64 {
            ops' = ops.push(0); a0' = a0.push(0); a1' = a1.push(0); imm' = imm.push(i); sec' = sec.push(0);
        } else if i == 64 {
            ops' = ops.push(2); a0' = a0.push(0); a1' = a1.push(1); imm' = imm.push(0); sec' = sec.push(0);
        } else if i < 127 {
            ops' = ops.push(2); a0' = a0.push(i - 1); a1' = a1.push(i - 63); imm' = imm.push(0); sec' = sec.push(0);
        } else {
            ops' = ops.push(10); a0' = a0.push(126); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        };
    };
    bad_frame = arm64_compile_fn(big.ops, big.a0, big.a1, big.imm, big.sec, false, 0);
    // Patch overflow & Mach-O 64-bit fail-closed checks (dangling reloc with has_ext=false, unaligned code)
    bad_patch = arm64_patch_bl26([0, 0, 0, 148, 192, 3, 95, 214], 0, 200000000);
    bad_mo_rel = arm64_emit_macho64([0, 0, 0, 148, 192, 3, 95, 214], [0], [0], false);
    bad_mo_align = arm64_emit_macho64([0, 0, 0], [0], [], false);
    (if bad_op.status == -1 { 1 } else { 0 })
        + (if bad_oob.status == -1 { 1 } else { 0 })
        + (if bad_div.status == -1 { 1 } else { 0 })
        + (if bad_br.status == -1 { 1 } else { 0 })
        + (if bad_nowipe.status == -1 { 1 } else { 0 })
        + (if bad_taint.status == -1 { 1 } else { 0 })
        + (if bad_dummy_wipe.status == -1 { 1 } else { 0 })
        + (if bad_nonval.status == -1 { 1 } else { 0 })
        + (if bad_param_pos.status == -1 { 1 } else { 0 })
        + (if bad_const.status == -1 { 1 } else { 0 })
        + (if bad_br_ovf.status == -1 { 1 } else { 0 })
        + (if bad_frame.status == -1 { 1 } else { 0 })
        + (if bad_patch.len == 0 { 1 } else { 0 })
        + (if bad_mo_rel.len == 0 { 1 } else { 0 })
        + (if bad_mo_align.len == 0 { 1 } else { 0 })
}

main() -> int = verify_arm64_stats() * 100 + verify_arm64_hot_patch() * 10 + verify_arm64_fail_closed();
"#;
    let combined = format!(
        "{}\n\n{}\n\n{}\n\n{}",
        common_src,
        strip_main(&arm_src),
        strip_main(&mo_src),
        driver
    );
    let unit = compile_checked_default("r9_arm64_combined.zed", &combined)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "verify_arm64_stats", &[])?,
        11
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "verify_arm64_hot_patch", &[])?,
        1
    );
    assert_eq!(
        call_jit_int(&jit, &unit, &mut ctx, "verify_arm64_fail_closed", &[])?,
        15
    );

    let macho = call_jit_bytes(&jit, &unit, &mut ctx, "emit_four_fn_macho64", &[])?;
    assert_eq!(read_le_u32(&macho, 0)?, 0xFEED_FACF, "MH_MAGIC_64");
    assert_eq!(read_le_u32(&macho, 4)?, 0x0100_000C, "CPU_TYPE_ARM64");
    assert_eq!(read_le_u32(&macho, 12)?, 1, "MH_OBJECT");
    assert_eq!(read_le_u32(&macho, 16)?, 2, "ncmds == 2");
    assert_eq!(read_le_u32(&macho, 20)?, 176, "sizeofcmds == 176");
    let text_size = read_le_u64(&macho, 32 + 72 + 40)? as usize;
    let text_off = read_le_u32(&macho, 32 + 72 + 48)? as usize;
    let rel_off = read_le_u32(&macho, 32 + 72 + 56)? as usize;
    let nreloc = read_le_u32(&macho, 32 + 72 + 60)?;
    assert_eq!(text_off, 208);
    assert_eq!(text_size % 4, 0);
    assert!(text_size >= 160);
    assert_eq!(nreloc, 1);
    let r_info = read_le_u32(&macho, rel_off + 4)?;
    assert_eq!(
        r_info, 0x2D00_0004,
        "expected ARM64_RELOC_BRANCH26 targeting sym #4 (_zed_ext0)"
    );

    // 1. Verify via Rust `object::File::parse` (`zed_codegen`, supports Mach-O 64-bit natively!).
    let summary = inspect_elf_summary(&macho)?;
    assert_eq!(summary.text_bytes as usize, text_size);
    assert_eq!(summary.symbol_count, 5);
    let syms = list_elf_symbols(&macho)?;
    for required in ["zed_fn0", "zed_fn1", "zed_fn2", "zed_fn3", "zed_ext0"] {
        assert!(
            syms.iter().any(|s| s.trim_start_matches('_') == required),
            "missing Mach-O symbol `{required}` in {syms:?}"
        );
    }
    for s in &syms {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !s.to_ascii_lowercase().contains(bad),
                "unexpected compiler symbol `{s}` in pure-Zed Mach-O 64-bit"
            );
        }
    }

    // 2. Decode raw 4-byte AArch64 instructions of `__text` & `@cryptosafe` `zed_fn2`.
    let (text_chunks, text_rem) = macho[text_off..text_off + text_size].as_chunks::<4>();
    assert!(text_rem.is_empty());
    let text_words: Vec<u32> = text_chunks
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .collect();
    assert!(text_words.contains(&0x9100_03FD), "missing MOV x29, sp");
    assert!(text_words.contains(&0x9400_0000), "missing BL #0");
    assert!(text_words.contains(&0xD65F_03C0), "missing RET");

    let crypto_bytes = call_jit_bytes(&jit, &unit, &mut ctx, "emit_arm64_crypto_code", &[])?;
    let (crypto_chunks, crypto_rem) = crypto_bytes.as_chunks::<4>();
    assert!(crypto_rem.is_empty());
    let crypto_words: Vec<u32> = crypto_chunks
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .collect();
    assert!(crypto_words.contains(&0xD503_415F), "missing MSR DIT, #1");
    assert!(crypto_words.contains(&0xD503_405F), "missing MSR DIT, #0");
    assert!(
        !crypto_words.contains(&0xD503_41BF) && !crypto_words.contains(&0xD503_40BF),
        "legacy op2=5 encoding must not be emitted"
    );
    assert!(
        crypto_words.contains(&0x9A8B_1149),
        "missing branchless CSEL x9, x10, x11, NE"
    );
    assert!(
        crypto_words.contains(&0xCA09_0129),
        "missing EOR x9, x9, x9 wipe"
    );
    for &w in &crypto_words {
        assert_ne!(
            w & 0xFFE0_FC00,
            0x9AC0_0C00,
            "@cryptosafe emitted SDIV word {w:#010x}"
        );
        assert_ne!(
            w & 0xFF00_0010,
            0x5400_0000,
            "@cryptosafe emitted B.cond word {w:#010x}"
        );
    }
    Ok(())
}

#[test]
fn combined_pure_zed_x64_and_arm64_backends_compose_with_four_way_parity() -> TestRes {
    let common = read_zed_file("zed/backend/lowzir_common.zed")?;
    let x64 = strip_main(&read_zed_file("zed/backend/native_x64.zed")?);
    let elf = strip_main(&read_zed_file("zed/backend/x64/elf64.zed")?);
    let x64_combined = format!(
        "{common}\n\n{x64}\n\n{elf}\n\nmain() -> int {{\n    im = x64_compile_fn([1, 1, 2, 10], [0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0], false, 5);\n    obj = x64_emit_elf64(im.code, [0], [im.code.len], im.reloc_offs, false);\n    x64_self_check() + elf64_self_check() + obj.len\n}}\n"
    );
    let x64_canon = verify_four_way_and_elf_audit("r9_pure_zed_x64_composed", &x64_combined)?;
    assert!(x64_canon.starts_with("int:"));

    let arm = strip_main(&read_zed_file("zed/backend/native_arm64.zed")?);
    let mo = strip_main(&read_zed_file("zed/backend/arm64/macho64.zed")?);
    let arm_combined = format!(
        "{common}\n\n{arm}\n\n{mo}\n\nmain() -> int {{\n    im = arm64_compile_fn([1, 1, 2, 10], [0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0], false, 8);\n    obj = arm64_emit_macho64(im.code, [0], im.reloc_offs, false);\n    arm64_self_check() + macho64_self_check() + obj.len\n}}\n"
    );
    let arm_canon = verify_four_way_and_elf_audit("r9_pure_zed_arm64_composed", &arm_combined)?;
    assert!(arm_canon.starts_with("int:"));
    Ok(())
}
