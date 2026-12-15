//! Release-readiness regression audit for 6-target cross-compilation, ELF64 AArch64 `.note.GNU-stack`
//! NX section parity, WASI backslash path confinement, and Wasm/PE structural validation.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, OracleConfig, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_release_audit_{tag}_{}_{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> Result<PathBuf, Box<dyn Error>> {
    Ok(PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?)
}

fn u16_le(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}

fn u32_le(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn u64_le(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}

fn load_linked_pkg(rel_entry: &str) -> Result<String, Box<dyn Error>> {
    let entry = repo_root()?.join(rel_entry);
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    )?;
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit(
    name: &str,
    src: &str,
) -> Result<(CompiledUnit, JitModule, RtContext), Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit, RtContext::new(DEFAULT_STACK_LIMIT)))
}

fn eval_jit_i64(name: &str, src: &str, entry_fn: &str) -> Result<i64, Box<dyn Error>> {
    let (unit, jit, mut ctx) = compile_jit(name, src)?;
    let sym = unit
        .interner
        .get(entry_fn)
        .ok_or_else(|| format!("missing `{entry_fn}`"))?;
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    let v = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int return")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "{name}: RC heap leak");
    Ok(v)
}

fn eval_jit_bytes(name: &str, src: &str, entry_fn: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let (unit, jit, mut ctx) = compile_jit(name, src)?;
    let sym = unit
        .interner
        .get(entry_fn)
        .ok_or_else(|| format!("missing `{entry_fn}`"))?;
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    let bytes = {
        let w = out.as_ref(&ctx.heap)?;
        let items = match ctx.heap.inspect_obj_tag(w)? {
            ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                ctx.heap.inspect_pvec_items(w)?
            }
            ObjTag::Array => ctx.heap.inspect_array_items(w)?,
            ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(w)?,
            t => return Err(format!("bad tag {t:?}").into()),
        };
        items
            .iter()
            .map(|i| {
                let v = i.as_word().as_int().ok_or("expected int byte")?;
                Ok(u8::try_from(v)?)
            })
            .collect::<Result<Vec<u8>, Box<dyn Error>>>()?
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "{name}: RC heap leak");
    Ok(bytes)
}

fn verify_four_way_sub1mb(tag: &str, src: &str, expected: i64) -> TestRes {
    let cfg = OracleConfig {
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_differential_with_mode(tag, src, &cfg, DotAssign)?;
    assert_eq!(
        rep.kernel_canonical,
        format!("int:{expected}"),
        "{tag}: unexpected 4-way value"
    );
    assert!(
        rep.aot_size_bytes < 1_048_576,
        "{tag}: stripped AOT ELF {} B >= 1 MiB",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn t01_arm64_elf64_emits_non_exec_gnu_stack_note_section_and_readelf_parity() -> TestRes {
    let obj_src = load_linked_pkg("zed/backend/arm64_full/obj_emit.zed")?;
    let harness = format!(
        "{obj_src}\n\
         emit_probe() -> [int] {{\n\
           code = [0, 0, 0, 148, 192, 3, 95, 214];\n\
           ro = [1, 2, 3, 4, 5, 6, 7, 8];\n\
           arm64_emit_elf64(code, ro, [0], [8], [0], [1], [1000], [0])\n\
         }}\n\
         main() -> int {{\n\
           e = emit_probe();\n\
           shnum = (e[60] else #outOfBounds -> 0) + (e[61] else #outOfBounds -> 0) * 256;\n\
           shstr = (e[62] else #outOfBounds -> 0) + (e[63] else #outOfBounds -> 0) * 256;\n\
           shnum * 100 + shstr\n\
         }}\n"
    );

    // 1. Structural ELF64 header & `.note.GNU-stack` section check.
    let elf = eval_jit_bytes("arm64_elf_probe.zed", &harness, "emit_probe")?;
    assert_eq!(&elf[0..4], b"\x7fELF");
    assert_eq!(u16_le(&elf, 18), 183, "expected EM_AARCH64");
    let shoff = u64_le(&elf, 40) as usize;
    let shentsize = usize::from(u16_le(&elf, 58));
    let shnum = usize::from(u16_le(&elf, 60));
    let shstrndx = usize::from(u16_le(&elf, 62));
    assert_eq!(
        shnum, 8,
        "arm64_emit_elf64 must emit 8 sections including .note.GNU-stack"
    );
    assert_eq!(shstrndx, 6, ".shstrtab must remain section index 6");

    let shstr_hdr = shoff + shstrndx * shentsize;
    let shstr_off = u64_le(&elf, shstr_hdr + 24) as usize;
    let shstr_sz = u64_le(&elf, shstr_hdr + 32) as usize;
    let shstr = &elf[shstr_off..shstr_off + shstr_sz];

    let gnu_hdr = shoff + 7 * shentsize;
    let name_off = u32_le(&elf, gnu_hdr) as usize;
    let sh_type = u32_le(&elf, gnu_hdr + 4);
    let sh_flags = u64_le(&elf, gnu_hdr + 8);
    let sh_size = u64_le(&elf, gnu_hdr + 32);
    let sh_align = u64_le(&elf, gnu_hdr + 48);
    let end = shstr[name_off..]
        .iter()
        .position(|&b| b == 0)
        .ok_or("unterminated .shstrtab entry")?;
    let name = std::str::from_utf8(&shstr[name_off..name_off + end])?;
    assert_eq!(name, ".note.GNU-stack");
    assert_eq!(sh_type, 1, "SHT_PROGBITS");
    assert_eq!(
        sh_flags, 0,
        ".note.GNU-stack must have flags=0 (non-executable stack)"
    );
    assert_eq!(sh_size, 0);
    assert_eq!(sh_align, 1);

    // 2. Host readelf verification.
    let tmp = TempDirGuard::new("arm64_elf")?;
    let obj_path = tmp.0.join("arm64_probe.o");
    fs::write(&obj_path, &elf)?;
    let re = Command::new("readelf")
        .args(["-W", "-S"])
        .arg(&obj_path)
        .output()?;
    assert!(
        re.status.success(),
        "readelf failed: {}",
        String::from_utf8_lossy(&re.stderr)
    );
    let out = String::from_utf8_lossy(&re.stdout);
    assert!(
        out.contains(".note.GNU-stack") && out.contains("PROGBITS"),
        "readelf missing .note.GNU-stack:\n{out}"
    );

    // 3. 4-way differential parity + stripped AOT ELF < 1 MiB.
    verify_four_way_sub1mb("arm64_elf64_gnu_stack_4way", &harness, 806)?;
    Ok(())
}

#[test]
fn t02_wasi_preopen_path_rejects_backslash_traversal_and_four_way_parity() -> TestRes {
    let wasi_src = load_linked_pkg("zed/lib/arch/wasi.zed")?;
    let prog = format!(
        "{wasi_src}\n\
         main() -> int {{\n\
           ok_rel = match wasi_check_preopen_path(3, [100, 105, 114, 47, 97], false) {{ #ok -> 1, _ -> 0 }};\n\
           bad_bs_dd = match wasi_check_preopen_path(3, [46, 46, 92, 115, 101, 99], false) {{\n\
             #invalidPath -> 10, _ -> 0,\n\
           }};\n\
           bad_bs_lead = match wasi_check_preopen_path(3, [92, 101, 116, 99], false) {{\n\
             #invalidPath -> 100, _ -> 0,\n\
           }};\n\
           bad_dd = match wasi_check_preopen_path(3, [46, 46, 47, 115], false) {{\n\
             #pathTraversal -> 1000, _ -> 0,\n\
           }};\n\
           bad_sym = match wasi_check_preopen_path(3, [97, 47, 98], true) {{\n\
             #symlinkEscape -> 10000, _ -> 0,\n\
           }};\n\
           ok_rel + bad_bs_dd + bad_bs_lead + bad_dd + bad_sym\n\
         }}\n"
    );
    assert_eq!(eval_jit_i64("wasi_bs_probe.zed", &prog, "main")?, 11111);
    verify_four_way_sub1mb("wasi_backslash_confinement_4way", &prog, 11111)?;
    Ok(())
}

#[test]
fn t03_wasm_backend_modules_pass_wasm_validate_and_pe_empty_rdata_non_overlapping() -> TestRes {
    let root = repo_root()?;
    let bin_src = fs::read_to_string(root.join("zed/backend/wasm/binary.zed"))?;
    let wasi_src = fs::read_to_string(root.join("zed/backend/wasm/wasi.zed"))?;
    let wasm_prog = format!(
        "{bin_src}\n{wasi_src}\n\
         m_sum() -> [int] = wasm_bin_emit_structured_sum_module();\n\
         m_wasi() -> [int] = wasm_wasi_emit_import_module(31, false) else (#permissionDenied | #cryptosafeViolation) -> [];\n\
         m_shim() -> [int] = wasm_wasi_emit_browser_shim_module();\n\
         main() -> int {{\n\
           neg = wasm_bin_encode_i32(-123456);\n\
           if neg.len == 3 && (neg[0] else #outOfBounds -> 0) == 192 && (neg[1] else #outOfBounds -> 0) == 187 && (neg[2] else #outOfBounds -> 0) == 120 then 1 else 0\n\
         }}\n"
    );
    assert_eq!(eval_jit_i64("wasm_val_probe.zed", &wasm_prog, "main")?, 1);

    let tmp = TempDirGuard::new("wasm_val")?;
    for fn_name in ["m_sum", "m_wasi", "m_shim"] {
        let wasm = eval_jit_bytes("wasm_val_probe.zed", &wasm_prog, fn_name)?;
        assert!(
            wasm.len() >= 8 && &wasm[0..4] == b"\0asm",
            "{fn_name}: bad magic"
        );
        let p = tmp.0.join(format!("{fn_name}.wasm"));
        fs::write(&p, &wasm)?;
        let v = Command::new("wasm-validate").arg(&p).output()?;
        assert!(
            v.status.success(),
            "wasm-validate failed on {fn_name}: {}",
            String::from_utf8_lossy(&v.stderr)
        );
    }

    let pe_src = load_linked_pkg("zed/backend/link/dispatch.zed")?;
    let pe_prog = format!(
        "{pe_src}\n\
         emit_pe_x64() -> [int] = link_demo_by_index(4) else #linkError -> [];\n\
         emit_pe_a64() -> [int] = link_demo_by_index(5) else #linkError -> [];\n"
    );
    for (fn_name, want_machine) in [("emit_pe_x64", 0x8664u16), ("emit_pe_a64", 0xAA64u16)] {
        let pe = eval_jit_bytes("pe_demos.zed", &pe_prog, fn_name)?;
        assert!(pe.len() > 512 && &pe[0..2] == b"MZ");
        let pe_off = u32_le(&pe, 60) as usize;
        assert_eq!(&pe[pe_off..pe_off + 4], b"PE\0\0");
        assert_eq!(u16_le(&pe, pe_off + 4), want_machine);
        let opt_sz = usize::from(u16_le(&pe, pe_off + 20));
        let sec_tbl = pe_off + 24 + opt_sz;
        let rdata_va = u32_le(&pe, sec_tbl + 40 + 12);
        let pdata_va = u32_le(&pe, sec_tbl + 80 + 12);
        assert!(
            pdata_va > rdata_va && (pdata_va - rdata_va).is_multiple_of(4096),
            "{fn_name}: .pdata VA {pdata_va:#x} must strictly follow .rdata VA {rdata_va:#x}"
        );
    }
    Ok(())
}
