//! Post-link ELF64 & x86-64 machine-code verification for stripped `stage2_a` and `zed-rt` TCB.

use std::error::Error;
use std::fs;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{BuildConfig, CompiledUnit, emit_aot_object, link_aot_object};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

use crate::real_stage1::{LiveStageArtifact, TempDirGuard, link_stage_cli_exe};
use crate::{TcbRoutines, audit_user_elf_strict, compile_dot, rd_le, read_rel};

fn cstr_from(tbl: &[u8], off: usize) -> String {
    let tail = &tbl[off.min(tbl.len())..];
    let end = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
    String::from_utf8_lossy(&tail[..end]).into_owned()
}

pub(crate) fn extract_elf_text(elf: &[u8]) -> Result<Vec<u8>, Box<dyn Error>> {
    let shoff = rd_le(elf, 40, 8);
    let shent = rd_le(elf, 58, 2);
    let shnum = rd_le(elf, 60, 2);
    let sec_slice = |idx: usize| {
        let h = shoff + idx * shent;
        let o = rd_le(elf, h + 24, 8);
        &elf[o..o + rd_le(elf, h + 32, 8)]
    };
    let shstr = sec_slice(rd_le(elf, 62, 2));
    for i in 0..shnum {
        let h = shoff + i * shent;
        if cstr_from(shstr, rd_le(elf, h, 4)) == ".text" {
            return Ok(sec_slice(i).to_vec());
        }
    }
    Err("no .text".into())
}

pub(crate) fn extract_elf_routines(
    elf: &[u8],
    targets: &[&str],
) -> Result<TcbRoutines, Box<dyn Error>> {
    let shoff = rd_le(elf, 40, 8);
    let shent = rd_le(elf, 58, 2);
    let shnum = rd_le(elf, 60, 2);
    let sec_slice = |idx: usize| {
        let h = shoff + idx * shent;
        let o = rd_le(elf, h + 24, 8);
        &elf[o..o + rd_le(elf, h + 32, 8)]
    };
    let shstr = sec_slice(rd_le(elf, 62, 2));
    let (mut t_info, mut s_info) = (None, None);
    for i in 0..shnum {
        let h = shoff + i * shent;
        if cstr_from(shstr, rd_le(elf, h, 4)) == ".text" {
            t_info = Some((i, rd_le(elf, h + 16, 8), sec_slice(i).to_vec()));
        } else if rd_le(elf, h + 4, 4) == 2 {
            s_info = Some((i, rd_le(elf, h + 40, 4), rd_le(elf, h + 56, 8).max(24)));
        }
    }
    let (t_idx, t_va, text) = t_info.ok_or("no .text")?;
    let (s_idx, s_lnk, entsz) = s_info.ok_or("no .symtab")?;
    let (stab, symstr) = (sec_slice(s_idx), sec_slice(s_lnk));
    let mut out = Vec::new();
    for e in stab.chunks_exact(entsz) {
        let (shndx, val, sz) = (rd_le(e, 6, 2), rd_le(e, 8, 8), rd_le(e, 16, 8));
        if shndx != t_idx || (e[4] & 0x0f) != 2 || sz == 0 || val < t_va {
            continue;
        }
        let nm = cstr_from(symstr, rd_le(e, 0, 4));
        let rel = val - t_va;
        if rel + sz <= text.len() && targets.iter().any(|p| nm == *p || nm.contains(p)) {
            out.push((nm, rel, text[rel..rel + sz].to_vec()));
        }
    }
    Ok((text, out))
}

fn compile_elf_audit_jit() -> Result<(JitModule, FuncId, FuncId, FuncId), Box<dyn Error>> {
    let harness = format!(
        "{}\n{}\nelf_ec(b: Bytes) -> int = ddc_audit_elf64_image(b).error_code;\n\
         elf_ld(b: Bytes) -> int = ddc_audit_elf64_image(b).pt_load_count;\n\
         x86_ec(c: Bytes, o: int, t: int) -> int = ddc_audit_x86_64_routine(c, o, t).error_code;\n\
         main() -> int = 0;\n",
        read_rel("zed/bootstrap/ddc/elf_audit.zed")?,
        read_rel("zed/bootstrap/ddc.zed")?,
    );
    let mut u = compile_dot("ddc_elf_jit", &harness)?;
    assert!(!u.has_errors());
    let res = u.residual().ok_or("no res")?;
    let (rm, rc) = (res.residual_module.clone(), res.residual_rc_plan.clone());
    let f = |nm: &str| -> Result<FuncId, Box<dyn Error>> {
        let s = u.interner.get(nm).ok_or(nm)?;
        rm.funcs
            .iter_enumerated()
            .find_map(|(i, x)| (x.name == s).then_some(i))
            .ok_or_else(|| nm.into())
    };
    let (fe, fl, fx) = (f("elf_ec")?, f("elf_ld")?, f("x86_ec")?);
    let jit = JitModule::compile(
        &rm,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut u.interner),
        },
    )?;
    Ok((jit, fe, fl, fx))
}

fn call_jit_bytes(
    jit: &JitModule,
    fid: FuncId,
    data: &[u8],
    ints: &[i64],
) -> Result<i64, Box<dyn Error>> {
    let mut rt = RtContext::default();
    let bw = rt.heap.alloc_bytes_owned(data)?;
    let ex: Vec<OwnedWord> = ints.iter().map(|&v| OwnedWord::int(v)).collect();
    let mut args: Vec<&OwnedWord> = vec![&bw];
    args.extend(ex.iter());
    let out = jit.call_func_owned(fid, &mut rt, &args)?;
    let val = out.as_int().ok_or("not int")?;
    rt.heap.release(out)?;
    rt.heap.release(bw)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(val)
}

/// Checks that `stripped_code` (sliced at the exact same `.text` offset as `unstripped_code`)
/// has identical x86-64 opcodes, prefixes, operands, and instruction lengths as `unstripped_code`,
/// permitting ONLY 4-byte PC-relative (`rel32` / `[rip + disp32]`) displacements to shift when
/// `-Wl,-z,noseparate-code` / `-Wl,--no-eh-frame-hdr` / `-Wl,--build-id=none` changes the
/// virtual-address spacing between `.text` and `.rodata`/`.got`/`.plt`/`.data`/`.bss`.
fn routines_match_modulo_rip_rel32(stripped: &[u8], unstripped: &[u8]) -> Result<(), String> {
    if stripped.len() != unstripped.len() {
        return Err(format!(
            "length mismatch: stripped={} vs unstripped={}",
            stripped.len(),
            unstripped.len()
        ));
    }
    if stripped == unstripped {
        return Ok(());
    }
    let mut i = 0usize;
    while i < stripped.len() {
        if stripped[i] == unstripped[i] {
            i += 1;
            continue;
        }
        // Any differing byte must lie inside a 4-byte PC-relative disp32/rel32 operand:
        //   - direct CALL/JMP rel32: `0xE8` / `0xE9` immediately preceding the 4-byte slot
        //   - conditional Jcc rel32: `0x0F 0x80..=0x8F` immediately preceding the 4-byte slot
        //   - RIP-relative ModRM (`(modrm & 0xC7) == 0x05`) immediately preceding the 4-byte slot
        // Back up at most 3 bytes to find the start of the 4-byte rel32 slot whose preceding
        // opcode/ModRM bytes are identical in both images.
        let mut matched_slot = None;
        for back in 0..=3usize {
            if i < back {
                break;
            }
            let slot = i - back;
            if slot + 4 > stripped.len() {
                continue;
            }
            let is_direct_rel32 = slot >= 1
                && stripped[slot - 1] == unstripped[slot - 1]
                && matches!(stripped[slot - 1], 0xE8 | 0xE9);
            let is_jcc_rel32 = slot >= 2
                && stripped[slot - 2] == 0x0F
                && unstripped[slot - 2] == 0x0F
                && stripped[slot - 1] == unstripped[slot - 1]
                && (0x80..=0x8F).contains(&stripped[slot - 1]);
            let is_rip_modrm = slot >= 2
                && stripped[slot - 1] == unstripped[slot - 1]
                && (stripped[slot - 1] & 0xC7) == 0x05;
            if is_direct_rel32 || is_jcc_rel32 || is_rip_modrm {
                matched_slot = Some(slot);
                break;
            }
        }
        if let Some(slot) = matched_slot {
            i = slot + 4;
        } else {
            return Err(format!(
                "non-rel32 machine-code mismatch at offset {i:#x}: stripped={:#04x} vs unstripped={:#04x}",
                stripped[i], unstripped[i]
            ));
        }
    }
    Ok(())
}

pub(crate) fn verify_tcb_rt_stripped_and_unstripped(
    jit: &JitModule,
    f_elf: FuncId,
    f_x86: FuncId,
    tcb_unit: &CompiledUnit,
) -> Result<usize, Box<dyn Error>> {
    let d_rt = TempDirGuard::new("tcb_rt_twin")?;
    let obj = emit_aot_object(tcb_unit, &BuildConfig::new(d_rt.path().join("tcb_s")))?;
    let stripped_tcb = fs::read(
        &link_aot_object(&obj, &BuildConfig::new(d_rt.path().join("tcb_s")))?
            .binary
            .path,
    )?;
    audit_user_elf_strict("ddc_tcb_rt", &stripped_tcb)?;
    assert_eq!(call_jit_bytes(jit, f_elf, &stripped_tcb, &[])?, 0);
    let stripped_text = extract_elf_text(&stripped_tcb)?;

    let mut uc = BuildConfig::new(d_rt.path().join("tcb_u"));
    uc.strip = false;
    let rt_targets = [
        "zed_rt_stack_enter",
        "zed_rt_stack_leave",
        "zed_rt_inc_rc",
        "zed_rt_dec_rc",
        "zed_rt_live_objects",
        "zed_aot_run",
    ];
    let (rt_text, rt_routines) = extract_elf_routines(
        &fs::read(&link_aot_object(&obj, &uc)?.binary.path)?,
        &rt_targets,
    )?;
    assert_eq!(
        stripped_text.len(),
        rt_text.len(),
        "stripped vs unstripped TCB .text length mismatch ({} vs {})",
        stripped_text.len(),
        rt_text.len()
    );
    // Inline StackGuard lowers stack_enter/stack_leave inline, leaving >= 4 linked TCB routines.
    assert!(
        rt_routines.len() >= 4,
        "found {} zed-rt TCB routines",
        rt_routines.len()
    );
    for (nm, rel, unstripped_code) in &rt_routines {
        let stripped_code = stripped_text
            .get(*rel..*rel + unstripped_code.len())
            .ok_or_else(|| format!("routine `{nm}` out of stripped .text bounds"))?;
        routines_match_modulo_rip_rel32(stripped_code, unstripped_code)
            .map_err(|e| format!("stripped TCB ELF mismatch for `{nm}` at .text+{rel:#x}: {e}"))?;
        let rc_u = call_jit_bytes(
            jit,
            f_x86,
            unstripped_code,
            &[*rel as i64, rt_text.len() as i64],
        )?;
        assert_eq!(rc_u, 0, "zed-rt unstripped x86-64 audit failed on `{nm}`");
        let rc_s = call_jit_bytes(
            jit,
            f_x86,
            stripped_code,
            &[*rel as i64, stripped_text.len() as i64],
        )?;
        assert_eq!(rc_s, 0, "zed-rt stripped x86-64 audit failed on `{nm}`");
    }
    Ok(rt_routines.len())
}

pub(crate) fn verify_postlink_elf_and_tcb(
    stage2: &LiveStageArtifact,
    tcb_unit: &CompiledUnit,
) -> Result<(i64, usize), Box<dyn Error>> {
    let (jit, f_elf, f_ld, f_x86) = compile_elf_audit_jit()?;

    // 1. Audit the REAL self-compiled stripped `stage2_a` ELF64 binary (`debug_bytes == 0`)!
    let s2_bytes = fs::read(&stage2.exe_path)?;
    assert_eq!(
        call_jit_bytes(&jit, f_elf, &s2_bytes, &[])?,
        0,
        "real stage2_a ELF64 failed W^X / NX / .text / debug audit"
    );
    let pt_loads = call_jit_bytes(&jit, f_ld, &s2_bytes, &[])?;
    assert!(pt_loads >= 2);

    // Negative control: flip RWX on a PT_LOAD of real `stage2_a` -> rejected with code 2.
    let (phoff, phent, phnum) = (
        rd_le(&s2_bytes, 32, 8),
        rd_le(&s2_bytes, 54, 2),
        rd_le(&s2_bytes, 56, 2),
    );
    let mut rwx = s2_bytes.clone();
    for i in 0..phnum {
        let o = phoff + i * phent;
        if rd_le(&rwx, o, 4) == 1 {
            rwx[o + 4..o + 8].copy_from_slice(&7u32.to_le_bytes());
            break;
        }
    }
    assert_eq!(call_jit_bytes(&jit, f_elf, &rwx, &[])?, 2);

    // 2. Link an unstripped twin of `stage2_a.o` to locate real `.symtab` routines, verify
    //    their exact machine code appears verbatim inside stripped `stage2_a`, and audit them!
    let unstrip_dir = TempDirGuard::new("s2_unstrip")?;
    let s2_unstripped_path = unstrip_dir.path().join("stage2_unstripped");
    link_stage_cli_exe(
        unstrip_dir.path(),
        "s2_unstripped",
        &stage2.obj_path,
        &s2_unstripped_path,
        false,
    )?;
    let s2_unstripped = fs::read(&s2_unstripped_path)?;
    let s2_targets = [
        "zed_main",
        "mop_verify",
        "ir_validate",
        "regalloc_fn",
        "elf64_emit_object",
        "parse_int_lit",
    ];
    let (s2_text, s2_routines) = extract_elf_routines(&s2_unstripped, &s2_targets)?;
    assert!(
        s2_routines.len() >= 4,
        "expected >= 4 real stage2 x64 routines, found {}",
        s2_routines.len()
    );
    for (nm, rel, code) in &s2_routines {
        assert!(
            s2_bytes.windows(code.len()).any(|w| w == code.as_slice()),
            "missing `{nm}` machine code in stripped stage2_a"
        );
        let rc = call_jit_bytes(&jit, f_x86, code, &[*rel as i64, s2_text.len() as i64])?;
        assert_eq!(rc, 0, "stage2_a x86-64 audit failed on `{nm}` (code={rc})");
    }

    // 3. Also audit real linked `zed-rt` TCB routines from a `< 1 MB` stripped AOT ELF!
    let rt_count = verify_tcb_rt_stripped_and_unstripped(&jit, f_elf, f_x86, tcb_unit)?;

    // Negative controls on real extracted machine code: injected `syscall` (code 3) & mangled ret.
    let (_, rel0, code0) = &s2_routines[0];
    let args = [*rel0 as i64, s2_text.len() as i64];
    let mut sys_t = vec![0x0F, 0x05];
    sys_t.extend_from_slice(code0);
    assert_eq!(call_jit_bytes(&jit, f_x86, &sys_t, &args)?, 3);
    let mut noterm = code0.clone();
    if let Some(b) = noterm.last_mut() {
        *b = 0x90;
    }
    assert_ne!(call_jit_bytes(&jit, f_x86, &noterm, &args)?, 0);
    Ok((pt_loads, s2_routines.len() + rt_count))
}

#[test]
fn r8_ddc_postlink_tcb_stripped_elf_and_rel32_negative_controls() -> crate::TestRes {
    // Negative controls on `routines_match_modulo_rip_rel32`:
    // 1. Legitimate PC-relative rel32 shifts (CALL/JMP/Jcc/RIP-ModRM) pass.
    let base_fn = [
        0x55, // push rbp
        0x48, 0x8D, 0x05, 0x10, 0x00, 0x00, 0x00, // lea rax, [rip+0x10]
        0xE8, 0x20, 0x00, 0x00, 0x00, // call +0x20
        0x0F, 0x84, 0x30, 0x00, 0x00, 0x00, // je +0x30
        0x5D, // pop rbp
        0xC3, // ret
    ];
    let mut shifted = base_fn;
    shifted[4..8].copy_from_slice(&0x1010u32.to_le_bytes());
    shifted[9..13].copy_from_slice(&0x2020u32.to_le_bytes());
    shifted[15..19].copy_from_slice(&0x3030u32.to_le_bytes());
    assert!(routines_match_modulo_rip_rel32(&shifted, &base_fn).is_ok());

    // 2. Any opcode tamper (e.g. injecting `syscall` or altering prologue/ret) MUST fail closed.
    let mut opcode_tamper = base_fn;
    opcode_tamper[0] = 0x90;
    assert!(routines_match_modulo_rip_rel32(&opcode_tamper, &base_fn).is_err());

    let mut ret_tamper = base_fn;
    ret_tamper[20] = 0x90;
    assert!(routines_match_modulo_rip_rel32(&ret_tamper, &base_fn).is_err());

    assert!(routines_match_modulo_rip_rel32(&base_fn[..base_fn.len() - 1], &base_fn).is_err());

    // 3. Live end-to-end verification of real stripped vs unstripped `zed-rt` TCB ELF
    //    (including `zed_aot_run_pure_imm`) under `-Wl,-z,noseparate-code`.
    let (tcb_unit, _) = crate::ddc::verify_tcb_trace_order_cert()?;
    let (jit, f_elf, _, f_x86) = compile_elf_audit_jit()?;
    let rt_count = verify_tcb_rt_stripped_and_unstripped(&jit, f_elf, f_x86, &tcb_unit)?;
    assert!(
        rt_count >= 4,
        "expected >= 4 audited zed-rt TCB routines, got {rt_count}"
    );
    Ok(())
}
