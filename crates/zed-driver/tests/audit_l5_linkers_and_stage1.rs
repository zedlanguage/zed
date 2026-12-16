//! Pre-v0.0.1 adversarial audit regressions for `zed/backend/link/` (LINK-1..LINK-6).
#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    build_aot, compile_source_with_mode, format_word_surface, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_audit_l5_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    let m = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    m.parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(m)
}

fn eval_link_pkg(tag: &str, main_body: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    for entry in fs::read_dir(repo_root().join("zed/backend/link"))? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.0.join(name))?;
        }
    }
    let entry_path = tmp.0.join("audit_driver.zed");
    fs::write(&entry_path, main_body)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned = jit.call_entry_owned(&mut ctx)?;
    let rendered = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak in {tag}");
    Ok(rendered)
}

#[test]
fn link1_to_link6_pure_zed_linker_audit_regressions() -> TestRes {
    let driver = r#"
import ctor_audit.{ audit_binary_ctors };
import dispatch.{ link_for_target_icf };
import elf64_link.{ elf64_link_with };
import elf_consts.{ ELFCLASS64, ELFDATA2LSB, DT_INIT };
import link_bytes.{
  append, fill, gb, push_fixed_str, push_u16, push_u32, push_u64, read_u16, read_u32,
};
import link_demos.{ demo_a64_macos };
import macho64_link.{ macho64_link };
import pe_coff_link.{ PE_BASE, PE_SECT_ALIGN, pe_coff_link };
import pe_consts.{ IMAGE_FILE_MACHINE_AMD64 };
import unit_image.{
  LIB_KERNEL32, R_A64_CALL26, R_X64_ABS64, R_X64_PLT32, SEC_DATA, SEC_TEXT, TGT_ATOM, TGT_IMPORT,
  ui_add_atom, ui_add_import, ui_add_reloc, ui_add_root, unit_image_new,
};
import wasm32_wasi_link.{ demo_wasm32_wasi, wasm32_wasi_link };

local has_subseq(hay: [int], needle: [int]) -> bool {
  loop i {
    initial .found = false;
    while !found && i + needle.len <= hay.len;
    ok = loop j {
      initial .m = true;
      while m && j < needle.len;
      m' = gb(hay, i + j) == gb(needle, j);
    }.m;
    found' = ok;
  }.found
}

local read_u64_le(bs: [int], pos: int) -> int = read_u32(bs, pos) + shl(read_u32(bs, pos + 4), 32);

local make_coff(sec_name: Utf8String, sz: int) -> [int] {
  hdr = push_u16(push_u16(append(push_u16(push_u16([], IMAGE_FILE_MACHINE_AMD64), 1), fill(12, 0)), 0), 0);
  sh = append(push_u32(push_u32(push_u32(push_fixed_str(hdr, sec_name, 8), sz), 0), sz), fill(20, 0));
  sh
}

main() -> [int] {
  // LINK-1a: Real Mach-O 64 output (contains LC_UUID 0x1B) must audit #clean!
  m_clean = match macho64_link(demo_a64_macos(), "org.zedpl.demo") {
    #linkError -> [],
    bs -> bs,
  };
  l1_clean = match audit_binary_ctors(m_clean, false, false) { #clean -> 1, _ -> 0 };

  // LINK-1b: Mach-O 64 with LC_ROUTINES_64 (0x1A, cmdsize=72, init_address=0x1000) must be #rejected!
  m_rout0 = push_u32(push_u32(push_u32(push_u32(push_u32(push_u32(push_u32(push_u32([], 0xFEEDFACF), 0x0100000C), 0), 2), 1), 72), 0), 0);
  m_rout = append(push_u64(push_u32(push_u32(m_rout0, 0x1A), 72), 0x1000), fill(56, 0));
  l1_rout = match audit_binary_ctors(m_rout, false, false) { #rejected(_) -> 1, _ -> 0 };

  // LINK-1c: Mach-O 64 with LC_SEGMENT_64 claiming nsects=1 inside cmdsize=72 must be #malformed!
  m_trunc0 = push_u32(push_u32(push_u32(push_u32(push_u32(push_u32(push_u32(push_u32([], 0xFEEDFACF), 0x0100000C), 0), 2), 1), 72), 0), 0);
  m_trunc = append(push_u32(append(push_u32(push_u32(m_trunc0, 0x19), 72), fill(56, 0)), 1), fill(4, 0));
  l1_trunc = match audit_binary_ctors(m_trunc, false, false) { #malformed(_) -> 1, _ -> 0 };

  // LINK-2a: ELF64 with stripped section headers (e_shoff=0, e_shnum=0) + PT_DYNAMIC DT_INIT must be #rejected!
  e0 = [0x7F, 0x45, 0x4C, 0x46, ELFCLASS64, ELFDATA2LSB, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  eh = push_u16(push_u16(push_u16(push_u16(push_u16(push_u16(push_u32(push_u64(push_u64(push_u64(push_u32(push_u16(push_u16(e0, 3), 62), 1), 0), 64), 0), 0), 64), 56), 1), 64), 0), 0);
  ph = push_u64(push_u64(push_u64(push_u64(push_u64(push_u64(push_u32(push_u32(eh, 2), 6), 120), 0), 0), 32), 32), 8);
  dyn_elf = push_u64(push_u64(push_u64(push_u64(ph, DT_INIT), 0x1000), 0), 0);
  l2_ptdyn = match audit_binary_ctors(dyn_elf, false, false) { #rejected(_) -> 1, _ -> 0 };

  // LINK-2b: PE COFF with .CRT$XTA terminator section must be #rejected!
  l2_crt_xt = match audit_binary_ctors(make_coff(".CRT$XTA", 8), false, false) { #rejected(_) -> 1, _ -> 0 };

  // LINK-3: PE32+ ABS64 targeting TGT_IMPORT must write executable .text thunk address
  p0 = unit_image_new(#x86_64);
  p1 = ui_add_import(p0, LIB_KERNEL32, "ExitProcess", 0);
  p2 = ui_add_atom(p1, "_start", SEC_TEXT, [0xC3], 16, 0);
  p3 = ui_add_atom(p2, "fn_ptr", SEC_DATA, fill(8, 0), 8, 0);
  p4 = ui_add_reloc(p3, 1, 0, R_X64_ABS64, 0, TGT_IMPORT, 0);
  p5 = ui_add_root(ui_add_root(p4, 0), 1);
  pe_bs = match pe_coff_link(p5) { #linkError -> [], bs -> bs };
  pe_off = read_u32(pe_bs, 60);
  opt_sz = read_u16(pe_bs, pe_off + 20);
  data_raw = read_u32(pe_bs, pe_off + 24 + opt_sz + 120 + 20);
  written_va = read_u64_le(pe_bs, data_raw);
  l3_pe_abs64 = if written_va >= PE_BASE + PE_SECT_ALIGN && written_va < PE_BASE + PE_SECT_ALIGN + 4096 then 1 else 0;

  // LINK-4: link_for_target_icf must reject invalid rel_tgt=99 with #linkError!
  bad0 = ui_add_atom(unit_image_new(#x86_64), "_start", SEC_TEXT, [0xE8, 0, 0, 0, 0], 16, 0);
  bad1 = ui_add_root(ui_add_reloc(bad0, 0, 1, R_X64_PLT32, 99, TGT_ATOM, -4), 0);
  l4_icf = match link_for_target_icf(#x86_64Linux, bad1, [], "") { #linkError -> 1, _ -> 0 };

  // LINK-5: Wasm32 WASI live clock_time_get import must have type (i32, i64, i32) -> i32
  w_img = ui_add_root(demo_wasm32_wasi(), 4);
  w_bs = match wasm32_wasi_link(w_img) { #linkError -> [], bs -> bs };
  l5_wasi_sig = if has_subseq(w_bs, [0x60, 3, 0x7F, 0x7E, 0x7F, 1, 0x7F]) then 1 else 0;

  // LINK-6: AArch64 ELF64 veneer slack must handle high-align atom shifted by earlier veneer island!
  a0 = unit_image_new(#aarch64);
  a1 = ui_add_atom(a0, "_start", SEC_TEXT, append(fill(3792, 0), [0x00, 0x00, 0x00, 0x94, 0x00, 0x00, 0x00, 0x94, 0xC0, 0x03, 0x5F, 0xD6]), 4, 0);
  a2 = ui_add_atom(a1, "aligned_mid", SEC_TEXT, [0xC0, 0x03, 0x5F, 0xD6], 4096, 0);
  a3 = ui_add_atom(a2, "near_tgt", SEC_TEXT, [0xC0, 0x03, 0x5F, 0xD6], 4, 0);
  a4 = ui_add_atom(a3, "far_tgt", SEC_TEXT, append(fill(128, 0), [0xC0, 0x03, 0x5F, 0xD6]), 4, 0);
  a5 = ui_add_reloc(a4, 0, 3792, R_A64_CALL26, 3, TGT_ATOM, 0);
  a6 = ui_add_reloc(a5, 0, 3796, R_A64_CALL26, 2, TGT_ATOM, 0);
  a7 = ui_add_root(ui_add_root(ui_add_root(ui_add_root(a6, 0), 1), 2), 3);
  l6_veneer = match elf64_link_with(a7, 128) {
    #linkError -> 0,
    eb -> {
      // ELF_TEXT_OFF = 288; BL at .text+3796 is file offset 4084. With fixed-point veneer, disp <= 128!
      bl_disp = bitAnd(read_u32(eb, 4084), 0x03FFFFFF) * 4;
      if bl_disp > 0 && bl_disp <= 128 then 1 else 0
    },
  };

  [l1_clean, l1_rout, l1_trunc, l2_ptdyn, l2_crt_xt, l3_pe_abs64, l4_icf, l5_wasi_sig, l6_veneer]
}
"#;
    let out = eval_link_pkg("link1_6", driver)?;
    assert_eq!(
        out, "[1, 1, 1, 1, 1, 1, 1, 1, 1]",
        "expected all 9 linker audit checks to pass, got {out}"
    );
    Ok(())
}

#[test]
fn stage1_rt_shim_and_rc_meta_audit_regressions() -> TestRes {
    // S1-2: `rc_meta.zed` must NOT classify `s1_clock_now` (returns raw int64 nanos) as RC pointer.
    let rc_meta_src =
        fs::read_to_string(repo_root().join("zed/selfhost/stage1_driver/rc_meta.zed"))?;
    assert!(
        !rc_meta_src.contains("\"s1_clock_now\""),
        "S1-2: s1_clock_now must not be listed in rt_returns_rc_ptr (returns raw i64 nanos)"
    );

    // Compile and run C reproducer harness directly against `rt_shim.c` (strict Perceus RC, zero GC).
    let tmp = TempDirGuard::new("s1_rt_shim")?;
    let harness_c = tmp.0.join("audit_s1_harness.c");
    let harness_bin = tmp.0.join("audit_s1_harness");
    let rt_shim = repo_root().join("zed/selfhost/stage1_driver/rt_shim.c");
    let c_code = r#"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct S1Word { int64_t tag; int64_t val; } S1Word;

extern int64_t s1_rc_live_objects(void);
extern void s1_rc_drop(int64_t p);
extern int64_t s1_arr_empty(void);
extern int64_t s1_arr_push_rc(int64_t a, int64_t v, int64_t rc);
extern int64_t s1_op_closure(int64_t op_code);
extern int64_t s1_arr_foldl(int64_t arr, int64_t init, int64_t clo);
extern S1Word s1_arr_reduce(int64_t arr, int64_t clo, int64_t none_tag);
extern int64_t s1_str_empty(void);
extern int64_t s1_str_from_codepoint(int64_t cp);
extern int64_t s1_str_concat(int64_t a, int64_t b);
static int64_t make_str(const char *cstr) {
    int64_t acc = s1_str_empty();
    for (const unsigned char *q = (const unsigned char *)cstr; *q; ++q) {
        int64_t ch = s1_str_from_codepoint((int64_t)*q);
        int64_t nxt = s1_str_concat(acc, ch);
        s1_rc_drop(acc);
        s1_rc_drop(ch);
        acc = nxt;
    }
    return acc;
}
extern int64_t s1_box_alloc_big(int64_t nwords, int64_t rodata_bm_ptr);
extern int64_t s1_box_set(int64_t src_ptr, int64_t nwords, int64_t fpos, int64_t val_w);
extern S1Word s1_arr_set_checked_rc(int64_t a_ptr, int64_t idx, int64_t val, int64_t oob_tag, int64_t elem_rc_i);
extern int64_t s1_f64_to_bits(double x);
extern S1Word s1_str_to_f64(int64_t str_ptr, int64_t invalid_tag);
extern double s1_f64_exp(double x);
extern double s1_f64_log(double x);
extern double s1_f64_pow(double base, double exp);
extern double s1_f64_min(double a, double b);
extern double s1_f64_max(double a, double b);

int main(void) {
    int fails = 0;

    /* S1-1: HOF with s1_op_closure(2) (mul, env=2, S1_PAIR_NONE) must NOT deref env=2! */
    {
        int64_t a = s1_arr_push_rc(s1_arr_push_rc(s1_arr_empty(), 6, 0), 7, 0);
        int64_t clo = s1_op_closure(2);
        int64_t prod = s1_arr_foldl(a, 1, clo);
        S1Word red = s1_arr_reduce(a, clo, 99);
        s1_rc_drop(clo);
        s1_rc_drop(a);
        if (prod != 42 || red.tag != 0 || red.val != 42 || s1_rc_live_objects() != 0) {
            fprintf(stderr, "S1-1 failed: prod=%lld red=%lld live=%lld\n",
                (long long)prod, (long long)red.val, (long long)s1_rc_live_objects());
            fails++;
        }
    }

    /* S1-4: s1_box_alloc_big(4096, bm) must NOT truncate nw in 12-bit aux and leak children! */
    {
        uint64_t bm[64];
        memset(bm, 0, sizeof(bm));
        bm[0] = 1ULL;
        int64_t box = s1_box_alloc_big(4096, (int64_t)(uintptr_t)bm);
        int64_t child = make_str("owned_child");
        ((int64_t *)(uintptr_t)box)[0] = child;
        s1_rc_drop(box);
        if (s1_rc_live_objects() != 0) {
            fprintf(stderr, "S1-4 failed: live=%lld\n", (long long)s1_rc_live_objects());
            fails++;
        }
    }

    /* S1-5: s1_arr_set_checked_rc on empty RC array OOB must drop owned val! */
    {
        int64_t owned_s = make_str("oob_owned");
        S1Word r = s1_arr_set_checked_rc(s1_arr_empty(), 0, owned_s, 7, 1);
        if (r.tag != 7 || s1_rc_live_objects() != 0) {
            fprintf(stderr, "S1-5 failed: tag=%lld live=%lld\n",
                (long long)r.tag, (long long)s1_rc_live_objects());
            fails++;
        }
    }

    /* S1-8: s1_box_set(src_ptr, 0, 0, 42) must drop owned src_ptr! */
    {
        int64_t b = s1_box_alloc_big(1, 0);
        int64_t b2 = s1_box_set(b, 0, 0, 42);
        s1_rc_drop(b2);
        if (s1_rc_live_objects() != 0) {
            fprintf(stderr, "S1-8 failed: live=%lld\n", (long long)s1_rc_live_objects());
            fails++;
        }
    }

    /* S1-9: NaN canonicalization in s1_f64_to_bits and s1_str_to_f64 */
    {
        uint64_t neg_nan_bits = 0xFFF8000000001234ULL;
        double neg_nan = 0.0;
        memcpy(&neg_nan, &neg_nan_bits, 8);
        int64_t got_bits = s1_f64_to_bits(neg_nan);
        if ((uint64_t)got_bits != 0x7FF8000000000000ULL) {
            fprintf(stderr, "S1-9a failed: got=0x%llx\n", (unsigned long long)(uint64_t)got_bits);
            fails++;
        }
        int64_t sn = make_str("-nan");
        S1Word parsed = s1_str_to_f64(sn, 1);
        s1_rc_drop(sn);
        if (parsed.tag != 0 || (uint64_t)parsed.val != 0x7FF8000000000000ULL) {
            fprintf(stderr, "S1-9b failed: tag=%lld val=0x%llx\n",
                (long long)parsed.tag, (unsigned long long)(uint64_t)parsed.val);
            fails++;
        }
    }

    /* S1-10: IEEE-754 exp(-710), log(NaN/+Inf), pow(NaN, 1), min/max(NaN, x) */
    {
        double e_sub = s1_f64_exp(-710.0);
        double l_nan = s1_f64_log(0.0 / 0.0);
        double l_inf = s1_f64_log(1.0 / 0.0);
        double p_nan = s1_f64_pow(0.0 / 0.0, 1.0);
        double mn1 = s1_f64_min(0.0 / 0.0, 3.0);
        double mn2 = s1_f64_min(3.0, 0.0 / 0.0);
        double mx1 = s1_f64_max(0.0 / 0.0, 3.0);
        double mx2 = s1_f64_max(3.0, 0.0 / 0.0);
        if (!(e_sub > 0.0 && isfinite(e_sub))
            || !isnan(l_nan)
            || !(isinf(l_inf) && l_inf > 0.0)
            || !isnan(p_nan)
            || !isnan(mn1) || !isnan(mn2)
            || !isnan(mx1) || !isnan(mx2)) {
            fprintf(stderr, "S1-10 failed: exp=%g log_nan=%g log_inf=%g pow_nan=%g min=(%g,%g) max=(%g,%g)\n",
                e_sub, l_nan, l_inf, p_nan, mn1, mn2, mx1, mx2);
            fails++;
        }
    }

    if (s1_rc_live_objects() != 0) {
        fprintf(stderr, "Final live_objects=%lld\n", (long long)s1_rc_live_objects());
        fails++;
    }
    return fails == 0 ? 0 : 1;
}
"#;
    fs::write(&harness_c, c_code)?;
    let cc = std::process::Command::new("gcc")
        .args(["-O2", "-Wall", "-Wextra"])
        .arg(&rt_shim)
        .arg(&harness_c)
        .arg("-o")
        .arg(&harness_bin)
        .output()?;
    assert!(
        cc.status.success(),
        "gcc failed to compile rt_shim.c + harness: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = std::process::Command::new(&harness_bin)
        .env("ZED_S1_VERIFY_LIVE_ZERO", "1")
        .output()?;
    assert!(
        run.status.success(),
        "Stage-1 rt_shim.c audit harness failed (status={:?}):\nstderr:\n{}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    Ok(())
}

#[test]
fn audit_l5_4way_differential_parity_and_stripped_elf() -> TestRes {
    let src = r#"
main() -> int {
  // Exercises persistent vector updates, closure captures, and IEEE-754 NaN equality across all 4 engines.
  xs = [10, 20, 30, 40];
  ys = xs.push(50);
  zs = ys.set(2, 33);
  k = 7;
  add_k = (x: int) -> x + k;
  nan = 0.0 / 0.0;
  canon_ok = if nan != nan then 1 else 0;
  add_k(zs[0] + zs[1] + zs[2] + zs[3] + zs[4]) + canon_ok
}
"#;
    let want = "int:161";
    let report =
        verify_differential_with_mode("audit_l5_4way", src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit = compile_source_with_mode("audit_l5_4way", src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned = jit.call_entry_owned(&mut ctx)?;
    let rendered = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
    assert_eq!(rendered, "161");
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak in 4-way JIT");

    let tmp = TempDirGuard::new("aot_4way")?;
    let elf_path = tmp.0.join("audit_l5_4way.elf");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF exceeded 1 MB: {} bytes",
        bytes.len()
    );
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    Ok(())
}
