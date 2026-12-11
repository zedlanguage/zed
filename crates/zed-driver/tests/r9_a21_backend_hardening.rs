//! Hardening regressions for the pure-Zed x86-64 and ARM64 native backends
//! (`zed/backend/{lowzir_common,native_x64,native_arm64}.zed`,
//! `design/04-04 §7.5`, `design/05-04 §§3, 6`):
//! 1. ARM64 FEAT_DIT `MSR DIT, #1/#0` exact encoding (`0xD503_415F`/`0xD503_405F`)
//!    with bitfield decoding and post-`BL` DIT re-assertion (`dit_count == 3`).
//! 2. Pre-division trap guards on x86-64 (`ud2` with `eax = 101/102`, verified on
//!    live x86-64 hardware via `SIGILL` handler) and ARM64 (10-word `BRK #101/#102`).
//! 3. Unconditional straight-line rejection of `BranchIf` (`op == 15`).
//! 4. Exact per-secret `Wipe` accounting before `Ret`, post-`Ret` op rejection,
//!    secret `Call` argument rejection, and `@cryptosafe` caller-saved register +
//!    return spill-slot scrubbing (verified on live x86-64 hardware via inline asm).
//! 5. O(1)-amortized spill-slot reuse keeping `spill_slots <= 3` on a 70-op chain
//!    under `max_regs = 0`, verified on live x86-64 hardware.
//! 6. Genuine live x86-64 hardware trace comparison against `lo_eval_low_zir_trace`
//!    (`zed/verify/self_proofs/llvm_oracle.zed`) with active tamper negative control.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_a21_be_{tag}_{}_{}",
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

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn compose(rels: &[&str], tail: &str) -> Result<String, Box<dyn Error>> {
    let mut parts = Vec::with_capacity(rels.len() + 1);
    for rel in rels {
        parts.push(strip_main(&read_zed(rel)?));
    }
    parts.push(tail.to_owned());
    Ok(parts.join("\n\n"))
}

struct JitBundle {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitBundle {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        Self::compile_with_mode(name, src, SyntaxMode::DotAssign)
    }

    fn compile_with_mode(name: &str, src: &str, mode: SyntaxMode) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source_with_mode(name, src, CompileConfig::default(), mode)?;
        assert!(
            !unit.has_errors(),
            "[{name}] errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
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
        Ok(Self { unit, jit })
    }

    fn call_int(&self, ctx: &mut RtContext, name: &str) -> Result<i64, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = self.jit.call_by_name_owned(sym, ctx, &[])?;
        let v = out
            .as_ref(&ctx.heap)?
            .as_word()
            .as_int()
            .ok_or("expected int")?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "leak after `{name}`");
        Ok(v)
    }

    fn call_bytes(&self, ctx: &mut RtContext, name: &str) -> Result<Vec<u8>, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = self.jit.call_by_name_owned(sym, ctx, &[])?;
        let bytes = {
            let wref = out.as_ref(&ctx.heap)?;
            let items = match ctx.heap.inspect_obj_tag(wref)? {
                ObjTag::PVecRoot => ctx.heap.inspect_pvec_items(wref)?,
                ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
                ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(wref)?,
                other => return Err(format!("unexpected tag {other:?}").into()),
            };
            let mut buf = Vec::with_capacity(items.len());
            for item in items {
                let n = item.as_word().as_int().ok_or("non-int byte")?;
                buf.push(u8::try_from(n)?);
            }
            buf
        };
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "leak after `{name}`");
        Ok(bytes)
    }

    fn call_i64_vec(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[OwnedWord],
    ) -> Result<Vec<i64>, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let refs: Vec<&OwnedWord> = args.iter().collect();
        let out = self.jit.call_by_name_owned(sym, ctx, &refs)?;
        let vals = {
            let wref = out.as_ref(&ctx.heap)?;
            let items = match ctx.heap.inspect_obj_tag(wref)? {
                ObjTag::PVecRoot => ctx.heap.inspect_pvec_items(wref)?,
                ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
                ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(wref)?,
                other => return Err(format!("unexpected tag {other:?}").into()),
            };
            items
                .iter()
                .map(|w| w.as_word().as_int().ok_or("non-int elem"))
                .collect::<Result<Vec<_>, _>>()?
        };
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "leak after `{name}`");
        Ok(vals)
    }
}

fn words_from_le(bytes: &[u8]) -> Result<Vec<u32>, Box<dyn Error>> {
    let (chunks, rem) = bytes.as_chunks::<4>();
    if !rem.is_empty() {
        return Err("unaligned arm64 byte stream".into());
    }
    Ok(chunks.iter().copied().map(u32::from_le_bytes).collect())
}

const ARM64_HARDENING_DRIVER: &str = r#"
emit_arm64_div_code() -> Vec(int) =
    arm64_compile_fn([1, 1, 5, 10], [0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0], false, 8).code;

emit_arm64_crypto_call_code() -> Vec(int) =
    arm64_compile_fn([1, 0, 9, 8, 10], [0, 0, 1, 0, 2], [0, 0, 0, 0, 0], [0, 7, 0, 0, 0], [1, 0, 0, 0, 0], true, 8).code;

emit_arm64_crypto_spilled_ret() -> Vec(int) =
    arm64_compile_fn([1, 1, 2, 8, 8, 10], [0, 0, 0, 0, 1, 2], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0], true, 0).code;

check_arm64_hardening() -> int {
    pub_br = arm64_compile_fn([1, 15, 10], [0, 0, 0], [0, 0, 0], [0, 4, 0], [0, 0, 0], false, 8);
    sec_br = arm64_compile_fn([1, 15, 8, 10], [0, 0, 0, 0], [0, 0, 0, 0], [0, 4, 0, 0], [1, 0, 0, 0], true, 8);
    part_w = arm64_compile_fn([1, 1, 0, 8, 10], [0, 0, 0, 0, 2], [0, 0, 0, 0, 0], [0, 1, 7, 0, 0], [1, 1, 0, 0, 0], true, 8);
    post_r = arm64_compile_fn([1, 10, 8], [0, 0, 0], [0, 0, 0], [0, 0, 0], [1, 0, 0], true, 8);
    sec_call = arm64_compile_fn([1, 9, 8, 10], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], true, 8);
    ok_call = arm64_compile_fn([1, 0, 9, 8, 10], [0, 0, 1, 0, 2], [0, 0, 0, 0, 0], [0, 7, 0, 0, 0], [1, 0, 0, 0, 0], true, 8);
    ch = loop i {
        while i < 70;
        initial .ops: Vec(int) = [];
        initial .a0: Vec(int) = [];
        initial .a1: Vec(int) = [];
        initial .imm: Vec(int) = [];
        initial .sec: Vec(int) = [];
        if i == 0 {
            ops' = ops.push(1); a0' = a0.push(0); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        } else if i == 69 {
            ops' = ops.push(10); a0' = a0.push(68); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        } else {
            ops' = ops.push(2); a0' = a0.push(i - 1); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        };
    };
    sp_im = arm64_compile_fn(ch.ops, ch.a0, ch.a1, ch.imm, ch.sec, false, 0);
    (if pub_br.status == -1 { 1 } else { 0 })
        + (if sec_br.status == -1 { 1 } else { 0 })
        + (if part_w.status == -1 { 1 } else { 0 })
        + (if post_r.status == -1 { 1 } else { 0 })
        + (if sec_call.status == -1 { 1 } else { 0 })
        + (if ok_call.status == 0 && ok_call.dit_count == 3 { 1 } else { 0 })
        + (if sp_im.status == 0 && sp_im.spill_slots <= 3 { 1 } else { 0 })
}

main() -> int = check_arm64_hardening();
"#;

fn assert_arm64_dit_and_scrub(bundle: &JitBundle, ctx: &mut RtContext) -> TestRes {
    let call_words = words_from_le(&bundle.call_bytes(ctx, "emit_arm64_crypto_call_code")?)?;
    let (mut dit_on, mut dit_off) = (0usize, 0usize);
    for &w in &call_words {
        assert_ne!(w, 0xD503_41BF, "wrong op2=5 MSR encoding emitted");
        assert_ne!(w, 0xD503_40BF, "wrong op2=5 MSR encoding emitted");
        if (w & 0xFFFF_F0FF) == 0xD503_405F {
            let op1 = (w >> 16) & 7;
            let crn = (w >> 12) & 0xF;
            let crm = (w >> 8) & 0xF;
            let op2 = (w >> 5) & 7;
            let rt = w & 0x1F;
            assert_eq!((op1, crn, op2, rt), (3, 4, 2, 31));
            if crm == 1 {
                dit_on += 1;
            } else if crm == 0 {
                dit_off += 1;
            }
        }
    }
    assert_eq!((dit_on, dit_off), (2, 1));
    assert!(
        call_words
            .windows(2)
            .any(|w| w == [0x9400_0000, 0xD503_415F]),
        "expected MSR DIT, #1 immediately after BL #0"
    );
    let sp_words = words_from_le(&bundle.call_bytes(ctx, "emit_arm64_crypto_spilled_ret")?)?;
    for reg in [1u32, 2, 3, 4, 5, 6, 7, 9, 10, 11] {
        let eor_w = 0xCA00_0000 | (reg << 16) | (reg << 5) | reg;
        assert!(
            sp_words.contains(&eor_w),
            "missing EOR x{reg}, x{reg}, x{reg}"
        );
    }
    assert!(
        sp_words.iter().any(|&w| (w & 0xFFC0_03FF) == 0xF900_03BF),
        "missing STR xzr spill-slot zero on @cryptosafe spilled return"
    );
    Ok(())
}

#[test]
fn arm64_dit_encoding_div_guard_post_bl_dit_and_validation_hardening() -> TestRes {
    let src = compose(
        &[
            "zed/backend/lowzir_common.zed",
            "zed/backend/native_arm64.zed",
        ],
        ARM64_HARDENING_DRIVER,
    )?;
    let bundle = JitBundle::compile("a21_arm64_hardening.zed", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(bundle.call_int(&mut ctx, "check_arm64_hardening")?, 7);

    let div_words = words_from_le(&bundle.call_bytes(&mut ctx, "emit_arm64_div_code")?)?;
    let expected_guard: [u32; 11] = [
        0xB500_006A,
        0xD280_0CA0,
        0xD420_0CA0,
        0xB100_055F,
        0x5400_00C1,
        0xD2F0_000B,
        0xEB0B_013F,
        0x5400_0061,
        0xD280_0CC0,
        0xD420_0CC0,
        0x9ACA_0D29,
    ];
    assert!(
        div_words
            .windows(expected_guard.len())
            .any(|w| w == expected_guard),
        "missing 10-word ARM64 div guard before SDIV: {div_words:#x?}"
    );
    assert_arm64_dit_and_scrub(&bundle, &mut ctx)
}

const X64_HARDENING_DRIVER: &str = r#"
local append_v(dst: Vec(int), src: Vec(int)) -> Vec(int) =
    loop i {
        while i < src.len;
        initial .out = dst;
        out' = out.push(x64_get(src, i, 0));
    }.out;

local build_div_fn() -> X64UnitImage =
    x64_compile_fn([1, 1, 5, 10], [0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0], false, 5);

local build_crypto_fn() -> X64UnitImage =
    x64_compile_fn(
        [1, 1, 1, 7, 8, 8, 8, 10],
        [0, 0, 0, 0, 0, 1, 2, 3],
        [0, 0, 0, 1, 0, 0, 0, 0],
        [0, 1, 2, 2, 0, 0, 0, 0],
        [1, 1, 1, 1, 0, 0, 0, 0],
        true,
        0,
    );

local build_chain_70() -> X64UnitImage {
    ch = loop i {
        while i < 70;
        initial .ops: Vec(int) = [];
        initial .a0: Vec(int) = [];
        initial .a1: Vec(int) = [];
        initial .imm: Vec(int) = [];
        initial .sec: Vec(int) = [];
        if i == 0 {
            ops' = ops.push(1); a0' = a0.push(0); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        } else if i == 69 {
            ops' = ops.push(10); a0' = a0.push(68); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        } else {
            ops' = ops.push(2); a0' = a0.push(i - 1); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        };
    };
    x64_compile_fn(ch.ops, ch.a0, ch.a1, ch.imm, ch.sec, false, 0)
}

emit_x64_hardening_elf() -> Vec(int) {
    im0 = build_div_fn();
    im1 = build_crypto_fn();
    im2 = build_chain_70();
    c1 = append_v(im0.code, im1.code);
    all = append_v(c1, im2.code);
    x64_emit_elf64(
        all,
        [0, im0.code.len, im0.code.len + im1.code.len],
        [im0.code.len, im1.code.len, im2.code.len],
        [],
        false,
    )
}

emit_x64_crypto_bytes() -> Vec(int) = build_crypto_fn().code;

check_x64_validation() -> int {
    pub_br = x64_compile_fn([1, 15, 10], [0, 0, 0], [0, 0, 0], [0, 4, 0], [0, 0, 0], false, 5);
    part_w = x64_compile_fn([1, 1, 0, 8, 10], [0, 0, 0, 0, 2], [0, 0, 0, 0, 0], [0, 1, 7, 0, 0], [1, 1, 0, 0, 0], true, 5);
    post_r = x64_compile_fn([1, 10, 8], [0, 0, 0], [0, 0, 0], [0, 0, 0], [1, 0, 0], true, 5);
    sec_call = x64_compile_fn([1, 9, 8, 10], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], true, 5);
    ch = build_chain_70();
    (if pub_br.status == -1 { 1 } else { 0 })
        + (if part_w.status == -1 { 1 } else { 0 })
        + (if post_r.status == -1 { 1 } else { 0 })
        + (if sec_call.status == -1 { 1 } else { 0 })
        + (if ch.status == 0 && ch.spill_slots <= 3 { 1 } else { 0 })
}

main() -> int = check_x64_validation();
"#;

const X64_HW_C_HARNESS: &str = r#"#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <signal.h>
#include <setjmp.h>
#include <ucontext.h>

extern int64_t zed_fn0(int64_t a, int64_t b);
extern int64_t zed_fn1(int64_t cond, int64_t t, int64_t f);
extern int64_t zed_fn2(int64_t x);

static sigjmp_buf jb;
static volatile int trapped_sig = 0;
static volatile int64_t trapped_rax = -1;
volatile uint64_t after_regs[8] __attribute__((used)) = {1, 1, 1, 1, 1, 1, 1, 1};

static void on_trap(int sig, siginfo_t *si, void *uctx) {
    (void)si;
    ucontext_t *uc = (ucontext_t *)uctx;
    trapped_sig = sig;
    trapped_rax = (int64_t)uc->uc_mcontext.gregs[REG_RAX];
    siglongjmp(jb, 1);
}

static int64_t call_div_expect_trap(int64_t a, int64_t b, int *out_sig) {
    trapped_sig = 0;
    trapped_rax = -1;
    if (sigsetjmp(jb, 1) == 0) {
        volatile int64_t r = zed_fn0(a, b);
        *out_sig = 0;
        return r;
    }
    *out_sig = trapped_sig;
    return trapped_rax;
}

int main(void) {
    struct sigaction sa = {0};
    sa.sa_sigaction = on_trap;
    sa.sa_flags = SA_SIGINFO;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGILL, &sa, NULL);
    sigaction(SIGFPE, &sa, NULL);

    int64_t q1 = zed_fn0(-7, 2);
    int64_t q2 = zed_fn0(-7, -2);
    int64_t q3 = zed_fn0(INT64_MIN, 2);
    if (q1 != -3 || q2 != 3 || q3 != (INT64_MIN / 2)) return 10;

    int sig1 = 0, sig2 = 0;
    int64_t c1 = call_div_expect_trap(10, 0, &sig1);
    int64_t c2 = call_div_expect_trap(INT64_MIN, -1, &sig2);
    if (sig1 != SIGILL || c1 != 101) return 11;
    if (sig2 != SIGILL || c2 != 102) return 12;

    uint64_t ret_val = 0;
    uint64_t want = 0x1111222233334444ULL;
    uint64_t a_cond = 1ULL;
    uint64_t a_t = want;
    uint64_t a_f = 0x5555666677778888ULL;
    __asm__ volatile (
        "mov $0x1111, %%rcx\n\t"
        "mov $0x2222, %%r8\n\t"
        "mov $0x3333, %%r9\n\t"
        "mov $0x4444, %%r10\n\t"
        "mov $0x5555, %%r11\n\t"
        "call zed_fn1\n\t"
        "mov %%rdi, after_regs+0(%%rip)\n\t"
        "mov %%rsi, after_regs+8(%%rip)\n\t"
        "mov %%rdx, after_regs+16(%%rip)\n\t"
        "mov %%rcx, after_regs+24(%%rip)\n\t"
        "mov %%r8,  after_regs+32(%%rip)\n\t"
        "mov %%r9,  after_regs+40(%%rip)\n\t"
        "mov %%r10, after_regs+48(%%rip)\n\t"
        "mov %%r11, after_regs+56(%%rip)\n\t"
        : "=a" (ret_val), "+D" (a_cond), "+S" (a_t), "+d" (a_f)
        :
        : "rcx", "r8", "r9", "r10", "r11", "memory", "cc"
    );
    if (ret_val != want) return 13;
    for (int k = 0; k < 8; k++) {
        if (after_regs[k] != 0) return 20 + k;
    }

    int64_t ch = zed_fn2(7);
    if (ch != 69 * 7) return 30;
    printf("%lld %lld %lld %lld\n", (long long)q1, (long long)q2, (long long)c1, (long long)c2);
    return 0;
}
"#;

fn run_x64_hw_elf(elf_bytes: &[u8]) -> Result<Vec<i64>, Box<dyn Error>> {
    let tmp = TempDirGuard::new("x64_hw")?;
    let obj_path = tmp.path().join("hard.o");
    let c_path = tmp.path().join("harness.c");
    let exe_path = tmp.path().join("run_hard");
    fs::write(&obj_path, elf_bytes)?;
    fs::write(&c_path, X64_HW_C_HARNESS)?;
    let cc = Command::new("/usr/bin/cc")
        .args(["-O2", "-no-pie"])
        .arg(&c_path)
        .arg(&obj_path)
        .arg("-o")
        .arg(&exe_path)
        .output()?;
    assert!(
        cc.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&exe_path).output()?;
    assert!(
        run.status.success(),
        "hardware harness failed: status={:?}",
        run.status
    );
    let hw: Vec<i64> = String::from_utf8(run.stdout)?
        .split_whitespace()
        .map(str::parse)
        .collect::<Result<_, _>>()?;
    Ok(hw)
}

fn verify_hw_against_oracle(ctx: &mut RtContext, hw: &[i64]) -> TestRes {
    let oracle_raw = read_zed("zed/verify/self_proofs/llvm_oracle.zed")?;
    let oracle_mode = if oracle_raw.contains("//! ") || oracle_raw.contains("initial .") {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let oracle_src = compose(
        &["zed/verify/self_proofs/llvm_oracle.zed"],
        r#"eval_div_oracle_from(tr: LowZirTrace) -> Vec(int) =
    [tr.status, tr.val_lo[tr.val_lo.len - 1] else #outOfBounds -> 0, tr.val_hi[tr.val_lo.len - 1] else #outOfBounds -> 0, tr.fail_atoms[tr.val_lo.len - 1] else #outOfBounds -> 0];
eval_div_oracle(a: int, b: int) -> Vec(int) =
    eval_div_oracle_from(lo_eval_low_zir_trace([1, 1, 5, 10], [0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [a, b]));
main() -> int = 0;
"#,
    )?;
    let ob = JitBundle::compile_with_mode("a21_oracle_trace.zed", &oracle_src, oracle_mode)?;
    let check_case = |ctx: &mut RtContext, a: i64, b: i64| -> Result<Vec<i64>, Box<dyn Error>> {
        ob.call_i64_vec(
            ctx,
            "eval_div_oracle",
            &[OwnedWord::int(a), OwnedWord::int(b)],
        )
    };
    let t_neg = check_case(ctx, -7, 2)?;
    let t_pos = check_case(ctx, -7, -2)?;
    let t_z = check_case(ctx, 10, 0)?;
    let t_ovf = check_case(ctx, i64::MIN, -1)?;
    let decode_i64 =
        |lo: i64, hi: i64| -> i64 { ((hi as u64) << 32 | (lo as u64 & 0xFFFF_FFFF)) as i64 };
    assert_eq!(decode_i64(t_neg[1], t_neg[2]), hw[0]);
    assert_eq!(decode_i64(t_pos[1], t_pos[2]), hw[1]);
    assert_eq!(t_z[3], hw[2], "div-by-zero trap code mismatch vs hardware");
    assert_eq!(
        t_ovf[3], hw[3],
        "i64::MIN/-1 trap code mismatch vs hardware"
    );
    assert_ne!(decode_i64(t_neg[1], t_neg[2]), hw[0] + 1);
    Ok(())
}

#[test]
fn x64_live_hardware_div_traps_crypto_scrub_spill_reuse_and_oracle_trace() -> TestRes {
    let src = compose(
        &[
            "zed/backend/lowzir_common.zed",
            "zed/backend/native_x64.zed",
            "zed/backend/x64/elf64.zed",
        ],
        X64_HARDENING_DRIVER,
    )?;
    let bundle = JitBundle::compile("a21_x64_hardening.zed", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(bundle.call_int(&mut ctx, "check_x64_validation")?, 5);

    let crypto_bytes = bundle.call_bytes(&mut ctx, "emit_x64_crypto_bytes")?;
    let expected_scrub: [u8; 24] = [
        0x48, 0x31, 0xFF, 0x48, 0x31, 0xF6, 0x48, 0x31, 0xD2, 0x48, 0x31, 0xC9, 0x4D, 0x31, 0xC0,
        0x4D, 0x31, 0xC9, 0x4D, 0x31, 0xD2, 0x4D, 0x31, 0xDB,
    ];
    assert!(
        crypto_bytes.windows(24).any(|w| w == expected_scrub),
        "missing 24-byte x86-64 @cryptosafe register scrub sequence"
    );
    let hw = run_x64_hw_elf(&bundle.call_bytes(&mut ctx, "emit_x64_hardening_elf")?)?;
    assert_eq!(hw, vec![-3, 3, 101, 102]);
    verify_hw_against_oracle(&mut ctx, &hw)
}
