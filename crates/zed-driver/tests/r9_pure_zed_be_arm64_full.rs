//! End-to-end verification of the Full Pure-Zed ARM64 (AArch64) Native Backend
//! (`zed/backend/arm64_full/`, `R9-02c/pure-zed-be`, `design/05-04 §§2.2, 3, 5b, 6`):
//!
//! 1. All 18 `.zed` modules pass `<= 500` LOC, `<= 110` cols, idempotent canonical `DotAssign`
//!    formatting (`0` drift), `zed-check`, and 4-way differential parity (`zed-kernel == Pre-PE JIT
//!    == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs,
//!    `live_objects() == 0`).
//! 2. Exhaustive `decode(encode(inst)) == inst` over all 76 canonical ARMv8-A opcodes + 14 `B.cond`
//!    codes, verified via `/usr/bin/llvm-mc` disassembly and a 608-flip single-bit corruption oracle.
//! 3. Multi-function binary ELF64 AArch64 (`EM_AARCH64 = 183`) and Mach-O 64-bit ARM64 (`0xFEEDFACF`)
//!    emission verified via `object::File::parse`, `inspect_elf64`, `/usr/bin/readelf -W`, and
//!    `/usr/bin/llvm-objdump` (including `@cryptosafe` `MSR DIT`, `CSEL`, wipes, `0` `SDIV`/branches).
//! 4. Deterministic ARMv8-A behavioral CPU oracle executing emitted machine code bit-identically across
//!    `Gamma` branches, `Theta` factorial/Fibonacci/cyclic-swap loops, scalar `f64` `FMADD`+`FSQRT`,
//!    `>8`-arg stack passing, `O(1)`-stack zero-frame tail calls, `.rodata` + jump-table switches,
//!    guarded `SDIV` traps, hardware intrinsics, and constant-time `@cryptosafe` execution.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    inspect_elf_summary, list_elf_symbols,
};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r9_a64_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn arm64_full_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/backend/arm64_full")
}
fn ints_to_u8(vals: &[i64]) -> Result<Vec<u8>, Box<dyn Error>> {
    vals.iter()
        .map(|&v| u8::try_from(v).map_err(|_| format!("byte {v}").into()))
        .collect()
}
fn read_le_u32(b: &[u8], off: usize) -> Result<u32, Box<dyn Error>> {
    Ok(u32::from_le_bytes(
        b.get(off..off + 4).ok_or("EOF u32")?.try_into()?,
    ))
}
fn read_le_u64(b: &[u8], off: usize) -> Result<u64, Box<dyn Error>> {
    Ok(u64::from_le_bytes(
        b.get(off..off + 8).ok_or("EOF u64")?.try_into()?,
    ))
}
fn sext(raw: u32, bits: u32) -> i64 {
    (i64::from(raw) << (64 - bits)) >> (64 - bits)
}
fn cmd_stdout(bin: &str, args: &[&str], file: &Path) -> Result<String, Box<dyn Error>> {
    let out = Command::new(bin).args(args).arg(file).output()?;
    assert!(
        out.status.success(),
        "{bin}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?)
}
fn check_tokens(haystack: &str, toks: &str, label: &str) {
    for t in toks.split_whitespace() {
        assert!(haystack.contains(t), "{label} missing `{t}`");
    }
}

fn load_linked_entry(entry_file: &str) -> Result<String, Box<dyn Error>> {
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&arm64_full_dir().join(entry_file), &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn swap_main(linked: &str, new_main: &str) -> String {
    let body: Vec<&str> = linked
        .lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect();
    format!("{}\n{new_main}\n", body.join("\n"))
}

struct SuiteJit {
    unit: CompiledUnit,
    jit: JitModule,
    ctx: RtContext,
}

impl SuiteJit {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let src = load_linked_entry("suite.zed")?;
        let unit = compile_source_with_mode(
            "arm64_full_suite.zed",
            &src,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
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
        Ok(Self {
            unit,
            jit,
            ctx: RtContext::new(DEFAULT_STACK_LIMIT),
        })
    }

    fn call(&mut self, name: &str, args: &[OwnedWord]) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let refs: Vec<&OwnedWord> = args.iter().collect();
        Ok(self.jit.call_by_name_owned(sym, &mut self.ctx, &refs)?)
    }

    fn i64(&mut self, name: &str, args: &[OwnedWord]) -> Result<i64, Box<dyn Error>> {
        let out = self.call(name, args)?;
        let v = out
            .as_ref(&self.ctx.heap)?
            .as_word()
            .as_int()
            .ok_or("non-int")?;
        self.ctx.heap.release(out)?;
        assert_eq!(self.ctx.heap.live_objects(), 0);
        Ok(v)
    }

    fn ints(&mut self, name: &str, args: &[OwnedWord]) -> Result<Vec<i64>, Box<dyn Error>> {
        let out = self.call(name, args)?;
        let vals = {
            let w = out.as_ref(&self.ctx.heap)?;
            let items = match self.ctx.heap.inspect_obj_tag(w)? {
                ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                    self.ctx.heap.inspect_pvec_items(w)?
                }
                ObjTag::Array => self.ctx.heap.inspect_array_items(w)?,
                ObjTag::PamSeq => self.ctx.heap.inspect_pam_seq_items(w)?,
                t => return Err(format!("bad tag {t:?}").into()),
            };
            items
                .iter()
                .map(|i| i.as_word().as_int().ok_or_else(|| "non-int".into()))
                .collect::<Result<Vec<_>, Box<dyn Error>>>()?
        };
        self.ctx.heap.release(out)?;
        assert_eq!(self.ctx.heap.live_objects(), 0);
        Ok(vals)
    }

    fn bundle(&mut self, id: i64) -> Result<Bundle, Box<dyn Error>> {
        let raw = self.ints("emit_workload_bundle", &[OwnedWord::int(id)])?;
        let (hdr, cl, rl) = (
            usize::try_from(raw[0])?,
            usize::try_from(raw[1])?,
            usize::try_from(raw[2])?,
        );
        Ok(Bundle {
            hdr,
            code: ints_to_u8(&raw[3..3 + cl])?,
            ro: ints_to_u8(&raw[3 + cl..3 + cl + rl])?,
        })
    }
}

struct Bundle {
    hdr: usize,
    code: Vec<u8>,
    ro: Vec<u8>,
}

impl Bundle {
    fn run_ret(&self, entry: u64, gpr: &[u64], fp: &[f64]) -> Result<RetState, Box<dyn Error>> {
        let rb = if entry == 0 { self.hdr } else { 0 };
        let ExecOutcome::Ret(st) = Arm64Cpu::new(&self.code, &self.ro, rb).run(entry, gpr, fp)?
        else {
            return Err("unexpected trap".into());
        };
        Ok(st)
    }

    fn check(&self, entry: u64, cases: &[(&[u64], i64)]) -> TestRes {
        for &(args, exp) in cases {
            assert_eq!(self.run_ret(entry, args, &[])?.x0 as i64, exp);
        }
        Ok(())
    }

    fn check1(&self, entry: u64, cases: &[(u64, i64)]) -> TestRes {
        for &(a, exp) in cases {
            assert_eq!(self.run_ret(entry, &[a], &[])?.x0 as i64, exp);
        }
        Ok(())
    }
}

// --- Deterministic ARMv8-A Behavioral CPU Interpreter / Oracle ---

const MEM_SIZE: usize = 256 * 1024;
const STACK_TOP: u64 = 0x30000;
const RET_SENTINEL: u64 = 0xDEAD_BEEF_0000_0000;

#[derive(Debug, PartialEq, Eq)]
struct RetState {
    x0: u64,
    x1: u64,
    d0: u64,
    peak_stack: u64,
    steps: usize,
    dit_counts: (u32, u32, bool),
    pc_trace: Vec<u64>,
    wiped: bool,
}

#[derive(Debug, PartialEq, Eq)]
enum ExecOutcome {
    Ret(RetState),
    Trap(u16),
}

#[derive(Default)]
struct Arm64Cpu {
    x: [u64; 32],
    min_sp: u64,
    d: [u64; 32],
    nzcv: [bool; 4],
    dit: bool,
    dit_on: u32,
    dit_off: u32,
    mem: Vec<u8>,
    pc: u64,
}

impl Arm64Cpu {
    fn new(code: &[u8], rodata: &[u8], rodata_base: usize) -> Self {
        let mut mem = vec![0u8; MEM_SIZE];
        mem[..code.len()].copy_from_slice(code);
        if !rodata.is_empty() {
            mem[rodata_base..rodata_base + rodata.len()].copy_from_slice(rodata);
        }
        let mut cpu = Self {
            min_sp: STACK_TOP,
            mem,
            ..Self::default()
        };
        cpu.x[31] = STACK_TOP;
        cpu
    }

    fn rd(&self, r: usize, sp: bool) -> u64 {
        if r == 31 && !sp { 0 } else { self.x[r] }
    }
    fn wr(&mut self, r: usize, sp: bool, v: u64) {
        if r < 31 || sp {
            self.x[r] = v;
            if r == 31 {
                self.min_sp = self.min_sp.min(v);
            }
        }
    }
    fn ld64(&self, addr: u64) -> Result<u64, Box<dyn Error>> {
        read_le_u64(&self.mem, usize::try_from(addr)?)
    }
    fn st64(&mut self, addr: u64, v: u64) -> Result<(), Box<dyn Error>> {
        let a = usize::try_from(addr)?;
        self.mem
            .get_mut(a..a + 8)
            .ok_or("OOB store")?
            .copy_from_slice(&v.to_le_bytes());
        Ok(())
    }

    fn alu_add_sub(&mut self, sub: bool, sf: bool, a: u64, b: u64) -> u64 {
        let r = if sub {
            a.wrapping_sub(b)
        } else {
            a.wrapping_add(b)
        };
        if sf {
            let c = if sub {
                a >= b
            } else {
                u128::from(a) + u128::from(b) > u128::from(u64::MAX)
            };
            let v = if sub {
                (((a ^ b) & (a ^ r)) >> 63) != 0
            } else {
                (((!(a ^ b)) & (a ^ r)) >> 63) != 0
            };
            self.nzcv = [(r >> 63) != 0, r == 0, c, v];
        }
        r
    }

    fn cond_ok(&self, c: u32) -> bool {
        let [n, z, ca, v] = self.nzcv;
        let base = [z, ca, n, v, ca && !z, n == v, !z && (n == v), true][(c >> 1) as usize];
        if (c & 1) != 0 && c < 14 { !base } else { base }
    }

    fn mem_xfer(
        &mut self,
        fp: bool,
        ld: bool,
        addr: u64,
        reg: usize,
    ) -> Result<(), Box<dyn Error>> {
        match (fp, ld) {
            (false, true) => {
                let v = self.ld64(addr)?;
                self.wr(reg, false, v);
            }
            (false, false) => self.st64(addr, self.rd(reg, false))?,
            (true, true) => self.d[reg] = self.ld64(addr)?,
            (true, false) => self.st64(addr, self.d[reg])?,
        }
        Ok(())
    }

    fn run(&mut self, entry: u64, gpr: &[u64], fp: &[f64]) -> Result<ExecOutcome, Box<dyn Error>> {
        for (i, &v) in gpr.iter().enumerate() {
            if i < 8 {
                self.x[i] = v;
            } else {
                self.st64(self.x[31] + ((i - 8) * 8) as u64, v)?;
            }
        }
        for (i, &v) in fp.iter().enumerate().take(8) {
            self.d[i] = v.to_bits();
        }
        self.x[30] = RET_SENTINEL;
        self.pc = entry;
        let mut pc_trace = Vec::new();
        for steps in 0..50_000 {
            if self.pc == RET_SENTINEL {
                let (lo, hi) = (usize::try_from(self.min_sp)?, usize::try_from(STACK_TOP)?);
                let wiped = (1..=17).all(|r| self.x[r] == 0)
                    && hi >= lo + 32
                    && self.mem[lo + 24..hi].iter().all(|&b| b == 0);
                return Ok(ExecOutcome::Ret(RetState {
                    x0: self.x[0],
                    x1: self.x[1],
                    d0: self.d[0],
                    peak_stack: STACK_TOP - self.min_sp,
                    steps,
                    dit_counts: (self.dit_on, self.dit_off, self.dit),
                    pc_trace,
                    wiped,
                }));
            }
            pc_trace.push(self.pc);
            let w = read_le_u32(&self.mem, usize::try_from(self.pc)?)?;
            if let Some(t) = self.step(w)? {
                return Ok(ExecOutcome::Trap(t));
            }
        }
        Err("ARM64 CPU step limit".into())
    }

    fn step(&mut self, w: u32) -> Result<Option<u16>, Box<dyn Error>> {
        let r = [
            (w & 31) as usize,
            ((w >> 5) & 31) as usize,
            ((w >> 16) & 31) as usize,
            ((w >> 10) & 31) as usize,
        ];
        let mut next = self.pc + 4;
        match (w >> 25) & 15 {
            8 | 9 => self.exec_imm(w, r)?,
            10 | 11 => {
                if let Some(t) = self.exec_ctrl(w, r, &mut next)? {
                    return Ok(Some(t));
                }
            }
            4 | 6 | 12 | 14 => self.exec_mem(w, r)?,
            5 | 13 => self.exec_reg(w, r)?,
            7 | 15 => self.exec_fp(w, r)?,
            g => return Err(format!("bad group {g} ({w:#010x})").into()),
        }
        self.pc = next;
        Ok(None)
    }

    fn exec_imm(&mut self, w: u32, r: [usize; 4]) -> Result<(), Box<dyn Error>> {
        match (w >> 23) & 7 {
            0 | 1 => {
                let (s, pg) = (
                    sext((((w >> 5) & 0x7_FFFF) << 2) | ((w >> 29) & 3), 21),
                    (w >> 31) != 0,
                );
                let base = if pg { self.pc & !0xFFF } else { self.pc } as i64;
                self.wr(
                    r[0],
                    false,
                    base.wrapping_add(if pg { s << 12 } else { s }) as u64,
                );
            }
            2 => {
                let (imm, sf) = (
                    u64::from((w >> 10) & 0xFFF) << (((w >> 22) & 1) * 12),
                    ((w >> 29) & 1) != 0,
                );
                let v = self.alu_add_sub(((w >> 30) & 1) != 0, sf, self.rd(r[1], true), imm);
                self.wr(r[0], !sf, v);
            }
            5 => {
                let (hw, imm) = (((w >> 21) & 3) * 16, u64::from((w >> 5) & 0xFFFF));
                let v = match (w >> 29) & 3 {
                    0 => !(imm << hw),
                    2 => imm << hw,
                    3 => (self.rd(r[0], false) & !(0xFFFFu64 << hw)) | (imm << hw),
                    _ => return Err("bad MOV".into()),
                };
                self.wr(r[0], false, v);
            }
            _ => return Err(format!("bad imm {w:#010x}").into()),
        }
        Ok(())
    }

    fn exec_reg(&mut self, w: u32, r: [usize; 4]) -> Result<(), Box<dyn Error>> {
        let (a, b) = (self.rd(r[1], false), self.rd(r[2], false));
        let v = match ((w >> 24) & 31, (w >> 21) & 1023) {
            (11, _) => self.alu_add_sub(((w >> 30) & 1) != 0, ((w >> 29) & 1) != 0, a, b),
            (10, _) => match (w >> 29) & 3 {
                0 => a & b,
                1 => a | b,
                2 => a ^ b,
                _ => return Err("bad log".into()),
            },
            (_, 216) => self.rd(r[3], false).wrapping_add(a.wrapping_mul(b)),
            (_, 214) => match (w >> 10) & 63 {
                3 => (a as i64).wrapping_div(b as i64) as u64,
                2 => a.wrapping_div(b),
                8 => a.wrapping_shl((b & 63) as u32),
                9 => a.wrapping_shr((b & 63) as u32),
                10 => ((a as i64).wrapping_shr((b & 63) as u32)) as u64,
                _ => return Err("bad 2src".into()),
            },
            (_, 726) => match (w >> 10) & 63 {
                4 => u64::from(a.leading_zeros()),
                0 => a.reverse_bits(),
                3 => a.swap_bytes(),
                _ => return Err("bad 1src".into()),
            },
            (_, 212) => {
                if self.cond_ok((w >> 12) & 15) {
                    a
                } else if ((w >> 10) & 3) == 0 {
                    b
                } else {
                    b.wrapping_add(1)
                }
            }
            _ => return Err(format!("bad reg {w:#010x}").into()),
        };
        self.wr(r[0], false, v);
        Ok(())
    }

    fn exec_mem(&mut self, w: u32, r: [usize; 4]) -> Result<(), Box<dyn Error>> {
        let (fp, base) = (((w >> 26) & 1) != 0, self.rd(r[1], true));
        if (w >> 27) == 31 {
            let addr = if ((w >> 24) & 3) == 1 {
                base.wrapping_add(u64::from((w >> 10) & 0xFFF) * 8)
            } else if ((w >> 21) & 1) != 0 {
                base.wrapping_add(self.rd(r[2], false) << 3)
            } else {
                (base as i64).wrapping_add(sext((w >> 12) & 511, 9)) as u64
            };
            self.mem_xfer(fp, ((w >> 22) & 3) == 1, addr, r[0])?;
        } else {
            let (mode, ld, off) = (
                (w >> 23) & 7,
                ((w >> 22) & 1) != 0,
                sext((w >> 15) & 127, 7) * 8,
            );
            let addr = if mode == 1 {
                base
            } else {
                (base as i64).wrapping_add(off) as u64
            };
            if mode == 3 {
                self.wr(r[1], true, addr);
            }
            self.mem_xfer(fp, ld, addr, r[0])?;
            self.mem_xfer(fp, ld, addr + 8, r[3])?;
            if mode == 1 {
                self.wr(r[1], true, (base as i64).wrapping_add(off) as u64);
            }
        }
        Ok(())
    }

    fn exec_fp(&mut self, w: u32, r: [usize; 4]) -> Result<(), Box<dyn Error>> {
        let (a, b) = (f64::from_bits(self.d[r[1]]), f64::from_bits(self.d[r[2]]));
        match w >> 21 {
            243 if ((w >> 10) & 3) == 2 => {
                let v = match (w >> 12) & 15 {
                    2 => a + b,
                    3 => a - b,
                    0 => a * b,
                    1 => a / b,
                    _ => return Err("bad fp2".into()),
                };
                self.d[r[0]] = v.to_bits();
            }
            243 if ((w >> 10) & 31) == 16 => {
                let v = match (w >> 15) & 15 {
                    3 => a.sqrt(),
                    1 => a.abs(),
                    2 => -a,
                    0 => a,
                    _ => return Err("bad fp1".into()),
                };
                self.d[r[0]] = v.to_bits();
            }
            250 => self.d[r[0]] = a.mul_add(b, f64::from_bits(self.d[r[3]])).to_bits(),
            243 if ((w >> 10) & 63) == 8 => {
                self.nzcv = match a.partial_cmp(&b) {
                    None => [false, false, true, true],
                    Some(std::cmp::Ordering::Equal) => [false, true, true, false],
                    Some(std::cmp::Ordering::Less) => [true, false, false, false],
                    Some(std::cmp::Ordering::Greater) => [false, false, true, false],
                };
            }
            1267 => match ((w >> 19) & 3, (w >> 16) & 7) {
                (0, 2) => self.d[r[0]] = ((self.rd(r[1], false) as i64) as f64).to_bits(),
                (3, 0) => self.wr(r[0], false, (a.trunc() as i64) as u64),
                (0, 7) => self.d[r[0]] = self.rd(r[1], false),
                (0, 6) => self.wr(r[0], false, self.d[r[1]]),
                _ => return Err("bad conv".into()),
            },
            _ => match w >> 10 {
                231_446 => {
                    self.d[r[0]] =
                        u64::from_le_bytes(self.d[r[1]].to_le_bytes().map(|x| x.count_ones() as u8))
                }
                232_558 => {
                    self.d[r[0]] = u64::from(
                        self.d[r[1]]
                            .to_le_bytes()
                            .iter()
                            .fold(0u8, |s, &x| s.wrapping_add(x)),
                    )
                }
                229_455 => self.wr(r[0], false, self.d[r[1]] & 0xFF),
                _ => return Err(format!("bad fp/neon {w:#010x}").into()),
            },
        }
        Ok(())
    }

    fn exec_ctrl(
        &mut self,
        w: u32,
        r: [usize; 4],
        next: &mut u64,
    ) -> Result<Option<u16>, Box<dyn Error>> {
        let br_off = |bits: u32, sh: u32| {
            (self.pc as i64).wrapping_add(sext((w >> sh) & ((1 << bits) - 1), bits) * 4) as u64
        };
        if (w >> 26) == 5 || (w >> 26) == 37 {
            if (w >> 26) == 37 {
                self.x[30] = self.pc + 4;
            }
            *next = br_off(26, 0);
        } else if (w >> 24) == 84 {
            if self.cond_ok(w & 15) {
                *next = br_off(19, 5);
            }
        } else if (w >> 25) == 90 {
            if (((w >> 24) & 1) != 0) == (self.rd(r[0], false) != 0) {
                *next = br_off(19, 5);
            }
        } else if (w >> 23) == 428 {
            if ((w >> 21) & 3) == 1 {
                self.x[30] = self.pc + 4;
            }
            *next = self.rd(r[1], false);
        } else if (w >> 21) == 1697 {
            return Ok(Some(((w >> 5) & 0xFFFF) as u16));
        } else if (w >> 12) == 872_500 && (w & 255) == 95 {
            self.dit = ((w >> 8) & 15) != 0;
            if self.dit {
                self.dit_on += 1;
            } else {
                self.dit_off += 1;
            }
        } else if w != 0xD503_201F {
            return Err(format!("bad ctrl {w:#010x}").into());
        }
        Ok(None)
    }
}

fn disassemble_with_llvm_mc(words: &[u32]) -> Result<Vec<String>, Box<dyn Error>> {
    let mut input = String::new();
    for &w in words {
        let [b0, b1, b2, b3] = w.to_le_bytes();
        input.push_str(&format!("0x{b0:02x} 0x{b1:02x} 0x{b2:02x} 0x{b3:02x}\n"));
    }
    let mut child = Command::new("/usr/bin/llvm-mc")
        .args([
            "-triple=aarch64-unknown-linux-gnu",
            "-mattr=+dit,+dotprod,+crypto,+fp-armv8,+crc,+lse,+i8mm,+bf16,+sve2",
            "-disassemble",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut s) = child.stdin.take() {
        s.write_all(input.as_bytes())?;
    }
    let out = child.wait_with_output()?;
    assert!(out.status.success() && String::from_utf8(out.stderr)?.trim().is_empty());
    Ok(String::from_utf8(out.stdout)?
        .lines()
        .map(|l| l.trim().to_owned())
        .filter(|l| !l.is_empty() && !l.starts_with('.'))
        .collect())
}

fn verify_four_way_sub1mb(tag: &str, src: &str, min_val: i64) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(
        (&rep.kernel_canonical, &rep.jit_pre_pe_canonical),
        (&rep.jit_pre_pe_canonical, &rep.jit_post_pe_canonical)
    );
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(
        rep.aot_canonical
            .strip_prefix("int:")
            .ok_or("non-int")?
            .parse::<i64>()?
            >= min_val
    );
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.as_slice().is_empty());
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join(tag)))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.debug_bytes == 0 && extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&built.binary.path).output()?;
    assert!(out.status.success() && String::from_utf8(out.stdout)?.trim() == rep.aot_canonical);
    eprintln!(
        "[r9_pure_zed_be_arm64_full] {tag}: {} ({} B)",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

#[test]
fn arm64_full_modules_pass_dot_assign_format_hygiene_and_four_way_parity() -> TestRes {
    let mut zed_files: Vec<PathBuf> = fs::read_dir(arm64_full_dir())?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("zed"))
        .collect();
    zed_files.sort();
    assert!(zed_files.len() >= 18);

    for path in &zed_files {
        let src = fs::read_to_string(path)?;
        assert!(src.lines().count() <= 500, "{} > 500 LOC", path.display());
        assert!(
            src.lines().all(|l| l.chars().count() <= 110),
            "{} > 110 cols",
            path.display()
        );
        let mut interner = zed_intern::Interner::new();
        assert!(
            parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign)
                .errors
                .is_empty()
        );
        let f1 = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        let f2 =
            format_source_canonical_with_mode(FileId(0), &f1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(f1.formatted, f2.formatted);
        assert_eq!(f1.formatted, src, "formatting drift in {}", path.display());
    }

    let (lib_s, obj_s, mop_s, ct_s) = (
        load_linked_entry("lib.zed")?,
        load_linked_entry("obj_emit.zed")?,
        load_linked_entry("mop_verify.zed")?,
        load_linked_entry("ct_verify.zed")?,
    );
    let obj_m = "main() -> int { s = [0, 0, 0, 148, 192, 3, 95, 214]; r = [1, 2, 3, 4, 5, 6, 7, 8]; arm64_emit_elf64(s, r, [0], [8], [0], [1], [1000], [0]).len + arm64_emit_macho64(s, r, [0], [8], [0], [1], [1000], [0]).len }";
    let mop_m =
        "main() -> int { r = verify_meets([3596551104]); if r.ok then r.mop_count + 100 else 0 }";
    let ct_m = "main() -> int { c = verify_ct_dit([3573760351, 3573760095, 3596551104], 0); if c.ok then c.dit_enable_count * 100 + c.dit_disable_count else 0 }";
    let p_enc = swap_main(
        &lib_s,
        "main() -> int = verify_all_roundtrips() * 1000 + bench_o1_isa_dit(42);",
    );
    let p_ra = swap_main(&lib_s, "main() -> int = parity_regalloc_phi_probe();");
    let p_lo = swap_main(&lib_s, "main() -> int = parity_lower_ops_probe();");
    for (tag, src, min_val) in [
        ("arm64_full_enc_dec_isa", p_enc, 90_000i64),
        (
            "arm64_full_dual_obj_emit",
            format!("{obj_s}\n{obj_m}\n"),
            500,
        ),
        ("arm64_full_regalloc_phi", p_ra, 1603),
        ("arm64_full_lower_ops", p_lo, 1008),
        ("arm64_full_mop_meets", format!("{mop_s}\n{mop_m}\n"), 101),
        ("arm64_full_ct_dit_verify", format!("{ct_s}\n{ct_m}\n"), 101),
    ] {
        verify_four_way_sub1mb(tag, &src, min_val)?;
    }
    let full = verify_differential_with_mode(
        "arm64_full_composed_4way",
        &lib_s,
        &OracleConfig {
            strip_aot: false,
            ..OracleConfig::default()
        },
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        (&full.kernel_canonical, &full.jit_pre_pe_canonical),
        (&full.jit_pre_pe_canonical, &full.jit_post_pe_canonical)
    );
    assert_eq!(full.jit_post_pe_canonical, full.aot_canonical);
    assert!(
        full.aot_canonical
            .strip_prefix("int:")
            .ok_or("non-int")?
            .parse::<i64>()?
            >= 1_111_110_000
    );
    Ok(())
}

#[test]
fn arm64_full_encode_decode_llvm_mc_and_single_bit_flip_oracle() -> TestRes {
    let mut s = SuiteJit::compile()?;
    assert_eq!(s.i64("suite_verify_all_roundtrips", &[])?, 90);
    let words: Vec<u32> = s
        .ints("suite_emit_all_76_words", &[])?
        .into_iter()
        .map(|w| u32::try_from(w).map_err(|_| "u32".into()))
        .collect::<Result<_, Box<dyn Error>>>()?;
    let asm = disassemble_with_llvm_mc(&words)?;
    assert_eq!(asm.len(), 76);
    let joined = asm.join("\n");
    let mnemonics = concat!(
        "add sub mul madd sdiv udiv and orr eor lsl lsr asr csel cset mov movk ",
        "adr adrp ldr str ldur stur stp ldp fadd fsub fmul fdiv fsqrt fabs fneg ",
        "fmadd fcmp scvtf fcvtzs fmov clz rbit rev cnt addv umov tbl sdot pmull ",
        "b bl b.lt cbz cbnz br blr brk msr",
    );
    for mn in mnemonics.split_whitespace() {
        assert!(
            joined.contains(&format!("{mn}\t")),
            "llvm-mc missing `{mn}`"
        );
    }
    assert!(joined.contains("ret") && joined.contains("nop"));
    let (mut rej, mut exact) = (0usize, 0usize);
    for op_idx in [
        0usize, 5, 11, 13, 21, 23, 26, 28, 34, 38, 42, 46, 56, 59, 67, 68, 72, 74, 75,
    ] {
        let orig = words[op_idx];
        for bit in 0u32..32 {
            let fl = orig ^ (1u32 << bit);
            let res = s.i64("suite_probe_bitflip", &[OwnedWord::int(i64::from(fl))])?;
            if res < 0 {
                rej += 1;
            } else {
                assert_eq!(res as u32, fl);
                assert_ne!(res as u32, orig);
                exact += 1;
            }
        }
    }
    assert!(rej > 150 && exact > 50);
    Ok(())
}

#[test]
fn arm64_full_emits_verified_elf64_and_macho64_objects_and_disassembly() -> TestRes {
    let mut s = SuiteJit::compile()?;
    let elf = ints_to_u8(&s.ints("emit_suite_elf64", &[])?)?;
    let macho = ints_to_u8(&s.ints("emit_suite_macho64", &[])?)?;

    assert_eq!(&elf[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([elf[18], elf[19]]), 183);
    let es = inspect_elf_summary(&elf)?;
    assert!(es.text_bytes >= 512 && es.rodata_bytes >= 64 && es.symbol_count == 16);
    let elf_syms = list_elf_symbols(&elf)?;
    let req_syms = "zed_fn0 zed_fn8 zed_fn9 zed_rodata zed_rt_rc_inc zed_rt_rc_dec zed_rt_alloc zed_rt_closure_new";
    for req in req_syms.split_whitespace() {
        assert!(elf_syms.iter().any(|x| x == req));
    }
    assert!(
        inspect_elf64(&elf)?
            .undefined
            .iter()
            .any(|u| u == "zed_rt_rc_inc")
    );

    let tmp = TempDirGuard::new("objs")?;
    let (ep, mp) = (tmp.0.join("s.o"), tmp.0.join("m.o"));
    fs::write(&ep, &elf)?;
    fs::write(&mp, &macho)?;
    let re = cmd_stdout("/usr/bin/readelf", &["-W", "-h", "-S", "-s", "-r"], &ep)?;
    check_tokens(
        &re,
        "AArch64 .text .rodata .rela.text R_AARCH64_CALL26 R_AARCH64_JUMP26 R_AARCH64_ADR_PREL_PG_HI21 R_AARCH64_ADD_ABS_LO12_NC zed_rt_alloc zed_rt_closure_new",
        "readelf",
    );
    let od_args = ["-d", "-r", "--mattr=+dit,+dotprod,+crypto"];
    let od = cmd_stdout("/usr/bin/llvm-objdump", &od_args, &ep)?;
    check_tokens(
        &od,
        "<zed_fn0>: <zed_fn8>: <zed_fn9>: fmadd fsqrt adrp csel",
        "objdump",
    );
    assert!(
        (od.contains("msr\tDIT, #0x1") || od.contains("msr\tDIT, #1"))
            && (od.contains("msr\tDIT, #0x0") || od.contains("msr\tDIT, #0"))
    );
    let s8 = od.find("<zed_fn8>:").ok_or("missing zed_fn8")?;
    let f8 = &od[s8..s8 + od[s8..].find("<zed_fn9>:").unwrap_or(od.len() - s8)];
    for bad in ["\tsdiv\t", "\tudiv\t", "\tb.", "\tcbz\t", "\tcbnz\t"] {
        assert!(!f8.contains(bad), "@cryptosafe zed_fn8 had `{bad}`");
    }

    assert_eq!(
        (
            read_le_u32(&macho, 0)?,
            read_le_u32(&macho, 4)?,
            read_le_u32(&macho, 16)?
        ),
        (0xFEED_FACF, 0x0100_000C, 2)
    );
    let ms = inspect_elf_summary(&macho)?;
    assert_eq!(
        (ms.text_bytes, ms.rodata_bytes, ms.symbol_count),
        (es.text_bytes, es.rodata_bytes, 16)
    );
    let mo_syms = list_elf_symbols(&macho)?;
    for req in req_syms.split_whitespace() {
        assert!(mo_syms.iter().any(|x| x.trim_start_matches('_') == req));
    }
    let odm = cmd_stdout("/usr/bin/llvm-objdump", &od_args, &mp)?;
    check_tokens(
        &odm,
        "ARM64_RELOC_BRANCH26 ARM64_RELOC_PAGE21",
        "objdump Mach-O",
    );
    Ok(())
}

#[test]
fn arm64_full_behavioral_cpu_oracle_and_negative_verifiers() -> TestRes {
    let mut s = SuiteJit::compile()?;
    assert_eq!(s.i64("verify_negative_verifiers", &[])?, 12);

    s.bundle(0)?.check(
        0,
        &[
            (&[10, 3], 7),
            (&[3, 10], 7),
            (&[(-5i64) as u64, 9], 14),
            (&[42, 42], 0),
        ],
    )?;
    s.bundle(1)?.check1(
        0,
        &[(0, 1), (1, 1), (5, 120), (10, 3_628_800), (12, 479_001_600)],
    )?;
    s.bundle(2)?
        .check1(0, &[(0, 0), (1, 1), (2, 1), (10, 55), (20, 6765)])?;
    s.bundle(3)?.check(
        0,
        &[
            (&[0, 11, 22], 11_022),
            (&[1, 11, 22], 22_011),
            (&[2, 11, 22], 11_022),
            (&[7, 13, 97], 97_013),
        ],
    )?;
    s.bundle(6)?.check1(
        0,
        &[
            (0, 1001),
            (1, 2002),
            (2, 3003),
            (3, 4004),
            (4, 9999),
            ((-1i64) as u64, 9999),
        ],
    )?;
    s.bundle(9)?
        .check1(0, &[(0x8000_0000_0000_0001u64, 2), (16, 64), (0xFF, 64)])?;
    let b4 = s.bundle(4)?;
    for (a, b, e) in [(3.0f64, 4.0, 5.0f64), (5.0, 12.0, 13.0), (8.0, 15.0, 17.0)] {
        assert_eq!(b4.run_ret(0, &[], &[a, b])?.d0, e.to_bits());
    }
    let b5 = s.bundle(5)?;
    let (s1, s12) = (b5.run_ret(0, &[1, 1], &[])?, b5.run_ret(0, &[12, 1], &[])?);
    assert_eq!(
        (s1.x0, s12.x0, s1.peak_stack),
        (1, 479_001_600, s12.peak_stack)
    );
    let b7 = s.bundle(7)?;
    let (st, sf) = (
        b7.run_ret(0, &[1, 777, 999], &[])?,
        b7.run_ret(0, &[0, 777, 999], &[])?,
    );
    assert_eq!(
        (st.x0, sf.x0, st.dit_counts, st.steps),
        (777, 999, (1, 1, false), sf.steps)
    );
    assert!(st.wiped && sf.wiped && st.pc_trace == sf.pc_trace);
    let b8 = s.bundle(8)?;
    assert_eq!(b8.run_ret(0, &[100, 7], &[])?.x0 as i64, 14);
    assert_eq!(
        Arm64Cpu::new(&b8.code, &b8.ro, b8.hdr).run(0, &[10, 0], &[])?,
        ExecOutcome::Trap(101)
    );
    assert_eq!(
        Arm64Cpu::new(&b8.code, &b8.ro, b8.hdr).run(0, &[i64::MIN as u64, (-1i64) as u64], &[])?,
        ExecOutcome::Trap(102)
    );
    let b10 = s.bundle(10)?;
    b10.check1(b10.hdr as u64, &[(1, 55), (10, 145), ((-5i64) as u64, -5)])?;
    assert_eq!(s.i64("verify_adversarial_hardening", &[])?, 0x1_FFFF);
    assert_eq!(s.i64("suite_verify_cr4_sweep", &[])?, 0x3F_FFFF_FFFF);
    assert_eq!(s.i64("suite_verify_r8_sweep", &[])?, 0x3FF_FFFF);
    assert_eq!(s.bundle(12)?.run_ret(0, &[], &[])?.x0 as i64, 222);
    let wp = s.bundle(13)?.run_ret(0, &[], &[])?;
    assert_eq!((wp.x0, wp.x1), (7, 99));
    assert_eq!(s.bundle(14)?.run_ret(0, &[], &[])?.x0 as i64, 61);
    let b15 = s.bundle(15)?;
    assert_eq!(b15.run_ret(b15.hdr as u64, &[11, 22, 999], &[])?.x0, 1122);
    Ok(())
}
