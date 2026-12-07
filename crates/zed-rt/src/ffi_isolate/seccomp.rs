//! Deterministic Linux `seccomp-bpf` classic BPF compiler, full-program
//! structural bytecode verifier, and pure-Rust software evaluator
//! (`design/05-06 §7.2`).

#![forbid(unsafe_code)]

use super::config::IsolateConfig;
use super::error::IsolateFailure;

/// Framed BLAKE3 domain tag for [`CompiledSeccompFilter`].
pub const SECCOMP_HASH_DOMAIN: &str = "zed.rt.ffi_isolate.seccomp.v1";
/// Maximum classic BPF instruction count accepted by the Linux kernel (`BPF_MAXINSNS`).
pub const BPF_MAX_INSNS: usize = 4096;

/// Linux `AUDIT_ARCH_X86_64` (`EM_X86_64 | __AUDIT_ARCH_64BIT | __AUDIT_ARCH_LE`).
pub const AUDIT_ARCH_X86_64: u32 = 0xC000_003E;
/// Linux `AUDIT_ARCH_AARCH64` (`EM_AARCH64 | __AUDIT_ARCH_64BIT | __AUDIT_ARCH_LE`).
pub const AUDIT_ARCH_AARCH64: u32 = 0xC000_00B7;

/// `SECCOMP_RET_KILL_PROCESS` — immediately terminates offending process on arch spoofing.
pub const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
/// `SECCOMP_RET_ERRNO | EPERM (1)` — denies ptrace/process syscalls cleanly with `EPERM`.
pub const SECCOMP_RET_ERRNO_EPERM: u32 = 0x0005_0001;
/// `SECCOMP_RET_ERRNO | EACCES (13)` — denies network socket syscalls cleanly with `EACCES`.
pub const SECCOMP_RET_ERRNO_EACCES: u32 = 0x0005_000D;
/// `SECCOMP_RET_ALLOW` — permits non-denied syscalls.
pub const SECCOMP_RET_ALLOW: u32 = 0x7FFF_0000;

const BPF_LD_W_ABS: u16 = 0x20;
const BPF_JMP_JEQ_K: u16 = 0x15;
const BPF_JMP_JGE_K: u16 = 0x35;
const BPF_RET_K: u16 = 0x06;
const SECCOMP_DATA_NR_OFFSET: u32 = 0;
const SECCOMP_DATA_ARCH_OFFSET: u32 = 4;
/// Linux `x86_64` x32 ABI syscall marker bit (`__X32_SYSCALL_BIT`).
pub const X32_SYSCALL_BIT: u32 = 0x4000_0000;

/// Target CPU architecture for seccomp-bpf syscall numbers and `AUDIT_ARCH_*` checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SeccompArch {
    /// Linux `x86_64`.
    X86_64,
    /// Linux `aarch64`.
    Aarch64,
}

impl SeccompArch {
    /// Returns the host compile-time [`SeccompArch`].
    #[must_use]
    pub const fn host() -> Self {
        #[cfg(target_arch = "aarch64")]
        {
            Self::Aarch64
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            Self::X86_64
        }
    }

    /// Returns the Linux `AUDIT_ARCH_*` constant for this architecture.
    #[must_use]
    pub const fn audit_arch(self) -> u32 {
        match self {
            Self::X86_64 => AUDIT_ARCH_X86_64,
            Self::Aarch64 => AUDIT_ARCH_AARCH64,
        }
    }

    /// Stable discriminant tag for wire encoding and digests.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::X86_64 => 1,
            Self::Aarch64 => 2,
        }
    }

    /// Decodes a wire tag into [`SeccompArch`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::X86_64),
            2 => Some(Self::Aarch64),
            _ => None,
        }
    }

    const fn base_allowed_nrs(self) -> &'static [u32] {
        match self {
            // Strictly minimal Linux x86_64 allowlist (memory, IPC pipes, signals,
            // clock, Landlock-gated file ops, exit); default-denies ptrace, io_uring,
            // bpf, userfaultfd, kcmp, pidfd_*, mount/unshare, prctl, and all others.
            Self::X86_64 => &[
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24,
                25, 28, 32, 33, 35, 39, 60, 63, 72, 73, 74, 75, 77, 79, 89, 96, 97, 99, 102, 104,
                107, 108, 131, 186, 202, 204, 217, 218, 228, 230, 231, 234, 257, 258, 262, 263,
                264, 267, 269, 271, 273, 290, 292, 293, 302, 316, 318, 332, 334, 439,
            ],
            // Matching strictly minimal Linux aarch64 allowlist.
            Self::Aarch64 => &[
                17, 19, 23, 24, 25, 29, 32, 34, 35, 38, 46, 48, 56, 57, 59, 61, 62, 63, 64, 65, 66,
                67, 68, 73, 78, 79, 80, 82, 83, 93, 94, 96, 98, 99, 101, 113, 115, 123, 124, 131,
                132, 134, 135, 139, 160, 163, 169, 172, 174, 175, 176, 177, 178, 179, 214, 215,
                216, 222, 226, 233, 261, 276, 278, 291, 293, 439,
            ],
        }
    }

    const fn process_allowed_nrs(self) -> &'static [u32] {
        match self {
            // clone, fork, vfork, execve, wait4, waitid, execveat, clone3
            Self::X86_64 => &[56, 57, 58, 59, 61, 247, 322, 435],
            // waitid, clone, execve, wait4, execveat, clone3
            Self::Aarch64 => &[95, 220, 221, 260, 281, 435],
        }
    }

    const fn network_nrs(self) -> &'static [u32] {
        match self {
            // socket, connect, accept, sendto, recvfrom, sendmsg, recvmsg, shutdown, bind,
            // listen, getsockname, getpeername, socketpair, setsockopt, getsockopt,
            // accept4, recvmmsg, sendmmsg
            Self::X86_64 => &[
                41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 288, 299, 307,
            ],
            Self::Aarch64 => &[
                198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 242,
                243, 269,
            ],
        }
    }
}

/// Exact 8-byte Linux `struct sock_filter` classic BPF instruction (`<linux/filter.h>`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BpfInsn {
    /// BPF opcode (`BPF_LD_W_ABS`, `BPF_JMP_JEQ_K`, `BPF_JMP_JGE_K`, `BPF_RET_K`).
    pub code: u16,
    /// Relative jump offset on true branch.
    pub jt: u8,
    /// Relative jump offset on false branch.
    pub jf: u8,
    /// Immediate operand or load byte offset.
    pub k: u32,
}

const _: () = {
    assert!(std::mem::size_of::<BpfInsn>() == 8);
};

/// Compiled classic BPF `seccomp-bpf` syscall filter bytecode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledSeccompFilter {
    /// Architecture validated by the filter's opening `AUDIT_ARCH_*` check.
    pub arch: SeccompArch,
    /// Verified classic BPF instruction stream (`len <= BPF_MAX_INSNS`).
    pub insns: Vec<BpfInsn>,
    /// Framed BLAKE3 digest of this seccomp-bpf program.
    pub digest: [u8; 32],
}

/// Compiles a deterministic, kernel-valid strict-allowlist `seccomp-bpf` filter
/// enforcing `arch`, `x32` ABI rejection (`SECCOMP_RET_KILL_PROCESS` on `x86_64`),
/// `EACCES` network syscall denial when `!config.restrict.allow_network`, and
/// default `SECCOMP_RET_ERRNO_EPERM` for every non-allowlisted syscall.
pub fn compile_seccomp_filter(
    config: &IsolateConfig,
    arch: SeccompArch,
) -> Result<CompiledSeccompFilter, IsolateFailure> {
    config.validate()?;
    let mut allow_nrs: Vec<u32> = arch.base_allowed_nrs().to_vec();
    if config.restrict.allow_processes {
        allow_nrs.extend_from_slice(arch.process_allowed_nrs());
    }
    let deny_eacces: &[u32] = if config.restrict.allow_network {
        allow_nrs.extend_from_slice(arch.network_nrs());
        &[]
    } else {
        arch.network_nrs()
    };
    allow_nrs.sort_unstable();
    allow_nrs.dedup();

    let has_x32_guard = arch == SeccompArch::X86_64;
    let has_eacces = !deny_eacces.is_empty();
    let prefix = 4 + usize::from(has_x32_guard);
    let eperm_idx = prefix + deny_eacces.len() + allow_nrs.len();
    let allow_idx = eperm_idx + 1;
    let eacces_idx = allow_idx + 1;
    let kill_idx = eacces_idx + usize::from(has_eacces);
    let total_len = kill_idx + usize::from(has_x32_guard);

    let mut insns = Vec::with_capacity(total_len);
    insns.push(bpf_stmt(BPF_LD_W_ABS, SECCOMP_DATA_ARCH_OFFSET));
    insns.push(bpf_jump(BPF_JMP_JEQ_K, arch.audit_arch(), 1, 0));
    insns.push(bpf_stmt(BPF_RET_K, SECCOMP_RET_KILL_PROCESS));
    insns.push(bpf_stmt(BPF_LD_W_ABS, SECCOMP_DATA_NR_OFFSET));
    if has_x32_guard {
        push_cond_jump(&mut insns, BPF_JMP_JGE_K, X32_SYSCALL_BIT, kill_idx)?;
    }
    push_deny_jumps(&mut insns, deny_eacces, eacces_idx)?;
    push_deny_jumps(&mut insns, &allow_nrs, allow_idx)?;
    insns.push(bpf_stmt(BPF_RET_K, SECCOMP_RET_ERRNO_EPERM));
    insns.push(bpf_stmt(BPF_RET_K, SECCOMP_RET_ALLOW));
    if has_eacces {
        insns.push(bpf_stmt(BPF_RET_K, SECCOMP_RET_ERRNO_EACCES));
    }
    if has_x32_guard {
        insns.push(bpf_stmt(BPF_RET_K, SECCOMP_RET_KILL_PROCESS));
    }

    let digest = hash_seccomp_filter(arch, &insns);
    Ok(CompiledSeccompFilter {
        arch,
        insns,
        digest,
    })
}

/// Structurally verifies EVERY instruction (`0..insns.len()`) of a classic BPF seccomp program:
/// allowed opcodes, valid `seccomp_data` offsets, in-bounds forward `jt`/`jf` jump targets,
/// zero jump fields on non-jump ops, and terminal `BPF_RET_K`.
pub(super) fn verify_seccomp_bpf_program(insns: &[BpfInsn]) -> Result<(), IsolateFailure> {
    let len = insns.len();
    if len == 0 || len > BPF_MAX_INSNS {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("invalid seccomp BPF instruction count {len}"),
        });
    }
    for (idx, &ins) in insns.iter().enumerate() {
        match ins.code {
            BPF_LD_W_ABS => {
                if ins.jt != 0 || ins.jf != 0 {
                    return Err(IsolateFailure::ProtocolError {
                        detail: format!("non-zero jump fields on BPF_LD at pc {idx}"),
                    });
                }
                if ins.k != SECCOMP_DATA_NR_OFFSET && ins.k != SECCOMP_DATA_ARCH_OFFSET {
                    return Err(IsolateFailure::ProtocolError {
                        detail: format!("unsupported seccomp_data offset {}", ins.k),
                    });
                }
                if idx + 1 >= len {
                    return Err(IsolateFailure::ProtocolError {
                        detail: "seccomp BPF_LD falls off end of program".to_owned(),
                    });
                }
            }
            BPF_JMP_JEQ_K | BPF_JMP_JGE_K => {
                let t_dst = idx + 1 + usize::from(ins.jt);
                let f_dst = idx + 1 + usize::from(ins.jf);
                if t_dst >= len || f_dst >= len {
                    return Err(IsolateFailure::ProtocolError {
                        detail: format!("out-of-bounds BPF jump target at pc {idx}"),
                    });
                }
            }
            BPF_RET_K => {
                if ins.jt != 0 || ins.jf != 0 {
                    return Err(IsolateFailure::ProtocolError {
                        detail: format!("non-zero jump fields on BPF_RET at pc {idx}"),
                    });
                }
            }
            other => {
                return Err(IsolateFailure::ProtocolError {
                    detail: format!("unsupported BPF opcode 0x{other:04x} at pc {idx}"),
                });
            }
        }
    }
    if insns[len - 1].code != BPF_RET_K {
        return Err(IsolateFailure::ProtocolError {
            detail: "seccomp BPF program must terminate with BPF_RET".to_owned(),
        });
    }
    Ok(())
}

/// Structurally verifies EVERY instruction in `filter.insns` (`0..len`) and evaluates
/// `(arch, syscall_nr)` cleanly in pure Rust.
pub fn verify_and_eval_seccomp_bpf(
    filter: &CompiledSeccompFilter,
    arch: u32,
    syscall_nr: u32,
) -> Result<u32, IsolateFailure> {
    verify_seccomp_bpf_program(&filter.insns)?;
    let mut pc = 0usize;
    let mut acc = 0u32;
    loop {
        let ins = filter.insns[pc];
        match ins.code {
            BPF_LD_W_ABS => {
                acc = if ins.k == SECCOMP_DATA_NR_OFFSET {
                    syscall_nr
                } else {
                    arch
                };
                pc += 1;
            }
            BPF_JMP_JEQ_K => {
                let jump = if acc == ins.k {
                    usize::from(ins.jt)
                } else {
                    usize::from(ins.jf)
                };
                pc += 1 + jump;
            }
            BPF_JMP_JGE_K => {
                let jump = if acc >= ins.k {
                    usize::from(ins.jt)
                } else {
                    usize::from(ins.jf)
                };
                pc += 1 + jump;
            }
            _ => return Ok(ins.k),
        }
    }
}

pub(super) fn hash_seccomp_filter(arch: SeccompArch, insns: &[BpfInsn]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(SECCOMP_HASH_DOMAIN.as_bytes());
    h.update(&[0, arch.tag()]);
    h.update(&(insns.len() as u64).to_le_bytes());
    for ins in insns {
        h.update(&ins.code.to_le_bytes());
        h.update(&[ins.jt, ins.jf]);
        h.update(&ins.k.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

const fn bpf_stmt(code: u16, k: u32) -> BpfInsn {
    BpfInsn {
        code,
        jt: 0,
        jf: 0,
        k,
    }
}

const fn bpf_jump(code: u16, k: u32, jt: u8, jf: u8) -> BpfInsn {
    BpfInsn { code, jt, jf, k }
}

fn push_cond_jump(
    insns: &mut Vec<BpfInsn>,
    code: u16,
    k: u32,
    target_idx: usize,
) -> Result<(), IsolateFailure> {
    let dist = target_idx
        .checked_sub(insns.len() + 1)
        .and_then(|d| u8::try_from(d).ok());
    let Some(delta) = dist else {
        return Err(IsolateFailure::ProtocolError {
            detail: "seccomp BPF jump offset exceeds u8 range".to_owned(),
        });
    };
    insns.push(bpf_jump(code, k, delta, 0));
    Ok(())
}

pub(super) fn push_deny_jumps(
    insns: &mut Vec<BpfInsn>,
    nrs: &[u32],
    target_idx: usize,
) -> Result<(), IsolateFailure> {
    for &nr in nrs {
        push_cond_jump(insns, BPF_JMP_JEQ_K, nr, target_idx)?;
    }
    Ok(())
}
