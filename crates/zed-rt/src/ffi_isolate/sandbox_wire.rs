//! Compact self-checked binary wire codec for [`super::CompiledSandboxPolicy`]
//! shipped over the isolated worker `Init` handshake.

#![forbid(unsafe_code)]

use super::config::{SandboxEnforcement, validate_restrict_path};
use super::error::IsolateFailure;
use super::sandbox::{
    CompiledLandlockPlan, CompiledSandboxPolicy, LANDLOCK_MAX_ABI, LandlockNetRule,
    LandlockPathRule, POLICY_HASH_DOMAIN, hash_landlock_plan,
};
use super::seccomp::{
    BPF_MAX_INSNS, BpfInsn, CompiledSeccompFilter, SeccompArch, hash_seccomp_filter,
    verify_seccomp_bpf_program,
};

const MAX_POLICY_RULES: usize = 4096;

/// Encodes `policy` into a compact deterministic binary buffer for the child `Init` handshake.
#[must_use]
pub fn encode_sandbox_policy_bytes(policy: &CompiledSandboxPolicy) -> Vec<u8> {
    let mut out = Vec::with_capacity(128 + policy.seccomp.insns.len() * 8);
    out.push(u8::from(policy.dumpable_zero));
    out.push(policy.enforcement.tag());
    out.push(policy.seccomp.arch.tag());
    out.push(0);
    out.extend_from_slice(&policy.rlimit_as.to_le_bytes());
    out.extend_from_slice(&policy.rlimit_cpu.to_le_bytes());
    out.extend_from_slice(&policy.landlock.abi.to_le_bytes());
    out.extend_from_slice(&policy.landlock.handled_access_fs.to_le_bytes());
    out.extend_from_slice(&policy.landlock.handled_access_net.to_le_bytes());
    out.extend_from_slice(&policy.landlock.scoped.to_le_bytes());
    out.extend_from_slice(&(policy.landlock.path_rules.len() as u32).to_le_bytes());
    for r in &policy.landlock.path_rules {
        out.extend_from_slice(&(r.path.len() as u32).to_le_bytes());
        out.extend_from_slice(r.path.as_bytes());
        out.extend_from_slice(&r.access_fs.to_le_bytes());
    }
    out.extend_from_slice(&(policy.landlock.net_port_rules.len() as u32).to_le_bytes());
    for nr in &policy.landlock.net_port_rules {
        out.extend_from_slice(&nr.port.to_le_bytes());
        out.extend_from_slice(&nr.access_net.to_le_bytes());
    }
    out.extend_from_slice(&(policy.seccomp.insns.len() as u32).to_le_bytes());
    for ins in &policy.seccomp.insns {
        out.extend_from_slice(&ins.code.to_le_bytes());
        out.push(ins.jt);
        out.push(ins.jf);
        out.extend_from_slice(&ins.k.to_le_bytes());
    }
    out
}

/// Decodes a binary [`CompiledSandboxPolicy`] buffer, failing closed on truncation or bad tags.
pub fn decode_sandbox_policy_bytes(bytes: &[u8]) -> Result<CompiledSandboxPolicy, IsolateFailure> {
    let mut cur = 0usize;
    let dumpable_byte = read_u8(bytes, &mut cur)?;
    if dumpable_byte > 1 {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("invalid dumpable flag byte {dumpable_byte}"),
        });
    }
    let dumpable_zero = dumpable_byte == 1;
    let enf_tag = read_u8(bytes, &mut cur)?;
    let enforcement =
        SandboxEnforcement::from_tag(enf_tag).ok_or_else(|| IsolateFailure::ProtocolError {
            detail: format!("invalid enforcement tag {enf_tag}"),
        })?;
    let arch_tag = read_u8(bytes, &mut cur)?;
    let arch = SeccompArch::from_tag(arch_tag).ok_or_else(|| IsolateFailure::ProtocolError {
        detail: format!("invalid seccomp arch tag {arch_tag}"),
    })?;
    if read_u8(bytes, &mut cur)? != 0 {
        return Err(IsolateFailure::ProtocolError {
            detail: "non-zero reserved header byte in CompiledSandboxPolicy".to_owned(),
        });
    }
    let rlimit_as = read_u64(bytes, &mut cur)?;
    let rlimit_cpu = read_u64(bytes, &mut cur)?;
    let landlock = decode_landlock_section(bytes, &mut cur)?;
    let seccomp = decode_seccomp_section(bytes, &mut cur, arch)?;
    if cur != bytes.len() {
        return Err(IsolateFailure::ProtocolError {
            detail: "trailing bytes in CompiledSandboxPolicy".to_owned(),
        });
    }
    let mut h = blake3::Hasher::new();
    h.update(POLICY_HASH_DOMAIN.as_bytes());
    h.update(&[0, u8::from(dumpable_zero), enforcement.tag()]);
    h.update(&rlimit_as.to_le_bytes());
    h.update(&rlimit_cpu.to_le_bytes());
    h.update(&landlock.digest);
    h.update(&seccomp.digest);
    Ok(CompiledSandboxPolicy {
        dumpable_zero,
        rlimit_as,
        rlimit_cpu,
        enforcement,
        landlock,
        seccomp,
        policy_digest: *h.finalize().as_bytes(),
    })
}

fn decode_landlock_section(
    bytes: &[u8],
    cur: &mut usize,
) -> Result<CompiledLandlockPlan, IsolateFailure> {
    let abi = read_u32(bytes, cur)?;
    if abi > LANDLOCK_MAX_ABI {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("unsupported Landlock ABI {abi} exceeds {LANDLOCK_MAX_ABI}"),
        });
    }
    let handled_access_fs = read_u64(bytes, cur)?;
    let handled_access_net = read_u64(bytes, cur)?;
    let scoped = read_u64(bytes, cur)?;
    let path_count = read_u32(bytes, cur)? as usize;
    if path_count > MAX_POLICY_RULES {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("Landlock path rule count {path_count} exceeds {MAX_POLICY_RULES}"),
        });
    }
    let mut path_rules = Vec::with_capacity(path_count);
    for _ in 0..path_count {
        let plen = read_u32(bytes, cur)? as usize;
        let pslice = read_slice(bytes, cur, plen)?;
        let Ok(path) = std::str::from_utf8(pslice) else {
            return Err(IsolateFailure::ProtocolError {
                detail: "non-UTF-8 path in CompiledSandboxPolicy".to_owned(),
            });
        };
        validate_restrict_path("landlock.path", path)?;
        let access_fs = read_u64(bytes, cur)?;
        path_rules.push(LandlockPathRule {
            path: path.to_owned(),
            access_fs,
        });
    }
    let net_count = read_u32(bytes, cur)? as usize;
    if net_count > MAX_POLICY_RULES {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("Landlock net rule count {net_count} exceeds {MAX_POLICY_RULES}"),
        });
    }
    let mut net_port_rules = Vec::with_capacity(net_count);
    for _ in 0..net_count {
        let port = read_u16(bytes, cur)?;
        if port == 0 {
            return Err(IsolateFailure::ProtocolError {
                detail: "TCP port 0 is forbidden in decoded CompiledSandboxPolicy".to_owned(),
            });
        }
        let access_net = read_u64(bytes, cur)?;
        net_port_rules.push(LandlockNetRule { port, access_net });
    }
    let digest = hash_landlock_plan(
        abi,
        handled_access_fs,
        handled_access_net,
        scoped,
        &path_rules,
        &net_port_rules,
    );
    Ok(CompiledLandlockPlan {
        abi,
        handled_access_fs,
        handled_access_net,
        scoped,
        path_rules,
        net_port_rules,
        digest,
    })
}

fn decode_seccomp_section(
    bytes: &[u8],
    cur: &mut usize,
    arch: SeccompArch,
) -> Result<CompiledSeccompFilter, IsolateFailure> {
    let insn_count = read_u32(bytes, cur)? as usize;
    if insn_count == 0 || insn_count > BPF_MAX_INSNS {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("invalid BPF instruction count {insn_count}"),
        });
    }
    let mut insns = Vec::with_capacity(insn_count);
    for _ in 0..insn_count {
        let code = read_u16(bytes, cur)?;
        let jt = read_u8(bytes, cur)?;
        let jf = read_u8(bytes, cur)?;
        let k = read_u32(bytes, cur)?;
        insns.push(BpfInsn { code, jt, jf, k });
    }
    verify_seccomp_bpf_program(&insns)?;
    let digest = hash_seccomp_filter(arch, &insns);
    Ok(CompiledSeccompFilter {
        arch,
        insns,
        digest,
    })
}

fn read_slice<'a>(bytes: &'a [u8], cur: &mut usize, n: usize) -> Result<&'a [u8], IsolateFailure> {
    if n > bytes.len().saturating_sub(*cur) {
        return Err(IsolateFailure::ProtocolError {
            detail: "truncated CompiledSandboxPolicy buffer".to_owned(),
        });
    }
    let end = *cur + n;
    let s = &bytes[*cur..end];
    *cur = end;
    Ok(s)
}

fn read_u8(bytes: &[u8], cur: &mut usize) -> Result<u8, IsolateFailure> {
    Ok(read_slice(bytes, cur, 1)?[0])
}

fn read_u16(bytes: &[u8], cur: &mut usize) -> Result<u16, IsolateFailure> {
    let s = read_slice(bytes, cur, 2)?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}

fn read_u32(bytes: &[u8], cur: &mut usize) -> Result<u32, IsolateFailure> {
    let s = read_slice(bytes, cur, 4)?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn read_u64(bytes: &[u8], cur: &mut usize) -> Result<u64, IsolateFailure> {
    let s = read_slice(bytes, cur, 8)?;
    Ok(u64::from_le_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}
