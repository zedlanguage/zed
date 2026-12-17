//! PE-driven minimal-runtime static-syscall Linux ELF64 fast path (`Tier 0`).
//!
//! When S0 Partial Evaluation reduces a standalone entry function (`main(m: MainArgs)` or
//! zero-argument `main()`) to a finite sequence of constant `stdout`/`stderr` writes and a
//! constant exit code — with zero `@foreign` calls, zero heap allocations, zero dynamic
//! branches/loops/traps, and zero other port operations — this module emits a self-contained
//! static Linux ELF64 (`x86_64` or `aarch64`) directly via raw kernel syscalls (`SYS_write`
//! with `EINTR` + short-write retry loop and `SYS_exit_group`), eliminating `PT_INTERP`,
//! `libc.so.6`, `libgcc_s.so.1`, and `zed-rt` startup overhead.

#![forbid(unsafe_code)]

use std::collections::HashMap;

use zed_rt::{MainLimits, PortCaps};
use zed_zir::{ConstVal, NodeKind, PortOp, ValueId, ZirModule, ZirType};

use crate::abi_map::AtomTable;
use crate::obj_emit::AotOutputMode;

/// Default static Linux ELF64 load base (`0x400000`).
pub const STATIC_ELF_BASE_VA: u64 = 0x0040_0000;

/// File offset where `.text` begins (`64` B ELF header + `2 * 56` B program headers).
const CODE_FILE_OFF: u64 = 176;

/// Upper bound on total static `.rodata` payload so `disp32` and 32-bit `movz/movk` never overflow.
const MAX_STATIC_PAYLOAD_BYTES: usize = 16 * 1024 * 1024;

/// Target Linux architecture for [`emit_minimal_static_elf`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StaticElfArch {
    /// Linux `x86_64` (`e_machine = 62`, 4 KiB page alignment).
    X86_64,
    /// Linux `aarch64` (`e_machine = 183`, 64 KiB page alignment).
    Aarch64,
}

impl StaticElfArch {
    /// Returns the host Linux architecture when compiled for Linux `x86_64` or `aarch64`.
    #[must_use]
    pub const fn host_linux() -> Option<Self> {
        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            Some(Self::X86_64)
        } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
            Some(Self::Aarch64)
        } else {
            None
        }
    }

    const fn e_machine(self) -> u16 {
        match self {
            Self::X86_64 => 62,
            Self::Aarch64 => 183,
        }
    }

    const fn page_align(self) -> u64 {
        match self {
            Self::X86_64 => 0x1000,
            Self::Aarch64 => 0x1_0000,
        }
    }

    const fn write_stub_bytes(self) -> usize {
        match self {
            Self::X86_64 => 50,
            Self::Aarch64 => 64,
        }
    }
}

/// One constant byte write to Linux `stdout` (`fd = 1`) or `stderr` (`fd = 2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StaticWrite {
    /// Target POSIX file descriptor (`1` = stdout, `2` = stderr).
    pub fd: u32,
    /// Constant UTF-8 or raw byte payload.
    pub bytes: Vec<u8>,
}

/// Certified Tier-0 minimal static-syscall execution plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinimalStaticPlan {
    /// Ordered non-empty writes to `stdout`/`stderr`.
    pub writes: Vec<StaticWrite>,
    /// Process exit status (`0..=255`).
    pub exit_code: u8,
}

/// Fail-closed post-PE ZIR detector for Tier-0 minimal static-syscall Linux ELF64 emission.
///
/// Returns `None` (falling back to the normal Cranelift + LLD AOT pipeline) whenever any
/// dynamic argument read, non-constant value, non-stdout/stderr port, `@foreign` declaration,
/// uneliminated control flow, runtime resource limit, or missing capability grant is present.
#[must_use]
pub fn detect_minimal_static_plan(
    module: &ZirModule,
    atoms: &AtomTable,
    port_caps: &PortCaps,
    main_limits: &MainLimits,
    output_mode: AotOutputMode,
) -> Option<MinimalStaticPlan> {
    if !limits_allow_static_fast_path(main_limits)
        || !module.foreign_imports.is_empty()
        || !module.c_exports.is_empty()
        || !module.cpu_tiers.is_empty()
        || !module.tier_variants.is_empty()
    {
        return None;
    }
    let entry_fid = module.entry?;
    let fdef = module.funcs.get(entry_fid)?;
    let reg = module.regions.get(fdef.body)?;
    let cli_entry = match reg.params.len() {
        0 => false,
        1 => true,
        _ => return None,
    };

    let mut consts: HashMap<ValueId, &ConstVal> = HashMap::new();
    let mut writes: Vec<StaticWrite> = Vec::new();
    for &nid in &reg.nodes {
        let node = module.nodes.get(nid)?;
        match node.kind {
            NodeKind::Const(cid) => {
                let cv = module.consts.get(cid)?;
                let &out = module.node_outputs(nid)?.first()?;
                consts.insert(out, cv);
            }
            NodeKind::PortCall {
                port,
                op: PortOp::Push,
            } => {
                let fd = resolve_stdio_fd(port.0, atoms, port_caps)?;
                let inputs = module.node_inputs(nid)?;
                let payload_vid = *inputs.get(1)?;
                let payload = const_payload_bytes(consts.get(&payload_vid)?)?;
                push_write(&mut writes, fd, payload);
            }
            _ => return None,
        }
    }

    let ret_val = extract_value_result(module, &reg.results)?;
    let ret_const = *consts.get(&ret_val)?;
    let exit_code = apply_return_protocol(ret_const, cli_entry, output_mode, &mut writes)?;
    let total_bytes = writes
        .iter()
        .fold(0usize, |acc, w| acc.saturating_add(w.bytes.len()));
    if total_bytes > MAX_STATIC_PAYLOAD_BYTES || writes.len() > MAX_STATIC_PAYLOAD_BYTES {
        return None;
    }
    Some(MinimalStaticPlan { writes, exit_code })
}

fn limits_allow_static_fast_path(limits: &MainLimits) -> bool {
    limits.max_wall_ns.is_none() && limits.max_steps.is_none() && limits.max_heap_bytes.is_none()
}

fn resolve_stdio_fd(port_id: u32, atoms: &AtomTable, caps: &PortCaps) -> Option<u32> {
    if atoms.stderr_port != u32::MAX && port_id == atoms.stderr_port {
        return caps.stderr.then_some(2);
    }
    if atoms.log_port != u32::MAX && port_id == atoms.log_port {
        return None;
    }
    if atoms.stdout_port == u32::MAX
        || port_id == atoms.stdout_port
        || (atoms.stdio_port != u32::MAX && port_id == atoms.stdio_port)
    {
        return caps.stdout.then_some(1);
    }
    None
}

fn const_payload_bytes(cv: &ConstVal) -> Option<&[u8]> {
    match cv {
        ConstVal::Str(s) => Some(s.as_bytes()),
        ConstVal::Bytes(b) => Some(b.as_slice()),
        _ => None,
    }
}

fn push_write(writes: &mut Vec<StaticWrite>, fd: u32, payload: &[u8]) {
    if payload.is_empty() {
        return;
    }
    if let Some(last) = writes.last_mut()
        && last.fd == fd
    {
        last.bytes.extend_from_slice(payload);
        return;
    }
    writes.push(StaticWrite {
        fd,
        bytes: payload.to_vec(),
    });
}

fn extract_value_result(module: &ZirModule, results: &[ValueId]) -> Option<ValueId> {
    let mut found = None;
    for &vid in results {
        let is_state = module
            .edge_fact(vid)
            .is_some_and(|ef| matches!(ef.ty, ZirType::State(_)));
        if is_state {
            continue;
        }
        if found.is_some() {
            return None;
        }
        found = Some(vid);
    }
    found
}

fn apply_return_protocol(
    ret: &ConstVal,
    cli_entry: bool,
    output_mode: AotOutputMode,
    writes: &mut Vec<StaticWrite>,
) -> Option<u8> {
    if cli_entry {
        return const_exit_code(ret);
    }
    match output_mode {
        AotOutputMode::Silent => Some(0),
        AotOutputMode::ExitCode => const_exit_code(ret),
        AotOutputMode::PrintResult => {
            let line = format_canonical_scalar(ret)?;
            push_write(writes, 1, line.as_bytes());
            Some(0)
        }
    }
}

fn const_exit_code(ret: &ConstVal) -> Option<u8> {
    match ret {
        ConstVal::Unit => Some(0),
        ConstVal::Int(n) => n.to_i64().map(|v| (v as i32 & 0xff) as u8),
        ConstVal::Atom(_) => Some(1),
        _ => None,
    }
}

fn format_canonical_scalar(ret: &ConstVal) -> Option<String> {
    match ret {
        ConstVal::Unit => Some("unit\n".to_owned()),
        ConstVal::Bool(b) => Some(format!("bool:{b}\n")),
        ConstVal::Int(n) => Some(format!("int:{n}\n")),
        ConstVal::F64(f) => Some(format!("f64:0x{:016x}\n", f.to_bits())),
        ConstVal::Str(s) => format_canonical_ascii_str(s),
        _ => None,
    }
}

fn format_canonical_ascii_str(s: &str) -> Option<String> {
    if !s.is_ascii() {
        return None;
    }
    let mut out = String::with_capacity(s.len() + 7);
    out.push_str("str:\"");
    for &b in s.as_bytes() {
        match b {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\t' => out.push_str("\\t"),
            b'\r' => out.push_str("\\r"),
            b'\n' => out.push_str("\\n"),
            b'\0' => out.push_str("\\0"),
            0x20..=0x7e => out.push(b as char),
            _ => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{{{b:x}}}");
            }
        }
    }
    out.push_str("\"\n");
    Some(out)
}

/// Emits a self-contained, stripped, zero-dependency static Linux ELF64 executable
/// implementing `plan` for `arch` (`x86_64` or `aarch64`).
///
/// The image contains zero `PT_INTERP`, zero `DT_NEEDED`, zero `.debug_*`, zero symbols,
/// and a non-executable `PT_GNU_STACK`.
#[must_use]
pub fn emit_minimal_static_elf(plan: &MinimalStaticPlan, arch: StaticElfArch) -> Vec<u8> {
    try_emit_minimal_static_elf(plan, arch).unwrap_or_default()
}

fn try_emit_minimal_static_elf(plan: &MinimalStaticPlan, arch: StaticElfArch) -> Option<Vec<u8>> {
    let active: Vec<&StaticWrite> = plan
        .writes
        .iter()
        .filter(|w| {
            !w.bytes.is_empty()
                && u32::try_from(w.bytes.len()).is_ok()
                && (arch == StaticElfArch::X86_64 || u16::try_from(w.fd).is_ok())
        })
        .collect();
    let total_payload: usize = active
        .iter()
        .try_fold(0usize, |acc, w| acc.checked_add(w.bytes.len()))?;
    if active.len() > MAX_STATIC_PAYLOAD_BYTES
        || total_payload > MAX_STATIC_PAYLOAD_BYTES
        || active.iter().any(|w| w.fd > u32::from(u16::MAX))
    {
        return None;
    }
    let code_len = active.len() * arch.write_stub_bytes() + 12;
    let code_len_u64 = code_len as u64;
    let rodata_off = CODE_FILE_OFF + code_len_u64;
    let mut rodata = Vec::with_capacity(total_payload);
    let mut offsets = Vec::with_capacity(active.len());
    for w in &active {
        offsets.push((w.fd, rodata.len() as u64, w.bytes.len() as u32));
        rodata.extend_from_slice(&w.bytes);
    }
    let load_end = rodata_off + rodata.len() as u64;
    let shstrtab = b"\0.text\0.rodata\0.shstrtab\0";
    let shstr_off = load_end;
    let sh_off = (shstr_off + shstrtab.len() as u64 + 7) & !7;
    let total_cap = (sh_off + 4 * 64) as usize;

    let mut out = Vec::with_capacity(total_cap);
    emit_elf64_header(&mut out, arch, STATIC_ELF_BASE_VA + CODE_FILE_OFF, sh_off);
    emit_phdr(
        &mut out,
        1,
        5,
        [
            0,
            STATIC_ELF_BASE_VA,
            STATIC_ELF_BASE_VA,
            load_end,
            load_end,
            arch.page_align(),
        ],
    );
    emit_phdr(&mut out, 0x6474_e551, 6, [0, 0, 0, 0, 0, 16]);
    debug_assert_eq!(out.len() as u64, CODE_FILE_OFF);
    match arch {
        StaticElfArch::X86_64 => emit_x86_64_code(&mut out, &offsets, rodata_off, plan.exit_code),
        StaticElfArch::Aarch64 => emit_aarch64_code(&mut out, &offsets, rodata_off, plan.exit_code),
    }
    debug_assert_eq!(out.len() as u64, rodata_off);
    emit_static_tail(
        &mut out,
        &rodata,
        shstrtab,
        [code_len_u64, rodata_off, shstr_off, sh_off],
    )?;
    Some(out)
}

fn emit_static_tail(
    out: &mut Vec<u8>,
    rodata: &[u8],
    shstrtab: &[u8],
    layout: [u64; 4],
) -> Option<()> {
    let [code_len, rodata_off, shstr_off, sh_off] = layout;
    out.extend_from_slice(rodata);
    out.extend_from_slice(shstrtab);
    while u64::try_from(out.len()).ok()? < sh_off {
        out.push(0);
    }
    let rodata_va = STATIC_ELF_BASE_VA.checked_add(rodata_off)?;
    let (rlen, slen) = (
        u64::try_from(rodata.len()).ok()?,
        u64::try_from(shstrtab.len()).ok()?,
    );
    let text_va = STATIC_ELF_BASE_VA + CODE_FILE_OFF;
    for (name, ty, words, align) in [
        (0u32, 0u32, [0, 0, 0, 0], 0),
        (1, 1, [6, text_va, CODE_FILE_OFF, code_len], 16),
        (7, 1, [2, rodata_va, rodata_off, rlen], 1),
        (15, 3, [0, 0, shstr_off, slen], 1),
    ] {
        emit_shdr(out, name, ty, words, align);
    }
    Some(())
}

fn emit_x86_64_code(out: &mut Vec<u8>, writes: &[(u32, u64, u32)], rodata_off: u64, exit_code: u8) {
    for &(fd, rel_off, len) in writes {
        let cur_va = STATIC_ELF_BASE_VA + out.len() as u64;
        let payload_va = STATIC_ELF_BASE_VA + rodata_off + rel_off;
        let disp = (payload_va - (cur_va + 7)) as i32;
        out.extend_from_slice(&[0x4c, 0x8d, 0x25]);
        out.extend_from_slice(&disp.to_le_bytes());
        out.extend_from_slice(&[0x41, 0xbd]);
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&[0xb8, 0x01, 0x00, 0x00, 0x00]);
        out.push(0xbf);
        out.extend_from_slice(&fd.to_le_bytes());
        out.extend_from_slice(&[
            0x4c, 0x89, 0xe6, 0x4c, 0x89, 0xea, 0x0f, 0x05, 0x48, 0x83, 0xf8, 0xfc, 0x74, 0xe8,
            0x48, 0x85, 0xc0, 0x7e, 0x08, 0x49, 0x01, 0xc4, 0x49, 0x29, 0xc5, 0x75, 0xdb,
        ]);
    }
    out.extend_from_slice(&[0xb8, 0xe7, 0x00, 0x00, 0x00, 0xbf]);
    out.extend_from_slice(&u32::from(exit_code).to_le_bytes());
    out.extend_from_slice(&[0x0f, 0x05]);
}

fn emit_aarch64_code(
    out: &mut Vec<u8>,
    writes: &[(u32, u64, u32)],
    rodata_off: u64,
    exit_code: u8,
) {
    for &(fd, rel_off, len) in writes {
        let va = (STATIC_ELF_BASE_VA + rodata_off + rel_off) as u32;
        let fd_imm = fd;
        let words = [
            0xd280_0013 | ((va & 0xffff) << 5),
            0xf2a0_0013 | (((va >> 16) & 0xffff) << 5),
            0xd280_0014 | ((len & 0xffff) << 5),
            0xf2a0_0014 | (((len >> 16) & 0xffff) << 5),
            0xd280_0808,
            0xd280_0000 | (fd_imm << 5),
            0xaa13_03e1,
            0xaa14_03e2,
            0xd400_0001,
            0xb100_101f,
            0x54ff_ff40,
            0xf100_001f,
            0x5400_008d,
            0x8b00_0273,
            0xeb00_0294,
            0x54ff_fea1,
        ];
        for w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
    }
    for w in [
        0xd280_0bc8,
        0xd280_0000 | (u32::from(exit_code) << 5),
        0xd400_0001,
    ] {
        out.extend_from_slice(&w.to_le_bytes());
    }
}

fn emit_elf64_header(out: &mut Vec<u8>, arch: StaticElfArch, entry: u64, sh_off: u64) {
    out.extend_from_slice(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
    for v in [2u16, arch.e_machine()] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&1u32.to_le_bytes());
    for v in [entry, 64u64, sh_off] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&0u32.to_le_bytes());
    for v in [64u16, 56, 2, 64, 4, 3] {
        out.extend_from_slice(&v.to_le_bytes());
    }
}

fn emit_phdr(out: &mut Vec<u8>, p_type: u32, p_flags: u32, words: [u64; 6]) {
    out.extend_from_slice(&p_type.to_le_bytes());
    out.extend_from_slice(&p_flags.to_le_bytes());
    for w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
}

fn emit_shdr(out: &mut Vec<u8>, sh_name: u32, sh_type: u32, words: [u64; 4], align: u64) {
    out.extend_from_slice(&sh_name.to_le_bytes());
    out.extend_from_slice(&sh_type.to_le_bytes());
    for w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&align.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
}

#[cfg(test)]
#[path = "static_syscall_elf_tests.rs"]
mod tests;
