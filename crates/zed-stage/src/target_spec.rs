//! Two-axis `HostSpec × TargetProfile` compiler specialization model (§10.0).
//!
//! Computes retained backends, scheduler mode, GPU pipelines, numeric representations,
//! and `S0` PE dead-code pruning bitmasks in `O(1)`/`O(k)` with zero heap allocation.

#![forbid(unsafe_code)]

use thiserror::Error;

/// Maximum number of target profiles in a single [`TargetProfileSet`].
pub const MAX_TARGET_PROFILES: usize = 16;

const FNV1A32_OFFSET_BASIS: u32 = 2_166_136_261;
const FNV1A32_PRIME: u32 = 16_777_619;

macro_rules! pub_bits {
    ($(($name:ident, $val:expr, $doc:expr)),+ $(,)?) => {
        $(#[doc = $doc] pub const $name: u32 = $val;)+
    };
}

macro_rules! spec_enum {
    ($doc:expr, $name:ident { $($v:ident = $n:expr => $vd:expr),+ $(,)? }) => {
        #[doc = $doc]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        #[repr(u32)]
        pub enum $name { $(#[doc = $vd] $v = $n,)+ }
    };
}

macro_rules! spec_struct {
    ($doc:expr, $name:ident { $($f:ident: $ty:ty => $fd:expr),+ $(,)? }) => {
        #[doc = $doc]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub struct $name { $(#[doc = $fd] pub $f: $ty,)+ }
    };
}

pub_bits! {
    (HOST_FEAT_SIMD, 1 << 0, "Host SIMD."), (HOST_FEAT_THREADS, 1 << 1, "Host OS threads."),
    (HOST_FEAT_MMAP, 1 << 2, "Host `mmap`."), (HOST_FEAT_NATIVE_LINKER, 1 << 3, "Host linker."),
    (HOST_FEAT_ALL, 0x0F, "All valid host capability bits."),
    (GPU_NONE, 0, "No GPU."), (GPU_VULKAN, 1 << 0, "Vulkan / SPIR-V."),
    (GPU_METAL, 1 << 1, "Apple Metal / MSL."), (GPU_WEBGPU, 1 << 2, "WebGPU / WGSL."),
    (GPU_CUDA, 1 << 3, "NVIDIA CUDA / PTX."), (GPU_ALL, 0x0F, "All valid GPU capability bits."),
    (NUM_I64, 1 << 0, "64-bit signed int."), (NUM_F64, 1 << 1, "IEEE-754 `f64`."),
    (NUM_BIGINT, 1 << 2, "Arbitrary-precision `BigInt`."), (NUM_DECIMAL, 1 << 3, "Decimal."),
    (NUM_F32, 1 << 4, "IEEE-754 `f32`."), (NUM_I32_ONLY, 1 << 5, "32-bit int embedded mode."),
    (NUM_ALL, 0x3F, "All valid numeric repr bits."),
    (BACKEND_X86_64, 1 << 0, "`x86_64` backend."), (BACKEND_AARCH64, 1 << 1, "`aarch64` backend."),
    (BACKEND_RISCV64, 1 << 2, "`riscv64` backend."), (BACKEND_RISCV32, 1 << 3, "`riscv32` backend."),
    (BACKEND_CORTEX_M, 1 << 4, "`cortex-m` backend."), (BACKEND_AVR, 1 << 5, "`avr` backend."),
    (BACKEND_WASM32, 1 << 6, "`wasm32` backend."), (BACKEND_ALL, 0x7F, "All 7 target backends."),
    (PRUNE_DESKTOP_LINKER, 1 << 0, "Strip desktop linker."), (PRUNE_GPU_PIPELINE, 1 << 1, "Strip GPU."),
    (PRUNE_MT_SCHEDULER, 1 << 2, "Elide MT scheduler."), (PRUNE_BIGINT_NUM, 1 << 3, "Elide BigInt."),
    (PRUNE_DECIMAL_NUM, 1 << 4, "Elide Decimal."), (PRUNE_F64_NUM, 1 << 5, "Elide f64."),
    (PRUNE_F32_NUM, 1 << 6, "Elide f32."), (PRUNE_HEAP_RC, 1 << 7, "Elide heap RC."),
    (PRUNE_NON_HOST_BACKENDS, 1 << 8, "Elide non-selected backends."),
}

spec_enum! { "Host operating system on which `zedc` executes.", HostOs {
    Linux = 0 => "Linux host.", MacOs = 1 => "macOS host.",
    Windows = 2 => "Windows host.", Wasi = 3 => "WASI WebAssembly host.",
}}
spec_enum! { "Host CPU/VM architecture for `zedc`.", HostArch {
    X86_64 = 0 => "x86-64 host.", Aarch64 = 1 => "ARM64 host.",
    Riscv64 = 2 => "RISC-V 64-bit host.", Wasm32 = 3 => "WebAssembly 32-bit host.",
}}
spec_enum! { "WebAssembly host execution contract for `zedc`.", HostWasmMode {
    None = 0 => "Native non-WebAssembly host.",
    WasiPreview2 = 1 => "WASI Preview 2 component host.",
    BrowserWasm = 2 => "Browser WebAssembly host.",
}}
spec_enum! { "Output instruction set architecture for compiled binaries.", TargetArch {
    X86_64 = 0 => "x86-64.", Aarch64 = 1 => "ARM64.", Riscv64 = 2 => "RISC-V 64-bit.",
    Riscv32 = 3 => "RISC-V 32-bit embedded.", CortexM = 4 => "ARM Cortex-M MCU.",
    Avr = 5 => "AVR MCU.", Wasm32 = 6 => "WebAssembly 32-bit.",
}}
spec_enum! { "Output calling convention and object ABI.", TargetAbi {
    SysV = 0 => "System V ELF.", Darwin = 1 => "Apple Darwin Mach-O.",
    Win64 = 2 => "Windows x64 PE/COFF.", Eabi = 3 => "Embedded EABI.",
    WasiP2 = 4 => "WASI Preview 2.", Freestanding = 5 => "Bare-metal freestanding.",
}}
spec_enum! { "Output operating system contract.", TargetOs {
    Linux = 0 => "Linux.", MacOs = 1 => "macOS.", Windows = 2 => "Windows.",
    Wasi = 3 => "WASI sandbox.", None = 4 => "Bare-metal (no OS).",
}}
spec_enum! { "Target concurrency / core count class.", CoreCount {
    SingleCore = 0 => "Single-core (elides work-stealing scheduler).",
    MultiCore = 1 => "Multi-core (retains work-stealing scheduler).",
}}
spec_enum! { "Target memory management mode.", AllocMode {
    HeapRc = 0 => "Full Perceus heap reference counting.",
    ArenaOnly = 1 => "Scoped arena-only allocation.",
    StaticNoAlloc = 2 => "Static/stack-only zero-heap mode.",
}}
spec_enum! { "Scheduler codegen mode selected by [`SpecializationPlan`].", SchedulerMode {
    ElidedSingleCore = 0 => "Single-core direct execution.",
    WorkStealingMultiCore = 1 => "Multi-core work-stealing scheduler.",
}}

spec_struct! { "Axis 1: platform on which the specialized `zedc` binary runs.", HostSpec {
    os: HostOs => "Host operating system.", arch: HostArch => "Host architecture.",
    wasm: HostWasmMode => "WebAssembly host mode.", features: u32 => "Bitmask of `HOST_FEAT_*`.",
}}
spec_struct! { "Axis 2: target profile for compiled program output.", TargetProfile {
    arch: TargetArch => "Output machine architecture.", abi: TargetAbi => "Output ABI.",
    os: TargetOs => "Output operating system.", cores: CoreCount => "Core count class.",
    gpu_caps: u32 => "Required GPU bitmask (`GPU_*`).",
    numeric_reprs: u32 => "Required numeric bitmask (`NUM_*`).",
    alloc_mode: AllocMode => "Output memory management mode.",
}}
spec_struct! { "Computed specialization plan for `(HostSpec, TargetProfileSet)`.", SpecializationPlan {
    retained_backends: u32 => "Retained `BACKEND_*`.", scheduler_mode: SchedulerMode => "Scheduler mode.",
    retained_gpu_backends: u32 => "Retained `GPU_*`.", retained_numerics: u32 => "Retained `NUM_*`.",
    needs_desktop_linker: bool => "Retains desktop linker.", needs_heap_rc: bool => "Retains heap RC.",
    prune_mask: u32 => "Exact `S0` PE dead-code pruning bitmask (`PRUNE_*`).",
}}

macro_rules! spec_err {
    ($($v:ident => $msg:expr),+ $(,)?) => {
        /// Validation error for [`HostSpec`], [`TargetProfile`], or [`TargetProfileSet`].
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
        pub enum TargetSpecError { $(#[doc = $msg] #[error($msg)] $v,)+ }
    };
}
spec_err! {
    InvalidHostSpec => "invalid host specification",
    UnknownCapabilityBit => "unknown capability bit in specification",
    InvalidTargetProfile => "invalid target architecture/ABI/OS combination",
    InvalidNumericReprs => "invalid numeric representation for target profile",
    InvalidTargetSetSize => "target profile set must contain 1..=16 profiles",
}

/// Fixed-capacity stack-allocated set of [`TargetProfile`]s (`0 B` heap).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetProfileSet {
    items: [TargetProfile; MAX_TARGET_PROFILES],
    len: usize,
}

impl TargetProfileSet {
    /// Constructs a validated [`TargetProfileSet`] from a slice of profiles.
    pub fn from_slice(profiles: &[TargetProfile]) -> Result<Self, TargetSpecError> {
        if profiles.is_empty() || profiles.len() > MAX_TARGET_PROFILES {
            return Err(TargetSpecError::InvalidTargetSetSize);
        }
        let mut items = [preset_target_mcu_avr(); MAX_TARGET_PROFILES];
        for (i, &p) in profiles.iter().enumerate() {
            validate_target_profile(p)?;
            items[i] = p;
        }
        Ok(Self {
            items,
            len: profiles.len(),
        })
    }

    /// Returns the active slice of validated target profiles.
    #[must_use]
    pub fn as_slice(&self) -> &[TargetProfile] {
        &self.items[..self.len]
    }
}

impl SpecializationPlan {
    /// Packs the plan into a deterministic 7-word canonical representation (`0 B` heap).
    #[must_use]
    pub const fn encode_canonical(&self) -> [u32; 7] {
        let flags = (self.needs_desktop_linker as u32) | ((self.needs_heap_rc as u32) << 1);
        [
            self.retained_backends,
            self.scheduler_mode as u32,
            self.retained_gpu_backends,
            self.retained_numerics,
            flags,
            self.prune_mask,
            self.canonical_fingerprint() as u32,
        ]
    }

    /// Computes a deterministic FNV-1a-32 fingerprint (zero-extended to `u64`) over all plan fields.
    #[must_use]
    pub const fn canonical_fingerprint(&self) -> u64 {
        let flags = (self.needs_desktop_linker as u32) | ((self.needs_heap_rc as u32) << 1);
        let h = fnv1a_u32(FNV1A32_OFFSET_BASIS, self.retained_backends);
        let h = fnv1a_u32(
            fnv1a_u32(h, self.scheduler_mode as u32),
            self.retained_gpu_backends,
        );
        fnv1a_u32(
            fnv1a_u32(fnv1a_u32(h, self.retained_numerics), flags),
            self.prune_mask,
        ) as u64
    }
}

const fn fnv1a_u32(mut h: u32, v: u32) -> u32 {
    let mut i = 0u32;
    while i < 4 {
        h = (h ^ ((v >> (i * 8)) & 0xFF)).wrapping_mul(FNV1A32_PRIME);
        i += 1;
    }
    h
}

const fn bit_if(cond: bool, bit: u32) -> u32 {
    if cond { bit } else { 0 }
}

const fn mk_tp(
    arch: TargetArch,
    abi: TargetAbi,
    os: TargetOs,
    cores: CoreCount,
    gpu_caps: u32,
    numeric_reprs: u32,
    alloc_mode: AllocMode,
) -> TargetProfile {
    TargetProfile {
        arch,
        abi,
        os,
        cores,
        gpu_caps,
        numeric_reprs,
        alloc_mode,
    }
}

/// Maps a [`TargetArch`] to its single `BACKEND_*` bit.
#[must_use]
pub const fn backend_bit_for_arch(arch: TargetArch) -> u32 {
    1u32 << (arch as u32)
}

/// Validates a [`HostSpec`] against two-axis consistency invariants.
pub const fn validate_host_spec(host: HostSpec) -> Result<(), TargetSpecError> {
    if (host.features & !HOST_FEAT_ALL) != 0 {
        return Err(TargetSpecError::UnknownCapabilityBit);
    }
    let is_wasi = matches!(host.os, HostOs::Wasi);
    let is_wasm = matches!(host.arch, HostArch::Wasm32);
    let has_mode = !matches!(host.wasm, HostWasmMode::None);
    if (is_wasi && (!is_wasm || !has_mode || (host.features & HOST_FEAT_NATIVE_LINKER) != 0))
        || (has_mode != is_wasm)
    {
        return Err(TargetSpecError::InvalidHostSpec);
    }
    Ok(())
}

/// Validates a [`TargetProfile`] against architecture, ABI, OS, GPU, and numeric invariants.
pub const fn validate_target_profile(t: TargetProfile) -> Result<(), TargetSpecError> {
    if (t.gpu_caps & !GPU_ALL) != 0 || (t.numeric_reprs & !NUM_ALL) != 0 {
        return Err(TargetSpecError::UnknownCapabilityBit);
    }
    if t.numeric_reprs == 0
        || (matches!(t.alloc_mode, AllocMode::StaticNoAlloc) && (t.numeric_reprs & NUM_BIGINT) != 0)
    {
        return Err(TargetSpecError::InvalidNumericReprs);
    }
    let ok = match t.arch {
        TargetArch::Avr => {
            matches!(t.os, TargetOs::None)
                && matches!(t.abi, TargetAbi::Freestanding)
                && matches!(t.cores, CoreCount::SingleCore)
                && t.gpu_caps == GPU_NONE
        }
        TargetArch::CortexM | TargetArch::Riscv32 => {
            matches!(t.os, TargetOs::None)
                && matches!(t.abi, TargetAbi::Eabi | TargetAbi::Freestanding)
        }
        TargetArch::Wasm32 => {
            matches!(t.os, TargetOs::Wasi | TargetOs::None)
                && matches!(t.abi, TargetAbi::WasiP2 | TargetAbi::Freestanding)
        }
        TargetArch::X86_64 | TargetArch::Aarch64 | TargetArch::Riscv64 => true,
    };
    if ok {
        Ok(())
    } else {
        Err(TargetSpecError::InvalidTargetProfile)
    }
}

const fn finalize_plan(
    retained_backends: u32,
    retained_gpu_backends: u32,
    retained_numerics: u32,
    any_mc: bool,
    needs_desktop_linker: bool,
    needs_heap_rc: bool,
) -> SpecializationPlan {
    let scheduler_mode = if any_mc {
        SchedulerMode::WorkStealingMultiCore
    } else {
        SchedulerMode::ElidedSingleCore
    };
    let prune_mask = bit_if(!needs_desktop_linker, PRUNE_DESKTOP_LINKER)
        | bit_if(retained_gpu_backends == GPU_NONE, PRUNE_GPU_PIPELINE)
        | bit_if(!any_mc, PRUNE_MT_SCHEDULER)
        | bit_if((retained_numerics & NUM_BIGINT) == 0, PRUNE_BIGINT_NUM)
        | bit_if((retained_numerics & NUM_DECIMAL) == 0, PRUNE_DECIMAL_NUM)
        | bit_if((retained_numerics & NUM_F64) == 0, PRUNE_F64_NUM)
        | bit_if((retained_numerics & NUM_F32) == 0, PRUNE_F32_NUM)
        | bit_if(!needs_heap_rc, PRUNE_HEAP_RC)
        | bit_if(retained_backends != BACKEND_ALL, PRUNE_NON_HOST_BACKENDS);
    SpecializationPlan {
        retained_backends,
        scheduler_mode,
        retained_gpu_backends,
        retained_numerics,
        needs_desktop_linker,
        needs_heap_rc,
        prune_mask,
    }
}

/// Computes the exact [`SpecializationPlan`] for a single `(host, target)` pair in `O(1)` (`0 B` heap).
pub const fn plan_for_target(
    host: HostSpec,
    t: TargetProfile,
) -> Result<SpecializationPlan, TargetSpecError> {
    if let Err(e) = validate_host_spec(host) {
        return Err(e);
    }
    if let Err(e) = validate_target_profile(t) {
        return Err(e);
    }
    let desk = matches!(t.os, TargetOs::Linux | TargetOs::MacOs | TargetOs::Windows);
    let (mc, rc) = (
        matches!(t.cores, CoreCount::MultiCore),
        matches!(t.alloc_mode, AllocMode::HeapRc),
    );
    Ok(finalize_plan(
        backend_bit_for_arch(t.arch),
        t.gpu_caps,
        t.numeric_reprs,
        mc,
        desk,
        rc,
    ))
}

/// Computes the exact [`SpecializationPlan`] for a non-empty slice of targets in `O(k)` (`0 B` heap).
pub fn plan_for_target_set(
    host: HostSpec,
    targets: &[TargetProfile],
) -> Result<SpecializationPlan, TargetSpecError> {
    validate_host_spec(host)?;
    if targets.is_empty() || targets.len() > MAX_TARGET_PROFILES {
        return Err(TargetSpecError::InvalidTargetSetSize);
    }
    let (mut b, mut gpu, mut num, mut mc, mut desk, mut rc) = (0, 0, 0, false, false, false);
    for &t in targets {
        validate_target_profile(t)?;
        b |= backend_bit_for_arch(t.arch);
        gpu |= t.gpu_caps;
        num |= t.numeric_reprs;
        mc |= matches!(t.cores, CoreCount::MultiCore);
        desk |= matches!(t.os, TargetOs::Linux | TargetOs::MacOs | TargetOs::Windows);
        rc |= matches!(t.alloc_mode, AllocMode::HeapRc);
    }
    Ok(finalize_plan(b, gpu, num, mc, desk, rc))
}

macro_rules! host_preset {
    ($doc:expr, $name:ident, $os:ident, $arch:ident, $wasm:ident, $feat:expr) => {
        #[doc = $doc]
        #[must_use]
        pub const fn $name() -> HostSpec {
            let (os, arch, wasm) = (HostOs::$os, HostArch::$arch, HostWasmMode::$wasm);
            HostSpec {
                os,
                arch,
                wasm,
                features: $feat,
            }
        }
    };
}

macro_rules! mcu_preset {
    ($doc:expr, $name:ident, $arch:ident, $abi:ident, $num:expr, $alloc:ident) => {
        #[doc = $doc]
        #[must_use]
        pub const fn $name() -> TargetProfile {
            use {CoreCount::SingleCore as S, TargetOs::None as N};
            mk_tp(
                TargetArch::$arch,
                TargetAbi::$abi,
                N,
                S,
                GPU_NONE,
                $num,
                AllocMode::$alloc,
            )
        }
    };
}

host_preset! { "Linux x86-64 host.", host_linux_x86_64, Linux, X86_64, None, HOST_FEAT_ALL }
host_preset! { "WASI P2 host.", host_wasi_wasm32, Wasi, Wasm32, WasiPreview2, HOST_FEAT_SIMD }
mcu_preset! {
    "Cortex-M MCU.", preset_target_mcu_cortex_m, CortexM, Eabi, NUM_I32_ONLY | NUM_I64, StaticNoAlloc
}
mcu_preset! { "AVR MCU.", preset_target_mcu_avr, Avr, Freestanding, NUM_I32_ONLY, StaticNoAlloc }
mcu_preset! { "RV32 MCU.", preset_target_mcu_rv32, Riscv32, Eabi, NUM_I32_ONLY | NUM_I64, ArenaOnly }

/// Canonical same-arch native target profile for `zedc-native-self`.
#[must_use]
pub const fn preset_target_native_self(host: HostSpec) -> TargetProfile {
    use {AllocMode::HeapRc, CoreCount::*, TargetAbi::*, TargetArch::*, TargetOs::*};
    let n = NUM_I64 | NUM_F64 | NUM_BIGINT | NUM_DECIMAL | NUM_F32;
    match host.os {
        HostOs::Linux => mk_tp(X86_64, SysV, Linux, MultiCore, GPU_VULKAN, n, HeapRc),
        HostOs::MacOs => mk_tp(Aarch64, Darwin, MacOs, MultiCore, GPU_METAL, n, HeapRc),
        HostOs::Windows => mk_tp(X86_64, Win64, Windows, MultiCore, GPU_VULKAN, n, HeapRc),
        HostOs::Wasi => mk_tp(Wasm32, WasiP2, Wasi, SingleCore, GPU_NONE, n, HeapRc),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use TargetSpecError as E;

    #[test]
    fn presets_unions_and_validation() -> Result<(), E> {
        use {AllocMode::HeapRc, CoreCount::MultiCore, TargetAbi::SysV, TargetArch as A};
        let (h, cm) = (host_linux_x86_64(), preset_target_mcu_cortex_m());
        let (avr, rv) = (preset_target_mcu_avr(), preset_target_mcu_rv32());
        let mcu = plan_for_target(h, cm)?;
        assert_eq!(mcu.retained_backends, BACKEND_CORTEX_M);
        assert_eq!(mcu.scheduler_mode, SchedulerMode::ElidedSingleCore);
        assert_eq!(mcu.encode_canonical()[5], mcu.prune_mask);
        let fp = plan_for_target(h, avr)?.canonical_fingerprint();
        assert_ne!(fp, plan_for_target(h, rv)?.canonical_fingerprint());
        for os in [HostOs::Linux, HostOs::MacOs, HostOs::Windows, HostOs::Wasi] {
            let hs = if matches!(os, HostOs::Wasi) {
                host_wasi_wasm32()
            } else {
                HostSpec { os, ..h }
            };
            assert!(plan_for_target(hs, preset_target_native_self(hs))?.needs_heap_rc);
        }
        let cpu = |a, n| mk_tp(a, SysV, TargetOs::Linux, MultiCore, GPU_NONE, n, HeapRc);
        let (c0, c1, c2) = (
            cpu(A::X86_64, NUM_ALL),
            cpu(A::Aarch64, NUM_I64),
            cpu(A::Riscv64, NUM_F64),
        );
        let set = TargetProfileSet::from_slice(&[c0, c1, c2])?;
        assert_eq!(
            plan_for_target_set(h, set.as_slice())?.prune_mask,
            PRUNE_GPU_PIPELINE | PRUNE_NON_HOST_BACKENDS
        );
        let wt = preset_target_native_self(host_wasi_wasm32());
        let mut all = [c0, c1, c2, rv, cm, avr, wt];
        all[0].gpu_caps = GPU_ALL;
        assert_eq!(plan_for_target_set(h, &all)?.prune_mask, 0);
        let bh = |mut x: HostSpec, f: fn(&mut HostSpec), e| {
            f(&mut x);
            assert_eq!(plan_for_target(x, avr), Err(e));
        };
        bh(h, |x| x.features = 1 << 30, E::UnknownCapabilityBit);
        bh(
            host_wasi_wasm32(),
            |x| x.arch = HostArch::X86_64,
            E::InvalidHostSpec,
        );
        bh(h, |x| x.arch = HostArch::Wasm32, E::InvalidHostSpec);
        let bt = |mut t: TargetProfile, f: fn(&mut TargetProfile), e| {
            f(&mut t);
            assert_eq!(plan_for_target(h, t), Err(e));
        };
        bt(avr, |t| t.gpu_caps = 1 << 20, E::UnknownCapabilityBit);
        bt(avr, |t| t.numeric_reprs = 0, E::InvalidNumericReprs);
        bt(
            avr,
            |t| t.numeric_reprs = NUM_BIGINT,
            E::InvalidNumericReprs,
        );
        bt(avr, |t| t.cores = MultiCore, E::InvalidTargetProfile);
        bt(cm, |t| t.os = TargetOs::Linux, E::InvalidTargetProfile);
        bt(wt, |t| t.abi = SysV, E::InvalidTargetProfile);
        let over = [avr; MAX_TARGET_PROFILES + 1];
        for s in [&[][..], &over[..]] {
            assert_eq!(
                TargetProfileSet::from_slice(s),
                Err(E::InvalidTargetSetSize)
            );
        }
        assert_eq!(plan_for_target_set(h, &[]), Err(E::InvalidTargetSetSize));
        Ok(())
    }
}
