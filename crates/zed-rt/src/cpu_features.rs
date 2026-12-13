//! One-time startup host CPU ISA feature probe, `O(1)` atomic bitmask read,
//! and deterministic [`CpuFeatureOverride`] injection for cross-tier testing
//! (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.4`).
//!
//! Probes strictly by ISA capability bits (never CPU vendor strings) using
//! 100% safe standard-library detection macros so Intel and AMD CPUs share
//! feature bits transparently with `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

/// Environment variable honored once during standalone process startup to inject
/// a deterministic CPU feature mask for multi-tier AOT verification.
pub const CPU_FEATURE_OVERRIDE_ENV: &str = "ZED_CPU_FEATURE_MASK_OVERRIDE";

/// Bit 63 marks `HOST_CPU_FEATURES` as initialized (`0` = unprobed).
const INIT_BIT: u64 = 1 << 63;

/// Target-independent ISA capability bitmasks (mirrored verbatim in `zed-zir::cpu_feat`).
pub mod cpu_feat {
    /// x86-64 baseline SSE2.
    pub const SSE2: u64 = 1 << 0;
    /// x86-64 SSE4.1.
    pub const SSE41: u64 = 1 << 1;
    /// x86-64 SSE4.2.
    pub const SSE42: u64 = 1 << 2;
    /// x86-64 hardware `popcnt`.
    pub const POPCNT: u64 = 1 << 3;
    /// x86-64 hardware `lzcnt` (ABM).
    pub const LZCNT: u64 = 1 << 4;
    /// x86-64 BMI1 (`tzcnt`).
    pub const BMI1: u64 = 1 << 5;
    /// x86-64 BMI2 (`rorx`).
    pub const BMI2: u64 = 1 << 6;
    /// x86-64 AVX.
    pub const AVX: u64 = 1 << 7;
    /// x86-64 AVX2.
    pub const AVX2: u64 = 1 << 8;
    /// x86-64 FMA3.
    pub const FMA: u64 = 1 << 9;
    /// x86-64 AVX-512 Foundation.
    pub const AVX512F: u64 = 1 << 10;
    /// x86-64 AES-NI.
    pub const AES: u64 = 1 << 11;
    /// x86-64 SHA extensions.
    pub const SHA: u64 = 1 << 12;
    /// x86-64 carry-less multiply (`pclmulqdq`).
    pub const PCLMULQDQ: u64 = 1 << 13;
    /// ARM / AArch64 NEON / ASIMD.
    pub const NEON: u64 = 1 << 14;
    /// ARMv8 CRC32 extension.
    pub const ARM_CRC32: u64 = 1 << 15;
    /// ARMv8 AES crypto extension.
    pub const ARM_AES: u64 = 1 << 16;
    /// ARMv8 SHA2 crypto extension.
    pub const ARM_SHA2: u64 = 1 << 17;
    /// ARMv8 PMULL polynomial multiply.
    pub const ARM_PMULL: u64 = 1 << 18;
    /// ARMv8.2 DOTPROD.
    pub const ARM_DOTPROD: u64 = 1 << 19;
    /// WebAssembly SIMD128.
    pub const WASM_SIMD128: u64 = 1 << 20;
    /// RISC-V F/D hardware FPU.
    pub const RV_FPU: u64 = 1 << 21;
    /// RISC-V `Zbb` bit-manipulation extension.
    pub const RV_ZBB: u64 = 1 << 22;
    /// RISC-V `Zkt` data-independent timing extension.
    pub const RV_ZKT: u64 = 1 << 23;
    /// Active hardware Data-Independent Timing contract (DOIT/DIT/`Zkt`).
    pub const DIT_DOIT: u64 = 1 << 24;
    /// x86-64 SSSE3 (`pshufb`).
    pub const SSSE3: u64 = 1 << 25;
    /// x86-64 AVX-512 Byte and Word.
    pub const AVX512BW: u64 = 1 << 26;
    /// x86-64 AVX-512 Conflict Detection.
    pub const AVX512CD: u64 = 1 << 27;
    /// x86-64 AVX-512 Doubleword and Quadword.
    pub const AVX512DQ: u64 = 1 << 28;
    /// x86-64 AVX-512 Vector Length Extensions.
    pub const AVX512VL: u64 = 1 << 29;
    /// x86-64 AVX-512 VBMI (`vpermb`).
    pub const AVX512VBMI: u64 = 1 << 30;
    /// x86-64 AVX-512 VBMI2.
    pub const AVX512VBMI2: u64 = 1 << 31;
    /// x86-64 AVX-512 BITALG.
    pub const AVX512BITALG: u64 = 1 << 32;
    /// x86-64 AVX-512 VPOPCNTDQ.
    pub const AVX512VPOPCNTDQ: u64 = 1 << 33;
    /// x86-64 AVX-512 VNNI (`vpdpbusd`).
    pub const AVX512VNNI: u64 = 1 << 34;
    /// x86-64 AVX-512 IFMA.
    pub const AVX512IFMA: u64 = 1 << 35;
    /// x86-64 GFNI.
    pub const GFNI: u64 = 1 << 36;
    /// x86-64 VAES.
    pub const VAES: u64 = 1 << 37;
    /// x86-64 VPCLMULQDQ.
    pub const VPCLMULQDQ: u64 = 1 << 38;
    /// ARMv9 Scalable Vector Extension 2 (`SVE2`, 256-bit nominal EVL).
    pub const ARM_SVE2: u64 = 1 << 39;

    /// Composite mask for x86-64-v2+ (SSE2..SSE4.2 + POPCNT + PCLMULQDQ + AES).
    pub const X86_V2_PLUS: u64 = SSE2 | SSSE3 | SSE41 | SSE42 | POPCNT | PCLMULQDQ | AES;
    /// Composite mask for x86-64-v3 (psABI `v3` strictly includes `v2`, hence `SSSE3`).
    pub const X86_V3: u64 =
        SSE2 | SSSE3 | SSE41 | SSE42 | POPCNT | LZCNT | BMI1 | BMI2 | AVX | AVX2 | FMA;
    /// Composite mask for x86-64-v3+ (v3 + SSSE3 + PCLMULQDQ + AES, without SHA-NI).
    pub const X86_V3_PLUS: u64 = X86_V3 | SSSE3 | PCLMULQDQ | AES;
    /// Composite mask for x86-64-v4 (v3 + AVX-512F + AES-NI + PCLMULQDQ, without SHA-NI).
    pub const X86_V4: u64 = X86_V3 | AVX512F | AES | PCLMULQDQ;
    /// Composite mask for x86-64-v4+ (Ice Lake / Zen 4 / Zen 5).
    pub const X86_V4_PLUS: u64 = X86_V3_PLUS
        | AVX512F
        | AVX512BW
        | AVX512CD
        | AVX512DQ
        | AVX512VL
        | AVX512VBMI
        | AVX512VBMI2
        | AVX512BITALG
        | AVX512VPOPCNTDQ
        | AVX512VNNI
        | AVX512IFMA
        | GFNI
        | VAES
        | VPCLMULQDQ;
    /// Composite mask for x86-64 crypto tier (v3 + AES-NI + SHA + PCLMULQDQ).
    pub const X86_CRYPTO: u64 = X86_V3 | AES | SHA | PCLMULQDQ;
    /// Composite mask for AArch64 crypto tier.
    pub const AARCH64_CRYPTO: u64 = NEON | ARM_CRC32 | ARM_AES | ARM_SHA2 | ARM_PMULL | ARM_DOTPROD;
    /// Composite mask for AArch64 SVE2 tier (AArch64 crypto + ARMv9 SVE2).
    pub const AARCH64_SVE2: u64 = AARCH64_CRYPTO | ARM_SVE2;
}

static HOST_CPU_FEATURES: AtomicU64 = AtomicU64::new(0);
static ACTIVE_OVERRIDE_COUNT: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static THREAD_FEATURE_OVERRIDE: Cell<Option<u64>> = const { Cell::new(None) };
}

/// Parses an explicit feature-mask string (`0x...` hexadecimal or base-10 `u64`),
/// masking off the internal sentinel bit (`INIT_BIT`).
#[must_use]
pub fn parse_feature_mask_str(raw: &str) -> Option<u64> {
    let trimmed = raw.trim();
    let parsed = if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16).ok()?
    } else {
        trimmed.parse::<u64>().ok()?
    };
    Some(parsed & !INIT_BIT)
}

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
fn encode_feature_flags(flags: &[(bool, u64)]) -> u64 {
    let mut mask = 0u64;
    for &(present, bit) in flags {
        if present {
            mask |= bit;
        }
    }
    mask
}

#[cfg(target_arch = "x86_64")]
fn detect_x86_64_features() -> u64 {
    encode_feature_flags(&[
        (std::is_x86_feature_detected!("sse2"), cpu_feat::SSE2),
        (std::is_x86_feature_detected!("ssse3"), cpu_feat::SSSE3),
        (std::is_x86_feature_detected!("sse4.1"), cpu_feat::SSE41),
        (std::is_x86_feature_detected!("sse4.2"), cpu_feat::SSE42),
        (std::is_x86_feature_detected!("popcnt"), cpu_feat::POPCNT),
        (
            std::is_x86_feature_detected!("lzcnt") || std::is_x86_feature_detected!("abm"),
            cpu_feat::LZCNT,
        ),
        (std::is_x86_feature_detected!("bmi1"), cpu_feat::BMI1),
        (std::is_x86_feature_detected!("bmi2"), cpu_feat::BMI2),
        (std::is_x86_feature_detected!("avx"), cpu_feat::AVX),
        (std::is_x86_feature_detected!("avx2"), cpu_feat::AVX2),
        (std::is_x86_feature_detected!("fma"), cpu_feat::FMA),
        (std::is_x86_feature_detected!("avx512f"), cpu_feat::AVX512F),
        (
            std::is_x86_feature_detected!("avx512bw"),
            cpu_feat::AVX512BW,
        ),
        (
            std::is_x86_feature_detected!("avx512cd"),
            cpu_feat::AVX512CD,
        ),
        (
            std::is_x86_feature_detected!("avx512dq"),
            cpu_feat::AVX512DQ,
        ),
        (
            std::is_x86_feature_detected!("avx512vl"),
            cpu_feat::AVX512VL,
        ),
        (
            std::is_x86_feature_detected!("avx512vbmi"),
            cpu_feat::AVX512VBMI,
        ),
        (
            std::is_x86_feature_detected!("avx512vbmi2"),
            cpu_feat::AVX512VBMI2,
        ),
        (
            std::is_x86_feature_detected!("avx512bitalg"),
            cpu_feat::AVX512BITALG,
        ),
        (
            std::is_x86_feature_detected!("avx512vpopcntdq"),
            cpu_feat::AVX512VPOPCNTDQ,
        ),
        (
            std::is_x86_feature_detected!("avx512vnni"),
            cpu_feat::AVX512VNNI,
        ),
        (
            std::is_x86_feature_detected!("avx512ifma"),
            cpu_feat::AVX512IFMA,
        ),
        (std::is_x86_feature_detected!("gfni"), cpu_feat::GFNI),
        (std::is_x86_feature_detected!("vaes"), cpu_feat::VAES),
        (
            std::is_x86_feature_detected!("vpclmulqdq"),
            cpu_feat::VPCLMULQDQ,
        ),
        (std::is_x86_feature_detected!("aes"), cpu_feat::AES),
        (std::is_x86_feature_detected!("sha"), cpu_feat::SHA),
        (
            std::is_x86_feature_detected!("pclmulqdq"),
            cpu_feat::PCLMULQDQ,
        ),
    ])
}

#[cfg(target_arch = "aarch64")]
fn detect_aarch64_features() -> u64 {
    encode_feature_flags(&[
        (
            std::arch::is_aarch64_feature_detected!("neon"),
            cpu_feat::NEON,
        ),
        (
            std::arch::is_aarch64_feature_detected!("crc"),
            cpu_feat::ARM_CRC32,
        ),
        (
            std::arch::is_aarch64_feature_detected!("aes"),
            cpu_feat::ARM_AES,
        ),
        (
            std::arch::is_aarch64_feature_detected!("sha2"),
            cpu_feat::ARM_SHA2,
        ),
        (
            std::arch::is_aarch64_feature_detected!("pmull"),
            cpu_feat::ARM_PMULL,
        ),
        (
            std::arch::is_aarch64_feature_detected!("dotprod"),
            cpu_feat::ARM_DOTPROD,
        ),
        (
            std::arch::is_aarch64_feature_detected!("dit"),
            cpu_feat::DIT_DOIT,
        ),
        (
            std::arch::is_aarch64_feature_detected!("sve2"),
            cpu_feat::ARM_SVE2,
        ),
    ])
}

/// Probes native host ISA capability bits strictly by hardware feature flags
/// (never CPU vendor strings).
#[must_use]
pub fn detect_native_host_features() -> u64 {
    #[cfg(target_arch = "x86_64")]
    let mask = detect_x86_64_features();
    #[cfg(target_arch = "aarch64")]
    let mask = detect_aarch64_features();
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    let mask = 0u64;
    mask & !INIT_BIT
}

fn resolve_host_mask_with_env(env_val: Option<&str>) -> u64 {
    env_val
        .and_then(parse_feature_mask_str)
        .unwrap_or_else(detect_native_host_features)
}

#[cold]
fn init_host_cpu_features() -> u64 {
    let env_val = std::env::var(CPU_FEATURE_OVERRIDE_ENV).ok();
    let probed = resolve_host_mask_with_env(env_val.as_deref());
    let encoded = probed | INIT_BIT;
    let _ = HOST_CPU_FEATURES.compare_exchange(0, encoded, Ordering::Release, Ordering::Acquire);
    HOST_CPU_FEATURES.load(Ordering::Acquire) & !INIT_BIT
}

/// Probes host hardware features once at startup and returns the immutable bitmask.
#[inline]
#[must_use]
pub fn host_cpu_feature_mask() -> u64 {
    let cached = HOST_CPU_FEATURES.load(Ordering::Acquire);
    if cached != 0 {
        cached & !INIT_BIT
    } else {
        init_host_cpu_features()
    }
}

/// Returns the active CPU feature bitmask in `O(1)` (honoring any thread-local
/// [`CpuFeatureOverride`] guard for deterministic cross-tier testing).
#[inline]
#[must_use]
pub fn active_cpu_feature_mask() -> u64 {
    if ACTIVE_OVERRIDE_COUNT.load(Ordering::Relaxed) != 0
        && let Some(ov) = THREAD_FEATURE_OVERRIDE.with(Cell::get)
    {
        return ov;
    }
    host_cpu_feature_mask()
}

/// Selects the highest-priority tier index in `tier_req_masks` whose required
/// feature bits are all present in `host_mask`, always falling back to index `0`.
#[inline]
#[must_use]
pub fn select_tier_index(host_mask: u64, tier_req_masks: &[u64]) -> usize {
    for (idx, &req) in tier_req_masks.iter().enumerate().rev() {
        if (host_mask & req) == req {
            return idx;
        }
    }
    0
}

/// RAII deterministic feature-mask injection guard for single-host multi-tier
/// testing and 4-way differential oracle verification (`design/05-04 §5b.4(3)`).
#[derive(Debug)]
pub struct CpuFeatureOverride {
    prev: Option<u64>,
}

impl CpuFeatureOverride {
    /// Installs `mask` as the active CPU feature mask on the current thread
    /// until this guard is dropped.
    #[must_use]
    pub fn scoped(mask: u64) -> Self {
        let clean = mask & !INIT_BIT;
        ACTIVE_OVERRIDE_COUNT.fetch_add(1, Ordering::AcqRel);
        let prev = THREAD_FEATURE_OVERRIDE.with(|c| c.replace(Some(clean)));
        Self { prev }
    }

    /// Formats `(env_key, env_value)` to inject `mask` into a standalone AOT ELF child process.
    #[must_use]
    pub fn env_pair(mask: u64) -> (&'static str, String) {
        (CPU_FEATURE_OVERRIDE_ENV, format!("{:#x}", mask & !INIT_BIT))
    }
}

impl Drop for CpuFeatureOverride {
    fn drop(&mut self) {
        THREAD_FEATURE_OVERRIDE.with(|c| c.set(self.prev));
        ACTIVE_OVERRIDE_COUNT.fetch_sub(1, Ordering::AcqRel);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cpu_features_probe_override_and_tier_select() {
        let host = host_cpu_feature_mask();
        assert_eq!(active_cpu_feature_mask(), host);
        assert_eq!(crate::abi::zed_rt_cpu_features_mask(), host);
        assert_eq!(resolve_host_mask_with_env(Some("0x3ff")), 0x3ff);
        assert_eq!(resolve_host_mask_with_env(Some("1023")), 1023);
        assert_eq!(
            resolve_host_mask_with_env(Some("not_a_mask")),
            detect_native_host_features()
        );
        assert_eq!(
            resolve_host_mask_with_env(None),
            detect_native_host_features()
        );
        assert_eq!(parse_feature_mask_str("0x3ff"), Some(0x3ff));
        assert_eq!(parse_feature_mask_str("1023"), Some(1023));
        assert_eq!(parse_feature_mask_str("not_a_mask"), None);
        assert_eq!(
            CpuFeatureOverride::env_pair(cpu_feat::X86_V3),
            (CPU_FEATURE_OVERRIDE_ENV, format!("{:#x}", cpu_feat::X86_V3))
        );
        {
            let _g1 = CpuFeatureOverride::scoped(cpu_feat::SSE2);
            assert_eq!(active_cpu_feature_mask(), cpu_feat::SSE2);
            {
                let _g2 = CpuFeatureOverride::scoped(cpu_feat::X86_V3);
                assert_eq!(active_cpu_feature_mask(), cpu_feat::X86_V3);
            }
            assert_eq!(active_cpu_feature_mask(), cpu_feat::SSE2);
        }
        assert_eq!(active_cpu_feature_mask(), host);
        let masks = [cpu_feat::SSE2, cpu_feat::X86_V3, cpu_feat::X86_V4];
        assert_eq!(select_tier_index(0, &masks), 0);
        assert_eq!(select_tier_index(cpu_feat::SSE2, &masks), 0);
        assert_eq!(select_tier_index(cpu_feat::X86_V3, &masks), 1);
        assert_eq!(select_tier_index(cpu_feat::X86_V4, &masks), 2);
    }
}
