//! Lemire x86-64 real-hardware microarchitecture tier follow-ups (`docs/TODO.md` §6.1):
//!
//! 1. `--cpu-tiers=multi` expands to `baseline,v3+,v4+` (`128/256/512`-bit), `v4+` is the
//!    sole 512-bit auto-vectorization target, and bare Skylake-X `v4` / `AVX512F` hosts run
//!    256-bit vectors (no 512-bit downclocking) — in Rust and in the pure-Zed selfhost mirror.
//! 2. `simd.swizzle_u8x16` (`pshufb`) is gated on `SSSE3` (never the `SSE41` proxy), while
//!    every psABI composite tier (`v2+`, `v3`, `v3+`, `crypto`, `v4`, `v4+`) carries `SSSE3`.
//! 3. The pure-Zed x86-64 backend encodes EVEX opmask predication (`aaa`, `{z}`) orthogonally
//!    to the `LL` lane width with `decode(encode(i)) == i`, an independent Rust byte oracle,
//!    an `llvm-mc` oracle, and a 4-way differential parity run (`zed-kernel == Pre-PE JIT ==
//!    Post-PE JIT == stripped AOT ELF < 1 MB`); Skylake-X accepts masked 128/256-bit EVEX
//!    but rejects 512-bit ZMM.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::intrinsics::{TargetIntrinsicLowering, target_intrinsic_lowering};
use zed_codegen::quant_simd::{LutQuantFormat, QuantKernelOp};
use zed_codegen::ssa_vec_backends::quant_isa_gate_ok;
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig, SyntaxMode,
    link_workspace_to_source, load_workspace_from_file, parse_cpu_tiers_flag, run_workspace_jit,
    verify_differential_with_mode,
};
use zed_opt::simd_target_for_tier;
use zed_zir::IntrinsicId;
use zed_zir::intrinsics::cpu_feat;
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch, required_feature_mask};

#[path = "lemire/x64_evex.rs"]
mod x64_evex;

pub(crate) type TestRes = Result<(), Box<dyn std::error::Error>>;

static SEQ: AtomicU64 = AtomicU64::new(0);

/// Bare Skylake-X host mask: `v4` (`AVX512F`) + `AVX512{BW,CD,DQ,VL}` + `SSSE3`, no VBMI/VNNI/GFNI.
const SKX: u64 = cpu_feat::X86_V4
    | cpu_feat::X86_V3_PLUS
    | cpu_feat::AVX512BW
    | cpu_feat::AVX512CD
    | cpu_feat::AVX512DQ
    | cpu_feat::AVX512VL;

/// Self-cleaning temporary Zed package staged from repository sources.
pub(crate) struct Staged(PathBuf);

impl Staged {
    /// Copies every `.zed` file under each `(src_dir, dst_prefix)` plus `entry_src` as `entry.zed`.
    pub(crate) fn new(
        tag: &str,
        dirs: &[(PathBuf, &str)],
        entry_src: &str,
    ) -> Result<(Self, PathBuf), Box<dyn Error>> {
        let seq = SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-lemire-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        for (dir, prefix) in dirs {
            for src in zed_files(dir)? {
                let dst = root.join(prefix).join(src.strip_prefix(dir)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        let entry = root.join("entry.zed");
        fs::write(&entry, entry_src)?;
        Ok((Self(root), entry))
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(crate) fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub(crate) fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

pub(crate) fn dot_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn selfhost_dirs() -> Vec<(PathBuf, &'static str)> {
    [
        "opt", "verify", "zir", "span", "hash", "ds", "intern", "num",
    ]
    .into_iter()
    .map(|p| (repo().join("zed/selfhost").join(p), p))
    .collect()
}

/// Runs `entry_src` through all four execution paths and returns the shared canonical digest.
fn four_way(
    tag: &str,
    dirs: &[(PathBuf, &str)],
    entry_src: &str,
) -> Result<String, Box<dyn Error>> {
    let (_ws, entry) = Staged::new(tag, dirs, entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_cfg())?;
    assert!(!loaded.has_errors(), "[{tag}] workspace errors");
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "[{tag}] kernel != pre-PE JIT"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "[{tag}] pre != post PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "[{tag}] JIT != AOT"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF >= 1 MB"
    );
    Ok(rep.aot_canonical)
}

fn names_widths(tiers: &[CpuTierSpec]) -> String {
    let parts: Vec<String> = tiers
        .iter()
        .map(|t| format!("{}/{}", t.name, t.vector_width_bits))
        .collect();
    parts.join(",")
}

fn host_width(mask: u64) -> u16 {
    CpuTierSpec::from_host_mask(TargetArch::X86_64, mask).vector_width_bits
}

#[test]
fn lemire_multi_is_baseline_v3_plus_v4_plus_and_v4_plus_is_sole_512_bit_tier() -> TestRes {
    let multi = CpuTierSpec::parse_tier_list("multi", TargetArch::X86_64)?;
    assert_eq!(names_widths(&multi), "baseline/128,v3+/256,v4+/512");
    assert_eq!(
        names_widths(&parse_cpu_tiers_flag("multi")?),
        names_widths(&multi)
    );
    let masks: Vec<u64> = multi.iter().map(|t| t.req_mask).collect();
    assert_eq!(
        masks,
        [cpu_feat::SSE2, cpu_feat::X86_V3_PLUS, cpu_feat::X86_V4_PLUS]
    );
    // Negative control: the legacy expansion (`baseline,v3,v4` with a 512-bit `v4`) is gone.
    assert_ne!(names_widths(&multi), "baseline/128,v3/256,v4/512");
    let v4 = CpuTierSpec::from_name("v4", TargetArch::X86_64)?;
    assert_eq!((v4.vector_width_bits, v4.req_mask), (256, cpu_feat::X86_V4));
    assert_eq!(
        host_width(SKX),
        256,
        "Skylake-X must not auto-vectorize at 512 bits"
    );
    assert_eq!(host_width(cpu_feat::AVX512F | cpu_feat::SSE2), 128);
    assert_eq!(host_width(cpu_feat::X86_V4_PLUS), 512);
    assert_eq!(host_width(cpu_feat::X86_V4_PLUS & !cpu_feat::GFNI), 256);
    // `zed-opt` planning agrees: only `v4+` reaches the 512-bit EVL target.
    let bits = |t: &CpuTierSpec| simd_target_for_tier(t).vector_bits;
    assert_eq!(multi.iter().map(bits).collect::<Vec<_>>(), [128, 256, 512]);
    assert_eq!(bits(&v4), 256);
    assert_eq!(
        bits(&CpuTierSpec::from_host_mask(TargetArch::X86_64, SKX)),
        256
    );
    Ok(())
}

#[test]
fn lemire_swizzle_u8x16_is_gated_on_ssse3_without_regressing_named_tiers() -> TestRes {
    let id = IntrinsicId::SimdSwizzleU8x16;
    assert_eq!(
        required_feature_mask(TargetArch::X86_64, id),
        cpu_feat::SSSE3
    );
    for slug in ["v2+", "v3", "v3+", "crypto", "v4", "v4+"] {
        let t = CpuTierSpec::from_name(slug, TargetArch::X86_64)?;
        assert!(t.supports_intrinsic(id), "`{slug}` lost native `pshufb`");
        let low = target_intrinsic_lowering(TargetArch::X86_64, t.req_mask, id);
        assert!(matches!(
            low,
            TargetIntrinsicLowering::NativeInst {
                clif_mnemonic: "pshufb",
                ..
            }
        ));
    }
    // Negative controls: an SSE4.1-only mask (accepted by the old `SSE41` gate) now falls back.
    let sse41 = cpu_feat::SSE2 | cpu_feat::SSE41 | cpu_feat::SSE42;
    assert!(!CpuTierSpec::from_host_mask(TargetArch::X86_64, sse41).supports_intrinsic(id));
    assert!(
        CpuTierSpec::from_host_mask(TargetArch::X86_64, sse41)
            .supports_intrinsic(IntrinsicId::MathFloor)
    );
    assert_eq!(
        target_intrinsic_lowering(TargetArch::X86_64, sse41, id),
        TargetIntrinsicLowering::FallbackToZedBody
    );
    let lut = QuantKernelOp::QuantLutDot {
        format: LutQuantFormat::I4,
    };
    assert!(!quant_isa_gate_ok(lut, sse41));
    assert!(quant_isa_gate_ok(lut, cpu_feat::SSE2 | cpu_feat::SSSE3));
    Ok(())
}

const SELFHOST_PARITY: &str = r#"//! Lemire tier / width / swizzle parity probe for the pure-Zed selfhost mirror.
import num.error.{int_dec_str};
import opt.intrinsic_vec.{simd_target_for_tier};
import zir.intrinsics.{cpu_feat_avx512f, cpu_feat_sse2, cpu_feat_sse41, cpu_feat_sse42, cpu_feat_x86_v4_plus};
import zir.intrinsics_tiers.{CpuTierSpec, cpu_tier_from_host_mask, cpu_tier_from_name, cpu_tier_parse_tier_list};
import zir.intrinsics_tiers_mask.{cpu_tier_supports_intrinsic, required_feature_mask};

local nw(ts: [CpuTierSpec]) -> Utf8String = loop i {
  initial .out = "";
  while i < ts.len;
  t = ts[i] else #outOfBounds -> cpu_tier_from_host_mask(#x86_64, 0);
  out' = out ++ (if i > 0 then "," else "") ++ t.name ++ "/" ++ int_dec_str(t.vector_width_bits);
}.out;

local hw(m: int) -> Utf8String = int_dec_str(cpu_tier_from_host_mask(#x86_64, m).vector_width_bits);

local sw(slug: Utf8String) -> Utf8String = match cpu_tier_from_name(slug, #x86_64) {
  #err(_) -> "e",
  t -> (if cpu_tier_supports_intrinsic(t, #simdSwizzleU8x16) then "1" else "0")
    ++ int_dec_str(t.vector_width_bits)
    ++ ":"
    ++ int_dec_str(simd_target_for_tier(t).vector_bits),
};

main() -> Utf8String {
  multi = match cpu_tier_parse_tier_list("multi", #x86_64) { #err(m) -> m, ts -> nw(ts) };
  sse41 = bitOr(cpu_feat_sse2(), bitOr(cpu_feat_sse41(), cpu_feat_sse42()));
  s41 = if cpu_tier_supports_intrinsic(cpu_tier_from_host_mask(#x86_64, sse41), #simdSwizzleU8x16) then "1" else "0";
  hosts = hw(SKX_MASK) ++ "," ++ hw(bitOr(cpu_feat_avx512f(), cpu_feat_sse2())) ++ "," ++ hw(cpu_feat_x86_v4_plus());
  slugs = sw("v2+") ++ "," ++ sw("v3") ++ "," ++ sw("v3+") ++ "," ++ sw("crypto") ++ "," ++ sw("v4") ++ "," ++ sw("v4+");
  req = int_dec_str(required_feature_mask(#x86_64, #simdSwizzleU8x16));
  multi ++ "|" ++ hosts ++ "|" ++ slugs ++ "|" ++ s41 ++ "|" ++ req
}
"#;

#[test]
fn lemire_rust_vs_pure_zed_selfhost_tier_width_and_swizzle_parity() -> TestRes {
    let multi = CpuTierSpec::parse_tier_list("multi", TargetArch::X86_64)?;
    let mut slugs = Vec::new();
    for slug in ["v2+", "v3", "v3+", "crypto", "v4", "v4+"] {
        let t = CpuTierSpec::from_name(slug, TargetArch::X86_64)?;
        let sup = u8::from(t.supports_intrinsic(IntrinsicId::SimdSwizzleU8x16));
        slugs.push(format!(
            "{sup}{}:{}",
            t.vector_width_bits,
            simd_target_for_tier(&t).vector_bits
        ));
    }
    let sse41 = cpu_feat::SSE2 | cpu_feat::SSE41 | cpu_feat::SSE42;
    let s41 = CpuTierSpec::from_host_mask(TargetArch::X86_64, sse41)
        .supports_intrinsic(IntrinsicId::SimdSwizzleU8x16);
    let want = format!(
        "{}|{},{},{}|{}|{}|{}",
        names_widths(&multi),
        host_width(SKX),
        host_width(cpu_feat::AVX512F | cpu_feat::SSE2),
        host_width(cpu_feat::X86_V4_PLUS),
        slugs.join(","),
        u8::from(s41),
        required_feature_mask(TargetArch::X86_64, IntrinsicId::SimdSwizzleU8x16),
    );
    assert_eq!(
        want,
        "baseline/128,v3+/256,v4+/512|256,128,512|1128:128,1256:256,1256:256,1256:256,1256:256,1512:512|0|33554432"
    );
    let src = SELFHOST_PARITY.replace("SKX_MASK", &SKX.to_string());
    let (_ws, entry) = Staged::new("selfhost_parity", &selfhost_dirs(), &src)?;
    let out = run_workspace_jit(&entry, dot_cfg(), &RunConfig::default(), None)?;
    assert_eq!(
        out.live_objects, 0,
        "Perceus RC leak in selfhost parity probe"
    );
    assert_eq!(
        out.surface.trim_matches('"'),
        want,
        "Rust vs pure-Zed selfhost drift"
    );
    Ok(())
}
