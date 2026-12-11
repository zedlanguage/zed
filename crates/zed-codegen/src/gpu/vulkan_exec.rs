//! Live Vulkan 1.2 compute queue execution for validated SPIR-V shaders
//! (`design/05-compilation-and-runtime/04-codegen-and-targets.md §4.3`).
//!
//! Emits a self-contained C++17 Vulkan compute host runner linked against `-lvulkan` that
//! dispatches validated SPIR-V shaders on the host GPU compute queue, enforces exact `std430`
//! layout invariants, renders Zed output values identically to CUDA/MLIR, and fails closed
//! whenever `glslc`, `spirv-val`, `c++`, `libvulkan`, or a Vulkan compute device is unavailable.
#![forbid(unsafe_code)]

use super::{GpuTarget, compile_glsl_to_spv, lower_gpu_with_stride};
use crate::{
    AtomTable,
    mlir::{MlirLowerError, runtime, tools::Scratch},
};
use std::{
    ffi::OsString,
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
};
use zed_intern::Interner;
use zed_zir::ZirModule;

/// Canonical SPIR-V binary magic bytes (`0x07230203` little-endian).
pub const SPIRV_MAGIC: [u8; 4] = [0x03, 0x02, 0x23, 0x07];

/// Returns the companion host launcher path emitted alongside a built `.spv` artifact.
#[must_use]
pub fn vulkan_launcher_path(spv_path: &Path) -> PathBuf {
    let mut os = OsString::from(spv_path.as_os_str());
    os.push(".launcher");
    PathBuf::from(os)
}

/// Validates SPIR-V header framing (`>= 20` bytes, 4-byte aligned, magic `0x07230203`).
pub fn check_spirv_header(spv_bytes: &[u8]) -> Result<(), MlirLowerError> {
    if spv_bytes.len() < 20
        || !spv_bytes.len().is_multiple_of(4)
        || !spv_bytes.starts_with(&SPIRV_MAGIC)
    {
        return Err(MlirLowerError::Invalid(
            "invalid SPIR-V header or alignment",
        ));
    }
    Ok(())
}

/// Runs `spirv-val --target-env vulkan1.2` on raw SPIR-V `spv_bytes` inside a private scratch dir.
pub fn validate_spirv_bytes(spv_bytes: &[u8]) -> Result<(), MlirLowerError> {
    validate_spirv_in_dir(&std::env::temp_dir(), spv_bytes)
}

fn validate_spirv_in_dir(parent: &Path, spv_bytes: &[u8]) -> Result<(), MlirLowerError> {
    check_spirv_header(spv_bytes)?;
    let tmp = Scratch::new(parent)?;
    fs::write(tmp.0.join("check.spv"), spv_bytes)?;
    tmp.tool("spirv-val", &["--target-env", "vulkan1.2", "check.spv"])
}

/// Emits a self-contained C++17 Vulkan 1.2 compute host runner for a ZIR SPIR-V shader.
pub fn emit_zir_vulkan_host_source(
    z: &ZirModule,
    names: &Interner,
    debug: bool,
    stride: usize,
    spv_bytes: &[u8],
) -> Result<String, MlirLowerError> {
    check_spirv_header(spv_bytes)?;
    Ok(format_zir_vulkan_host_source(
        z, names, debug, stride, spv_bytes,
    ))
}

fn format_zir_vulkan_host_source(
    z: &ZirModule,
    names: &Interner,
    debug: bool,
    stride: usize,
    spv_bytes: &[u8],
) -> String {
    let mut out = String::with_capacity(spv_bytes.len() * 3 + 8192);
    let _ = writeln!(
        out,
        "#include <vulkan/vulkan.h>\n\
         #include <charconv>\n\
         #include <cmath>\n\
         #include <cstddef>\n\
         #include <cstdint>\n\
         #include <cstdio>\n\
         #include <cstring>\n\
         #include <vector>\n\
         #define FRAMES 64\n\
         #define STRIDE {stride}\n\
         #define HEAP_SIZE 1048576\n\
         using I = long long;\n\
         struct alignas(16) W {{ I x; I y; }};\n\
         static double d64(I x) {{ double d; std::memcpy(&d, &x, sizeof(d)); return d; }}\n\
         static float d32(I x) {{ unsigned u = static_cast<unsigned>(x); float f; std::memcpy(&f, &u, sizeof(f)); return f; }}\n\
         #define D64(v) d64(v)\n\
         #define D32(v) d32(v)\n\
         struct VkState {{\n\
           W answer;\n\
           int failed;\n\
           int first_nan;\n\
           int used;\n\
           int dest[FRAMES];\n\
           int retpc[FRAMES];\n\
           W regs[STRIDE * FRAMES];\n\
           W heap[HEAP_SIZE];\n\
         }};\n\
         static_assert(sizeof(W) == 16 && alignof(W) == 16, \"std430 i64vec2\");\n\
         static_assert(offsetof(VkState, answer) == 0, \"std430 answer\");\n\
         static_assert(offsetof(VkState, failed) == 16, \"std430 failed\");\n\
         static_assert(offsetof(VkState, first_nan) == 20, \"std430 first_nan\");\n\
         static_assert(offsetof(VkState, used) == 24, \"std430 used\");\n\
         static_assert(offsetof(VkState, dest) == 28, \"std430 dest\");\n\
         static_assert(offsetof(VkState, retpc) == 284, \"std430 retpc\");\n\
         static_assert(offsetof(VkState, regs) == 544, \"std430 regs\");",
    );
    out.push_str(&runtime::host(z, names, debug));
    push_embedded_spv_words(&mut out, spv_bytes);
    out.push_str(include_str!("vulkan_zir_main.inc"));
    out
}

fn push_embedded_spv_words(out: &mut String, spv_bytes: &[u8]) {
    out.push_str("static const uint32_t ZED_SPV_WORDS[] = {\n");
    for (i, chunk) in spv_bytes.as_chunks::<4>().0.iter().enumerate() {
        let word = u32::from_le_bytes(*chunk);
        let _ = write!(out, "0x{word:08x}u,");
        if (i + 1) % 8 == 0 {
            out.push('\n');
        }
    }
    out.push_str("\n};\n");
}

fn build_spv_and_runner(
    tmp: &Scratch,
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    debug: bool,
    verify: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<(), MlirLowerError> {
    let (glsl, stride) = lower_gpu_with_stride(z, names, atoms, GpuTarget::Spirv, debug, verify)?;
    tmp.write("program.comp", &glsl)?;
    compile_glsl_to_spv(tmp, "program.comp", "shader.spv")?;
    let spv_bytes = fs::read(tmp.0.join("shader.spv"))?;
    let host_cpp = format_zir_vulkan_host_source(z, names, debug, stride, &spv_bytes);
    tmp.write("runner.cpp", &host_cpp)?;
    tmp.tool(
        "c++",
        &[
            "-std=c++17",
            "-O2",
            "runner.cpp",
            "-lvulkan",
            "-o",
            "artifact",
        ],
    )
}

/// Compiles a ZIR module to a validated SPIR-V shader and publishes an executable Vulkan 1.2
/// compute host runner linked against `-lvulkan` at `runner_out`.
pub fn compile_zir_vulkan_runner(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    debug: bool,
    runner_out: &Path,
    verify: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<(), MlirLowerError> {
    let tmp = Scratch::for_output(runner_out)?;
    build_spv_and_runner(&tmp, z, names, atoms, debug, verify)?;
    tmp.publish(runner_out)
}

/// Compiles and atomically publishes a validated `.spv` module at `spv_out` together with its
/// companion executable Vulkan 1.2 host launcher at [`vulkan_launcher_path`]`(spv_out)`.
pub fn compile_spirv_with_launcher(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    debug: bool,
    spv_out: &Path,
    verify: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<PathBuf, MlirLowerError> {
    let tmp = Scratch::for_output(spv_out)?;
    build_spv_and_runner(&tmp, z, names, atoms, debug, verify)?;
    let launcher_out = vulkan_launcher_path(spv_out);
    fs::rename(tmp.0.join("shader.spv"), spv_out)?;
    fs::rename(tmp.0.join("artifact"), &launcher_out)?;
    Ok(launcher_out)
}

/// Compiles a standalone C Vulkan host runner linked against `-lvulkan -lm` atomically to `out_path`.
pub fn compile_multiblock_vulkan_runner(
    c_src: &str,
    out_path: &Path,
) -> Result<(), MlirLowerError> {
    let tmp = Scratch::for_output(out_path)?;
    tmp.write("vk_host.c", c_src)?;
    tmp.tool(
        "cc",
        &["-O2", "vk_host.c", "-lvulkan", "-lm", "-o", "artifact"],
    )?;
    tmp.publish(out_path)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn spirv_header_and_launcher_path_checks() {
        assert_eq!(
            vulkan_launcher_path(Path::new("a/b.spv")),
            PathBuf::from("a/b.spv.launcher")
        );
        assert!(check_spirv_header(&[0u8; 4]).is_err());
        assert!(check_spirv_header(&[0u8; 21]).is_err());
        assert!(check_spirv_header(&[0u8; 20]).is_err());
        let mut fake = [0u8; 40];
        fake[..4].copy_from_slice(&SPIRV_MAGIC);
        assert!(check_spirv_header(&fake).is_ok());
        assert!(validate_spirv_bytes(&[0u8; 4]).is_err());
        assert!(validate_spirv_bytes(&fake).is_err());
        assert!(validate_spirv_in_dir(Path::new("/nonexistent_zed_vk_dir"), &fake).is_err());
        let mut out = String::new();
        push_embedded_spv_words(&mut out, &fake);
        assert!(out.contains("0x07230203u"));
    }
}
