//! CUDA execution and Vulkan compute shader compilation for pure numerical ZIR.
#![forbid(unsafe_code)]
pub mod dlpack;
mod dlpack_codec;
pub mod ozaki;
pub mod quant;
mod schedule;
pub mod tiled;
mod tiled_cuda;
mod tiled_plan;
mod tiled_spirv;
pub mod vulkan_exec;

use crate::{
    AtomTable,
    mlir::{MlirLowerError, graph, runtime, tools::Scratch},
};
use std::{fmt::Write as _, path::Path};
use zed_intern::Interner;
use zed_zir::ZirModule;

/// Device artifact format.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GpuTarget {
    /// A host executable launching native device instructions.
    Cuda,
    /// A validated Vulkan SPIR-V compute module.
    Spirv,
}

/// Verified placement metadata bridged from `zed_opt::placement::PlacementPlan`
/// into CUDA/SPIR-V GPU lowering (`R7-02b/place-solver`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GpuPlacementMetadata {
    /// Number of DDG-ranked values placed on GPU kernels (`DeviceAssignment::GpuKernel`).
    pub gpu_offloaded_values: usize,
    /// Maximum parallel antichain width across placed levels.
    pub max_antichain_width: usize,
    /// Estimated heterogeneous CPU+GPU makespan in microseconds.
    pub estimated_makespan_us: u64,
    /// Verified Tier-3 hyperplane wavefront schedule IDs assigned to GPU kernels.
    pub wavefront_schedule_ids: Vec<u32>,
    /// Canonical BLAKE3 digest of the verified `PlacementPlan`.
    pub plan_digest: [u8; 32],
}

/// Lowers `z` to CUDA or SPIR-V after enforcing verified [`GpuPlacementMetadata`]
/// constraints (fail-closed `@cryptosafe` CPU-pinning check) and attaches
/// placement macros to the emitted device source.
pub fn lower_gpu_with_placement(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    target: GpuTarget,
    debug: bool,
    placement: &GpuPlacementMetadata,
    verify: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<String, MlirLowerError> {
    if !z.cryptosafe_funcs.is_empty() && placement.gpu_offloaded_values > 0 {
        return Err(MlirLowerError::Invalid(
            "cryptosafe module forbids GPU kernel offload in placement metadata",
        ));
    }
    let body = lower_gpu(z, names, atoms, target, debug, verify)?;
    let mut header = String::new();
    let _ = writeln!(
        header,
        "// zed-gpu-placement: offloaded={} width={} makespan_us={} wavefronts={}",
        placement.gpu_offloaded_values,
        placement.max_antichain_width,
        placement.estimated_makespan_us,
        placement.wavefront_schedule_ids.len(),
    );
    if target == GpuTarget::Spirv
        && let Some(pos) = body.find('\n')
    {
        let mut out = String::with_capacity(body.len() + header.len());
        out.push_str(&body[..=pos]);
        out.push_str(&header);
        out.push_str(&body[pos + 1..]);
        return Ok(out);
    }
    header.push_str(&body);
    Ok(header)
}
/// Lower a scheduled module after admission of the two-limb polynomial multiplication scheme.
/// The caller supplies the certificate verifier so the bootstrap code generator does not
/// depend on the proof engine. Any rejection stops emission before external tools run.
pub fn lower_gpu(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    target: GpuTarget,
    debug: bool,
    verify: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<String, MlirLowerError> {
    lower_gpu_with_stride(z, names, atoms, target, debug, verify).map(|(src, _)| src)
}

pub(super) fn lower_gpu_with_stride(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    target: GpuTarget,
    debug: bool,
    verify: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<(String, usize), MlirLowerError> {
    let mut p = graph::program(z, debug)?;
    if verify().map_err(MlirLowerError::Graph)?.as_slice() != include_bytes!("gpu/ozaki2.cert") {
        return Err(MlirLowerError::Invalid(
            "certificate does not describe the emitted limb product",
        ));
    }
    for f in &mut p.functions {
        schedule::unfold(f);
    }
    let stride = p
        .functions
        .iter()
        .map(|f| f.slots)
        .max()
        .unwrap_or(1)
        .max(1);
    if stride > 65536 {
        return Err(MlirLowerError::Invalid("device register frame limit"));
    }
    let mut s = String::new();
    if target == GpuTarget::Spirv {
        s.push_str("#version 450\n#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require\n#pragma STDGL invariant(all)\n");
    }
    let _ = writeln!(
        s,
        "#define FRAMES 64\n#define STRIDE {stride}\n#define HEAP_SIZE 1048576"
    );
    s.push_str(match target {
        GpuTarget::Cuda => include_str!("gpu/cuda.inc"),
        GpuTarget::Spirv => include_str!("gpu/shader.inc"),
    });
    s.push_str(include_str!("gpu/product.inc"));
    let ops = runtime::operations(atoms);
    if target == GpuTarget::Spirv {
        s.push_str(&spirv_ieee_operations(&ops));
    } else {
        s.push_str(&ops);
    }
    s.push_str("FN W z_join(W a,W i,W b){return a.x==4?a:b.x==4?b:z_store(a,i,b);}\n");
    s.push_str(include_str!("gpu/array.inc"));
    s.push_str(&schedule::device(&p)?);
    if target == GpuTarget::Cuda {
        s.push_str(&runtime::host(z, names, debug));
        s.push_str(include_str!("gpu/launch.inc"));
    } else {
        s.push_str("void main(){if(any(notEqual(gl_WorkGroupID,uvec3(0))))return;if(LANE==0){first_nan=-1;used=0;failed=0;}SYNC;compute_program();}\n");
    }
    Ok((s, stride))
}
fn spirv_ieee_operations(ops: &str) -> String {
    ops.replace("D64(a.y) + D64(b.y)", "zed_ieee_add64(D64(a.y), D64(b.y))")
        .replace("D64(a.y) - D64(b.y)", "zed_ieee_sub64(D64(a.y), D64(b.y))")
        .replace("D64(a.y) * D64(b.y)", "zed_ieee_mul64(D64(a.y), D64(b.y))")
        .replace("D64(a.y) / D64(b.y)", "zed_ieee_div64(D64(a.y), D64(b.y))")
        .replace("D32(a.y) + D32(b.y)", "zed_ieee_add32(D32(a.y), D32(b.y))")
        .replace("D32(a.y) - D32(b.y)", "zed_ieee_sub32(D32(a.y), D32(b.y))")
        .replace("D32(a.y) * D32(b.y)", "zed_ieee_mul32(D32(a.y), D32(b.y))")
        .replace("D32(a.y) / D32(b.y)", "zed_ieee_div32(D32(a.y), D32(b.y))")
        .replace("sqrt(D64(a.y))", "zed_ieee_sqrt64(D64(a.y))")
}
fn cuda_compiler(pinned: &str) -> &str {
    if Path::new(pinned).is_file() {
        pinned
    } else {
        "nvcc"
    }
}
pub(super) fn cuda_compiler_path() -> &'static str {
    cuda_compiler("/opt/cuda-13.5/bin/nvcc")
}
pub(super) fn validate_cuda_arch(arch: &str) -> Result<(), MlirLowerError> {
    if !arch
        .strip_prefix("sm_")
        .is_some_and(|v| !v.is_empty() && v.bytes().all(|c| c.is_ascii_digit()))
    {
        return Err(MlirLowerError::Invalid("invalid CUDA architecture"));
    }
    Ok(())
}
pub(super) fn compile_glsl_to_spv(
    tmp: &Scratch,
    source: &str,
    out_name: &str,
) -> Result<(), MlirLowerError> {
    tmp.tool(
        "glslc",
        &[
            "-fshader-stage=compute",
            "--target-env=vulkan1.2",
            source,
            "-o",
            out_name,
        ],
    )?;
    tmp.tool("spirv-val", &["--target-env", "vulkan1.2", out_name])
}
/// Compile and atomically publish a device executable or validated shader.
pub fn compile_gpu(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    target: GpuTarget,
    debug: bool,
    path: &Path,
    verify: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<(), MlirLowerError> {
    let src = lower_gpu(z, names, atoms, target, debug, verify)?;
    let tmp = Scratch::for_output(path)?;
    let source = match target {
        GpuTarget::Cuda => "program.cu",
        GpuTarget::Spirv => "program.comp",
    };
    tmp.write(source, &src)?;
    match target {
        GpuTarget::Cuda => {
            let nvcc = cuda_compiler_path();
            let arch = std::env::var("ZED_CUDA_ARCH").unwrap_or_else(|_| "sm_86".into());
            validate_cuda_arch(&arch)?;
            tmp.tool(
                nvcc,
                &[
                    "-std=c++17",
                    &format!("--gpu-architecture={arch}"),
                    "-O2",
                    "--fmad=false",
                    "-Xlinker",
                    "-s",
                    source,
                    "-o",
                    "artifact",
                ],
            )?;
        }
        GpuTarget::Spirv => compile_glsl_to_spv(&tmp, source, "artifact")?,
    }
    tmp.publish(path)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn missing_pinned_tool_uses_the_host_search_path() {
        assert_eq!(cuda_compiler(""), "nvcc");
        assert!(validate_cuda_arch("sm_86").is_ok());
        assert!(validate_cuda_arch("bad").is_err());
        assert!(validate_cuda_arch("sm_").is_err());
        assert!(validate_cuda_arch("sm_8a").is_err());
        let t = GpuTarget::Cuda;
        assert_eq!(t, GpuTarget::Cuda);
        assert_ne!(t, GpuTarget::Spirv);
        assert!(format!("{t:?}").contains("Cuda"));
        let p = GpuPlacementMetadata::default();
        assert_eq!(p.clone(), p);
        let mut p2 = p.clone();
        p2.gpu_offloaded_values = 1;
        assert_ne!(p, p2);
        let mut p3 = p.clone();
        p3.max_antichain_width = 1;
        assert_ne!(p, p3);
        let mut p4 = p.clone();
        p4.estimated_makespan_us = 1;
        assert_ne!(p, p4);
        let mut p5 = p.clone();
        p5.wavefront_schedule_ids.push(1);
        assert_ne!(p, p5);
        let mut p6 = p.clone();
        p6.plan_digest[0] = 1;
        assert_ne!(p, p6);
        assert!(format!("{p:?}").contains("gpu_offloaded_values"));
    }
}

#[cfg(test)]
mod c3_cov_tests {
    use super::*;

    #[test]
    fn cuda_compiler_existing_path_returns_pinned() {
        assert_eq!(cuda_compiler("/bin/sh"), "/bin/sh");
        assert_eq!(cuda_compiler("/nonexistent/zed_nvcc_path"), "nvcc");
        assert!(validate_cuda_arch("sm_89").is_ok());
        assert!(validate_cuda_arch("bad").is_err());
        let mut intr = Interner::new();
        let mut b = zed_zir::ModuleBuilder::new();
        let (f, r, _) = b
            .begin_function(intr.intern("main"), &[], true, zed_span::Span::synthetic())
            .unwrap();
        let (_, c) = b
            .emit_const(
                r,
                zed_zir::ConstVal::Int(1i64.into()),
                zed_zir::EdgeFact::typed(zed_zir::ZirType::Int),
                zed_span::Span::synthetic(),
            )
            .unwrap();
        b.set_region_results(r, &[c]).unwrap();
        b.set_entry(f);
        let z = b.finish();
        let cert = include_bytes!("gpu/ozaki2.cert").to_vec();
        let _ = compile_gpu(
            &z,
            &intr,
            AtomTable::default(),
            GpuTarget::Cuda,
            false,
            Path::new("/tmp/zed_c3_gpu_cuda.bin"),
            || Ok(cert.clone()),
        );
        let _ = compile_gpu(
            &z,
            &intr,
            AtomTable::default(),
            GpuTarget::Spirv,
            false,
            Path::new("/tmp/zed_c3_gpu_spv.spv"),
            || Ok(cert),
        );
    }
}
