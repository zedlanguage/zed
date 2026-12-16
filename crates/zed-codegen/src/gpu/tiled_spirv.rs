//! Multi-block Vulkan Compute GLSL 450 shader emitters (`glslc` -> SPIR-V -> `spirv-val`) for
//! tiled FP32 GEMM, quantized `i4`/`fp8`/OCP `MXFP8`, workgroup reduction, and Ozaki II CRT residues.
#![forbid(unsafe_code)]

use super::tiled::TiledKernelSpec;
use std::fmt::Write as _;

fn push_spv_gemm_hdr(out: &mut String, spec: &TiledKernelSpec, elem_ty: &str, bindings: &str) {
    let sa = spec.tile_k + spec.pad_a;
    let sb = spec.tile_n + spec.pad_b;
    let _ = writeln!(
        out,
        "#version 450\n\
         layout(local_size_x = {lx}, local_size_y = {ly}, local_size_z = 1) in;\n\
         {bindings}\
         layout(push_constant) uniform Dims {{ uint M; uint N; uint K; }} dims;\n\
         shared {elem_ty} tileA[{ly}][{sa}];\n\
         shared {elem_ty} tileB[{tk}][{sb}];",
        lx = spec.tile_n,
        ly = spec.tile_m,
        tk = spec.tile_k,
    );
}

fn push_spv_gemm_coords(out: &mut String, spec: &TiledKernelSpec) {
    let _ = writeln!(
        out,
        "  uint lx = gl_LocalInvocationID.x; uint ly = gl_LocalInvocationID.y;\n\
           uint row = gl_WorkGroupID.y * {ly}u + ly; uint col = gl_WorkGroupID.x * {lx}u + lx;\n\
           uint numTiles = (dims.K + {tk}u - 1u) / {tk}u;",
        lx = spec.tile_n,
        ly = spec.tile_m,
        tk = spec.tile_k,
    );
}

fn push_spv_fma_tail(out: &mut String, tk: u32) {
    let _ = writeln!(
        out,
        "    barrier();\n\
             for (uint k = 0u; k < {tk}u; ++k) {{ acc = fma(tileA[ly][k], tileB[k][lx], acc); }}\n\
             barrier();\n\
           }}\n\
           if (row < dims.M && col < dims.N) {{ C[row * dims.N + col] = acc; }}\n\
         }}",
    );
}

/// Emits Vulkan GLSL 450 multi-block `shared`-memory tiled FP32 GEMM shader.
pub(super) fn emit_spv_tiled_gemm(spec: &TiledKernelSpec) -> String {
    let mut out = String::with_capacity(1024);
    push_spv_gemm_hdr(
        &mut out,
        spec,
        "float",
        "layout(set = 0, binding = 0) readonly buffer BufA { float A[]; };\n\
         layout(set = 0, binding = 1) readonly buffer BufB { float B[]; };\n\
         layout(set = 0, binding = 2) writeonly buffer BufC { float C[]; };\n",
    );
    out.push_str("void main() {\n");
    push_spv_gemm_coords(&mut out, spec);
    let _ = writeln!(
        out,
        "  float acc = 0.0;\n\
           for (uint t = 0u; t < numTiles; ++t) {{\n\
             for (uint kk = lx; kk < {tk}u; kk += {lx}u) {{\n\
               uint aCol = t * {tk}u + kk;\n\
               tileA[ly][kk] = (row < dims.M && aCol < dims.K) ? A[row * dims.K + aCol] : 0.0;\n\
             }}\n\
             for (uint kk = ly; kk < {tk}u; kk += {ly}u) {{\n\
               uint bRow = t * {tk}u + kk;\n\
               tileB[kk][lx] = (bRow < dims.K && col < dims.N) ? B[bRow * dims.N + col] : 0.0;\n\
             }}",
        lx = spec.tile_n,
        ly = spec.tile_m,
        tk = spec.tile_k,
    );
    push_spv_fma_tail(&mut out, spec.tile_k);
    out
}

/// Emits Vulkan GLSL 450 multi-block quantized `i4` packed-word dequant-GEMM shader.
pub(super) fn emit_spv_quant_i4_gemm(spec: &TiledKernelSpec) -> String {
    let mut out = String::with_capacity(1536);
    push_spv_gemm_hdr(
        &mut out,
        spec,
        "float",
        "layout(set = 0, binding = 0) readonly buffer BufA { float A[]; };\n\
         layout(set = 0, binding = 1) readonly buffer BufB { uint B_i4[]; };\n\
         layout(set = 0, binding = 2) readonly buffer BufS { float scaleB[]; };\n\
         layout(set = 0, binding = 3) writeonly buffer BufC { float C[]; };\n",
    );
    out.push_str(
        "float unpack_i4(uint w, uint idx) {\n\
           uint nib = (w >> (idx * 4u)) & 0xFu;\n\
           return float((nib >= 8u) ? (int(nib) - 16) : int(nib));\n\
         }\nvoid main() {\n",
    );
    push_spv_gemm_coords(&mut out, spec);
    let _ = writeln!(
        out,
        "  uint wordsPerRow = (dims.N + 7u) / 8u;\n\
           float sc = (col < dims.N) ? scaleB[col] : 0.0; float acc = 0.0;\n\
           for (uint t = 0u; t < numTiles; ++t) {{\n\
             for (uint kk = lx; kk < {tk}u; kk += {lx}u) {{\n\
               uint aCol = t * {tk}u + kk;\n\
               tileA[ly][kk] = (row < dims.M && aCol < dims.K) ? A[row * dims.K + aCol] : 0.0;\n\
             }}\n\
             for (uint kk = ly; kk < {tk}u; kk += {ly}u) {{\n\
               uint bRow = t * {tk}u + kk;\n\
               if (bRow < dims.K && col < dims.N) {{\n\
                 tileB[kk][lx] = unpack_i4(B_i4[bRow * wordsPerRow + (col >> 3u)], col & 7u) * sc;\n\
               }} else {{ tileB[kk][lx] = 0.0; }}\n\
             }}",
        lx = spec.tile_n,
        ly = spec.tile_m,
        tk = spec.tile_k,
    );
    push_spv_fma_tail(&mut out, spec.tile_k);
    out
}

const GLSL_FP8_DECODE: &str = "\
float decode_fp8_e4m3fn(uint b) {\n\
  if ((b & 0x7Fu) == 0x7Fu) return uintBitsToFloat(0x7FC00000u);\n\
  int e = int((b >> 3u) & 0xFu); int m = int(b & 0x7u);\n\
  if (e == 0 && m == 0) return ((b & 0x80u) != 0u) ? -0.0 : 0.0;\n\
  float mag = (e == 0) ? ldexp(float(m), -9) : ldexp(float(8 + m), e - 10);\n\
  return ((b & 0x80u) != 0u) ? -mag : mag;\n\
}\n\
uint read_u8(uint word, uint byte_idx) { return (word >> (byte_idx * 8u)) & 0xFFu; }\n";

/// Emits Vulkan GLSL 450 multi-block quantized `fp8` E4M3FN packed-word dequant-GEMM shader.
pub(super) fn emit_spv_quant_fp8_gemm(spec: &TiledKernelSpec) -> String {
    let mut out = String::with_capacity(1792);
    push_spv_gemm_hdr(
        &mut out,
        spec,
        "float",
        "layout(set = 0, binding = 0) readonly buffer BufA { uint A_fp8[]; };\n\
         layout(set = 0, binding = 1) readonly buffer BufB { uint B_fp8[]; };\n\
         layout(set = 0, binding = 2) writeonly buffer BufC { float C[]; };\n",
    );
    out.push_str(GLSL_FP8_DECODE);
    out.push_str("void main() {\n");
    push_spv_gemm_coords(&mut out, spec);
    let _ = writeln!(
        out,
        "  float acc = 0.0;\n\
           for (uint t = 0u; t < numTiles; ++t) {{\n\
             for (uint kk = lx; kk < {tk}u; kk += {lx}u) {{\n\
               uint aCol = t * {tk}u + kk;\n\
               if (row < dims.M && aCol < dims.K) {{\n\
                 uint idx = row * dims.K + aCol;\n\
                 tileA[ly][kk] = decode_fp8_e4m3fn(read_u8(A_fp8[idx >> 2u], idx & 3u));\n\
               }} else {{ tileA[ly][kk] = 0.0; }}\n\
             }}\n\
             for (uint kk = ly; kk < {tk}u; kk += {ly}u) {{\n\
               uint bRow = t * {tk}u + kk;\n\
               if (bRow < dims.K && col < dims.N) {{\n\
                 uint idx = bRow * dims.N + col;\n\
                 tileB[kk][lx] = decode_fp8_e4m3fn(read_u8(B_fp8[idx >> 2u], idx & 3u));\n\
               }} else {{ tileB[kk][lx] = 0.0; }}\n\
             }}",
        lx = spec.tile_n,
        ly = spec.tile_m,
        tk = spec.tile_k,
    );
    push_spv_fma_tail(&mut out, spec.tile_k);
    out
}

/// Emits Vulkan GLSL 450 OCP `MXFP8` block-32 `E8M0` dequantize compute shader.
pub(super) fn emit_spv_mxfp8_dequant(spec: &TiledKernelSpec) -> String {
    let mut out = String::with_capacity(1024);
    let _ = writeln!(
        out,
        "#version 450\n\
         layout(local_size_x = {rx}, local_size_y = 1, local_size_z = 1) in;\n\
         layout(set = 0, binding = 0) readonly buffer BufP {{ uint payload[]; }};\n\
         layout(set = 0, binding = 1) readonly buffer BufS {{ uint scales[]; }};\n\
         layout(set = 0, binding = 2) writeonly buffer BufO {{ float out_f32[]; }};\n\
         layout(push_constant) uniform Params {{ uint num_blocks; }} params;\n\
         {GLSL_FP8_DECODE}\
         float decode_e8m0(uint b) {{\n\
           return (b == 255u) ? uintBitsToFloat(0x7FC00000u) : ((b == 0u) ? uintBitsToFloat(0x00400000u) : uintBitsToFloat(b << 23u));\n\
         }}\n\
         void main() {{\n\
           uint gid = gl_WorkGroupID.x * {rx}u + gl_LocalInvocationID.x;\n\
           if (gid < params.num_blocks * 32u) {{\n\
             uint blk = gid >> 5u;\n\
             float sc = decode_e8m0(read_u8(scales[blk >> 2u], blk & 3u));\n\
             out_f32[gid] = decode_fp8_e4m3fn(read_u8(payload[gid >> 2u], gid & 3u)) * sc;\n\
           }}\n\
         }}",
        rx = spec.block_reduce_threads,
    );
    out
}

/// Emits Vulkan GLSL 450 workgroup `shared`-memory parallel tree reduction shader.
pub(super) fn emit_spv_workgroup_reduce(spec: &TiledKernelSpec) -> String {
    let rx = spec.block_reduce_threads;
    let half = rx / 2;
    format!(
        "#version 450\n\
         layout(local_size_x = {rx}, local_size_y = 1, local_size_z = 1) in;\n\
         layout(set = 0, binding = 0) readonly buffer InBuf {{ float src[]; }};\n\
         layout(set = 0, binding = 1) writeonly buffer OutBuf {{ float dst[]; }};\n\
         layout(push_constant) uniform Params {{ uint count; }} params;\n\
         shared float sdata[{rx}];\n\
         void main() {{\n\
           uint lid = gl_LocalInvocationID.x;\n\
           uint gid = gl_WorkGroupID.x * {rx}u + lid;\n\
           sdata[lid] = (gid < params.count) ? src[gid] : 0.0;\n\
           barrier();\n\
           for (uint stride = {half}u; stride > 0u; stride >>= 1u) {{\n\
             if (lid < stride) {{ sdata[lid] += sdata[lid + stride]; }}\n\
             barrier();\n\
           }}\n\
           if (lid == 0u) {{ dst[gl_WorkGroupID.x] = sdata[0]; }}\n\
         }}\n"
    )
}

/// Emits cert-gated Vulkan GLSL 450 multi-block Ozaki II integer CRT residue GEMM shader.
pub(super) fn emit_spv_ozaki_residue_gemm(spec: &TiledKernelSpec, modulus: i32) -> String {
    let mut out = String::with_capacity(1400);
    push_spv_gemm_hdr(
        &mut out,
        spec,
        "int",
        "layout(set = 0, binding = 0) readonly buffer BufA { int A_res[]; };\n\
         layout(set = 0, binding = 1) readonly buffer BufB { int B_res[]; };\n\
         layout(set = 0, binding = 2) writeonly buffer BufC { int C_res[]; };\n",
    );
    out.push_str("void main() {\n");
    push_spv_gemm_coords(&mut out, spec);
    let _ = writeln!(
        out,
        "  int acc = 0;\n\
           for (uint t = 0u; t < numTiles; ++t) {{\n\
             for (uint kk = lx; kk < {tk}u; kk += {lx}u) {{\n\
               uint aCol = t * {tk}u + kk;\n\
               tileA[ly][kk] = (row < dims.M && aCol < dims.K) ? A_res[row * dims.K + aCol] : 0;\n\
             }}\n\
             for (uint kk = ly; kk < {tk}u; kk += {ly}u) {{\n\
               uint bRow = t * {tk}u + kk;\n\
               tileB[kk][lx] = (bRow < dims.K && col < dims.N) ? B_res[bRow * dims.N + col] : 0;\n\
             }}\n\
             barrier();\n\
             for (uint k = 0u; k < {tk}u; ++k) {{ acc += tileA[ly][k] * tileB[k][lx]; }}\n\
             barrier();\n\
           }}\n\
           if (row < dims.M && col < dims.N) {{\n\
             int m = {modulus};\n\
             uint mag = (acc < 0) ? (0u - uint(acc)) : uint(acc);\n\
             int rem = int(mag % uint(m));\n\
             C_res[row * dims.N + col] = (acc < 0 && rem != 0) ? (m - rem) : rem;\n\
           }}\n\
         }}",
        lx = spec.tile_n,
        ly = spec.tile_m,
        tk = spec.tile_k,
    );
    out
}
