//! Multi-block `__shared__` CUDA `.cu` kernel emitter for tiled FP32 GEMM, quantized `i4` /
//! `fp8` E4M3FN / OCP `MXFP8`, 32-lane warp-shuffle reduction, and cert-gated Ozaki II CRT `fp64`.
#![forbid(unsafe_code)]

use super::{quant::VerifiedOzakiCert, tiled::TiledKernelSpec};
use std::fmt::Write as _;

/// Emits CUDA preamble, `ZedNanOrigin` recorder, and quantized `i4`/`fp8`/`E8M0` device decoders.
pub(super) fn push_cuda_preamble(out: &mut String, enable_nan_origin: bool) {
    out.push_str(
        "#include <cuda_runtime.h>\n#include <stdint.h>\n#include <math.h>\n\n\
         struct ZedNanOrigin {\n\
           unsigned int recorded; int stage_id; int block_x; int thread_x; int elem_idx;\n\
         };\n\n\
         __device__ __forceinline__ void zed_record_nan(\n\
             ZedNanOrigin* rec, int stage_id, int elem_idx, double val) {\n",
    );
    if enable_nan_origin {
        out.push_str(
            "  if (rec != nullptr && isnan(val)) {\n\
               if (atomicCAS(&rec->recorded, 0u, 1u) == 0u) {\n\
                 rec->stage_id = stage_id;\n\
                 rec->block_x = (int)blockIdx.x;\n\
                 rec->thread_x = (int)threadIdx.x;\n\
                 rec->elem_idx = elem_idx;\n\
               }\n\
             }\n",
        );
    } else {
        out.push_str("  (void)rec; (void)stage_id; (void)elem_idx; (void)val;\n");
    }
    out.push_str(
        "}\n\n\
         __device__ __forceinline__ int zed_unpack_i4(uint8_t byte, int hi_nib) {\n\
           int nib = hi_nib ? ((int)(byte >> 4) & 0xF) : ((int)byte & 0xF);\n\
           return (nib >= 8) ? (nib - 16) : nib;\n\
         }\n\n\
         __device__ __forceinline__ float zed_decode_fp8_e4m3fn(uint8_t b) {\n\
           if ((b & 0x7Fu) == 0x7Fu) return NAN;\n\
           int e = (int)((b >> 3) & 0xFu); int m = (int)(b & 0x7u);\n\
           if (e == 0 && m == 0) return (b & 0x80u) ? -0.0f : 0.0f;\n\
           float mag = (e == 0) ? ldexpf((float)m, -9) : ldexpf((float)(8 + m), e - 10);\n\
           return (b & 0x80u) ? -mag : mag;\n\
         }\n\n\
         __device__ __forceinline__ float zed_decode_e8m0(uint8_t b) {\n\
           return (b == 255u) ? NAN : ldexpf(1.0f, (int)b - 127);\n\
         }\n\n",
    );
}

fn push_gemm_smem_hdr(out: &mut String, spec: &TiledKernelSpec) {
    let sa = spec.tile_k + spec.pad_a;
    let sb = spec.tile_n + spec.pad_b;
    let _ = writeln!(
        out,
        "  __shared__ float sA[{tm}][{sa}];\n\
           __shared__ float sB[{tk}][{sb}];\n\
           int ty = (int)threadIdx.y; int tx = (int)threadIdx.x;\n\
           int row = (int)blockIdx.y * {tm} + ty; int col = (int)blockIdx.x * {tn} + tx;\n\
           float acc = 0.0f;",
        tm = spec.tile_m,
        tn = spec.tile_n,
        tk = spec.tile_k,
    );
}

fn push_gemm_fma_tail(out: &mut String, tk: u32, stage_id: u32) {
    let _ = writeln!(
        out,
        "    __syncthreads();\n\
             for (int k = 0; k < {tk}; ++k) {{ acc = fmaf(sA[ty][k], sB[k][tx], acc); }}\n\
             __syncthreads();\n\
           }}\n\
           if (row < M && col < N) {{\n\
             zed_record_nan(nan_rec, {stage_id}, row * N + col, (double)acc);\n\
             C[row * N + col] = acc;\n\
           }}\n\
         }}\n",
    );
}

/// Emits multi-block `__shared__` tiled FP32 GEMM (`zed_tiled_gemm_f32`).
pub(super) fn push_cuda_tiled_gemm(out: &mut String, spec: &TiledKernelSpec) {
    out.push_str(
        "extern \"C\" __global__ void zed_tiled_gemm_f32(\n\
             const float* __restrict__ A, const float* __restrict__ B,\n\
             float* __restrict__ C, int M, int N, int K, ZedNanOrigin* nan_rec) {\n",
    );
    push_gemm_smem_hdr(out, spec);
    let _ = writeln!(
        out,
        "  for (int t = 0; t < (K + {tk} - 1) / {tk}; ++t) {{\n\
             for (int kk = tx; kk < {tk}; kk += {tn}) {{\n\
               int ac = t * {tk} + kk;\n\
               sA[ty][kk] = (row < M && ac < K) ? A[row * K + ac] : 0.0f;\n\
             }}\n\
             for (int kk = ty; kk < {tk}; kk += {tm}) {{\n\
               int br = t * {tk} + kk;\n\
               sB[kk][tx] = (br < K && col < N) ? B[br * N + col] : 0.0f;\n\
             }}",
        tm = spec.tile_m,
        tn = spec.tile_n,
        tk = spec.tile_k,
    );
    push_gemm_fma_tail(out, spec.tile_k, 1);
}

/// Emits multi-block quantized `i4` packed-byte dequant-GEMM (`zed_quant_i4_gemm_f32`).
pub(super) fn push_cuda_quant_i4_gemm(out: &mut String, spec: &TiledKernelSpec) {
    out.push_str(
        "extern \"C\" __global__ void zed_quant_i4_gemm_f32(\n\
             const float* __restrict__ A, const uint8_t* __restrict__ B_i4,\n\
             const float* __restrict__ scale_b, float* __restrict__ C,\n\
             int M, int N, int K, ZedNanOrigin* nan_rec) {\n",
    );
    push_gemm_smem_hdr(out, spec);
    let _ = writeln!(
        out,
        "  int packed_cols = (N + 1) / 2;\n\
           float sc = (col < N) ? scale_b[col] : 0.0f;\n\
           for (int t = 0; t < (K + {tk} - 1) / {tk}; ++t) {{\n\
             for (int kk = tx; kk < {tk}; kk += {tn}) {{\n\
               int ac = t * {tk} + kk;\n\
               sA[ty][kk] = (row < M && ac < K) ? A[row * K + ac] : 0.0f;\n\
             }}\n\
             for (int kk = ty; kk < {tk}; kk += {tm}) {{\n\
               int br = t * {tk} + kk;\n\
               if (br < K && col < N) {{\n\
                 uint8_t pb = B_i4[br * packed_cols + (col >> 1)];\n\
                 sB[kk][tx] = (float)zed_unpack_i4(pb, col & 1) * sc;\n\
               }} else {{ sB[kk][tx] = 0.0f; }}\n\
             }}",
        tm = spec.tile_m,
        tn = spec.tile_n,
        tk = spec.tile_k,
    );
    push_gemm_fma_tail(out, spec.tile_k, 2);
}

/// Emits multi-block `fp8` E4M3FN GEMM (`zed_quant_fp8_gemm_f32`) and OCP `MXFP8` dequant.
pub(super) fn push_cuda_quant_fp8_mxfp8(out: &mut String, spec: &TiledKernelSpec) {
    out.push_str(
        "extern \"C\" __global__ void zed_quant_fp8_gemm_f32(\n\
             const uint8_t* __restrict__ A_fp8, const uint8_t* __restrict__ B_fp8,\n\
             float* __restrict__ C, int M, int N, int K, ZedNanOrigin* nan_rec) {\n",
    );
    push_gemm_smem_hdr(out, spec);
    let _ = writeln!(
        out,
        "  for (int t = 0; t < (K + {tk} - 1) / {tk}; ++t) {{\n\
             for (int kk = tx; kk < {tk}; kk += {tn}) {{\n\
               int ac = t * {tk} + kk;\n\
               sA[ty][kk] = (row < M && ac < K) ? zed_decode_fp8_e4m3fn(A_fp8[row * K + ac]) : 0.0f;\n\
             }}\n\
             for (int kk = ty; kk < {tk}; kk += {tm}) {{\n\
               int br = t * {tk} + kk;\n\
               sB[kk][tx] = (br < K && col < N) ? zed_decode_fp8_e4m3fn(B_fp8[br * N + col]) : 0.0f;\n\
             }}",
        tm = spec.tile_m,
        tn = spec.tile_n,
        tk = spec.tile_k,
    );
    push_gemm_fma_tail(out, spec.tile_k, 3);
    out.push_str(
        "extern \"C\" __global__ void zed_mxfp8_dequant_f32(\n\
             const uint8_t* __restrict__ payload, const uint8_t* __restrict__ scales_e8m0,\n\
             float* __restrict__ out_f32, int num_blocks) {\n\
           int gid = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;\n\
           if (gid < num_blocks * 32) {\n\
             float sc = zed_decode_e8m0(scales_e8m0[gid >> 5]);\n\
             out_f32[gid] = zed_decode_fp8_e4m3fn(payload[gid]) * sc;\n\
           }\n\
         }\n\n",
    );
}

/// Emits multi-block 32-lane `__shfl_down_sync` warp-shuffle reduction (`zed_warp_reduce_sum_f32`).
pub(super) fn push_cuda_warp_reduce(out: &mut String, spec: &TiledKernelSpec) {
    let bt = spec.block_reduce_threads;
    let wpb = bt / 32;
    let _ = writeln!(
        out,
        "extern \"C\" __global__ void zed_warp_reduce_sum_f32(\n\
             const float* __restrict__ in_vals, float* __restrict__ block_out,\n\
             int n, ZedNanOrigin* nan_rec) {{\n\
           __shared__ float warp_sums[{wpb}];\n\
           int gid = (int)blockIdx.x * {bt} + (int)threadIdx.x;\n\
           float val = (gid < n) ? in_vals[gid] : 0.0f;\n\
           zed_record_nan(nan_rec, 5, gid, (double)val);\n\
           for (int off = 16; off > 0; off >>= 1) {{\n\
             val += __shfl_down_sync(0xFFFFFFFFu, val, off);\n\
           }}\n\
           int lane = (int)threadIdx.x & 31; int warp = (int)threadIdx.x >> 5;\n\
           if (lane == 0) warp_sums[warp] = val;\n\
           __syncthreads();\n\
           if (warp == 0) {{\n\
             float wv = (lane < {wpb}) ? warp_sums[lane] : 0.0f;\n\
             for (int off = 16; off > 0; off >>= 1) {{\n\
               wv += __shfl_down_sync(0xFFFFFFFFu, wv, off);\n\
             }}\n\
             if (lane == 0) block_out[blockIdx.x] = wv;\n\
           }}\n\
         }}\n",
    );
}

fn push_u128_helpers(out: &mut String) {
    out.push_str(
        "struct ZedU128 { uint64_t lo; uint64_t hi; };\n\
         __device__ __forceinline__ ZedU128 z_u128_add(ZedU128 a, ZedU128 b) {\n\
           uint64_t lo = a.lo + b.lo;\n\
           return {lo, a.hi + b.hi + (lo < a.lo ? 1ULL : 0ULL)};\n\
         }\n\
         __device__ __forceinline__ ZedU128 z_u128_sub(ZedU128 a, ZedU128 b) {\n\
           uint64_t lo = a.lo - b.lo;\n\
           return {lo, a.hi - b.hi - (a.lo < b.lo ? 1ULL : 0ULL)};\n\
         }\n\
         __device__ __forceinline__ ZedU128 z_u128_mul_u32(ZedU128 a, uint32_t k) {\n\
           uint64_t p0 = (a.lo & 0xFFFFFFFFULL) * (uint64_t)k;\n\
           uint64_t p1 = (a.lo >> 32) * (uint64_t)k + (p0 >> 32);\n\
           return {(p0 & 0xFFFFFFFFULL) | (p1 << 32), a.hi * (uint64_t)k + (p1 >> 32)};\n\
         }\n\
         __device__ __forceinline__ uint32_t z_u128_mod_u32(ZedU128 a, uint32_t m) {\n\
           uint64_t m64 = (uint64_t)m;\n\
           uint64_t t32 = (1ULL << 32) % m64;\n\
           uint64_t r1 = ((a.hi % m64) * t32 + (a.lo >> 32)) % m64;\n\
           return (uint32_t)((r1 * t32 + (a.lo & 0xFFFFFFFFULL)) % m64);\n\
         }\n\
         __device__ __forceinline__ double z_u128_to_f64(ZedU128 a) {\n\
           if (a.hi == 0ULL) return (double)a.lo;\n\
           int s = 64 - __clzll((unsigned long long)a.hi);\n\
           uint64_t top = (s == 64) ? a.hi : ((a.hi << (64 - s)) | (a.lo >> s));\n\
           uint64_t rem = (s == 64) ? a.lo : (a.lo & ((1ULL << s) - 1ULL));\n\
           return ldexp((double)(top | (rem != 0ULL ? 1ULL : 0ULL)), s);\n\
         }\n\n",
    );
}

/// Emits cert-gated Ozaki II INT8 CRT `fp64` matmul kernel (`zed_ozaki2_crt_gemm_f64`).
pub(super) fn push_cuda_ozaki2_crt_gemm(
    out: &mut String,
    spec: &TiledKernelSpec,
    cert: &VerifiedOzakiCert,
) {
    push_u128_helpers(out);
    let nmod = cert.moduli.len();
    let mods = join_i32(&cert.moduli);
    let invs = join_i32(&cert.garner_invs);
    let sa = spec.tile_k + spec.pad_a;
    let sb = spec.tile_n + spec.pad_b;
    let _ = writeln!(
        out,
        "extern \"C\" __global__ void zed_ozaki2_crt_gemm_f64(\n\
             const int64_t* __restrict__ A_int, const int64_t* __restrict__ B_int,\n\
             double* __restrict__ C_f64, int M, int N, int K, int frac_bits,\n\
             ZedNanOrigin* nan_rec) {{\n\
           const int MODULI[{nmod}] = {{{mods}}};\n\
           const int GINVS[{nmod}] = {{{invs}}};\n\
           __shared__ int8_t sA[{tm}][{sa}];\n\
           __shared__ int8_t sB[{tk}][{sb}];\n\
           int ty = (int)threadIdx.y; int tx = (int)threadIdx.x;\n\
           int row = (int)blockIdx.y * {tm} + ty; int col = (int)blockIdx.x * {tn} + tx;\n\
           int residues[{nmod}];\n\
           for (int s = 0; s < {nmod}; ++s) {{\n\
             int m = MODULI[s]; int half = m / 2; int acc = 0;\n\
             for (int t = 0; t < (K + {tk} - 1) / {tk}; ++t) {{\n\
               for (int kk = tx; kk < {tk}; kk += {tn}) {{\n\
                 int ac = t * {tk} + kk;\n\
                 int r = (row < M && ac < K) ? (int)(((A_int[row * K + ac] % m) + m) % m) : 0;\n\
                 sA[ty][kk] = (int8_t)((r > half) ? (r - m) : r);\n\
               }}\n\
               for (int kk = ty; kk < {tk}; kk += {tm}) {{\n\
                 int br = t * {tk} + kk;\n\
                 int r = (br < K && col < N) ? (int)(((B_int[br * N + col] % m) + m) % m) : 0;\n\
                 sB[kk][tx] = (int8_t)((r > half) ? (r - m) : r);\n\
               }}\n\
               __syncthreads();\n\
               for (int k = 0; k < {tk}; ++k) {{ acc += (int)sA[ty][k] * (int)sB[k][tx]; }}\n\
               __syncthreads();\n\
             }}\n\
             residues[s] = ((acc % m) + m) % m;\n\
           }}\n\
           if (row < M && col < N) {{\n\
             ZedU128 x = {{0ULL, 0ULL}}; ZedU128 P = {{1ULL, 0ULL}};\n\
             for (int j = 0; j < {nmod}; ++j) {{\n\
               uint32_t mj = (uint32_t)MODULI[j];\n\
               int diff = (residues[j] - (int)z_u128_mod_u32(x, mj)) % (int)mj;\n\
               if (diff < 0) diff += (int)mj;\n\
               uint32_t c = (uint32_t)(((int64_t)diff * (int64_t)GINVS[j]) % (int64_t)mj);\n\
               x = z_u128_add(x, z_u128_mul_u32(P, c));\n\
               P = z_u128_mul_u32(P, mj);\n\
             }}\n\
             ZedU128 halfP = {{(P.lo >> 1) | (P.hi << 63), P.hi >> 1}};\n\
             bool neg = (x.hi > halfP.hi) || (x.hi == halfP.hi && x.lo > halfP.lo);\n\
             double mag = z_u128_to_f64(neg ? z_u128_sub(P, x) : x);\n\
             double val = ldexp(neg ? -mag : mag, -2 * frac_bits);\n\
             zed_record_nan(nan_rec, 4, row * N + col, val);\n\
             C_f64[row * N + col] = val;\n\
           }}\n\
         }}\n",
        tm = spec.tile_m,
        tn = spec.tile_n,
        tk = spec.tile_k,
    );
}

fn join_i32(xs: &[i32]) -> String {
    let mut out = String::with_capacity(xs.len() * 5);
    for (i, v) in xs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{v}");
    }
    out
}
