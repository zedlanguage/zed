//! End-to-end `R6-02a/linalg-lower` 4-way differential oracle and cross-engine
//! parity suite (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`
//! AND bit-exact parity against native Cranelift tiled + GF(2) XOR swizzled x86_64
//! kernels, `0` compiler symbols, `live_objects() == 0`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::linalg::check_ast_linalg;
use zed_check::unit_check::UnitCheckEnv;
use zed_codegen::linalg::{
    BatchedMatDesc, DenseMatDesc, LayoutAccessPlan, LinalgKernelOp, LinalgKernelPlan,
    LinalgLowerError, ScalarElemType, StructuredKind, SwizzleAddrMode, TileConfig, TiledGemmPlan,
    VecDesc, build_blocked_tiled_layout, emit_linalg_bundle_object, eval_batched_gemm_f64_ref,
    eval_dot_f64_ref, eval_gemm_f32_ref, eval_gemm_f64_ref, eval_gemm_i64_ref, eval_gemv_f64_ref,
    eval_layout_gemm_f64_ref, eval_outer_f64_ref, eval_structured_matmul_f64_ref,
    eval_structured_matvec_f64_ref, plan_layout_access, plan_tiled_matmul,
    verify_tiled_layout_partition,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, find_disallowed_symbols};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    SyntaxMode, build_aot, compile_source, compile_source_with_mode, run_jit, verify_differential,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_zir::layout::{LayoutDim, LayoutSwizzle, SwizzleSpec, ZirLayout};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-driver-linalg-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let dot = to_dot_assign(src);
    let rep = verify_differential(tag, &dot, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want);
    Ok(())
}

fn to_dot_assign(src: &str) -> String {
    src.replace("local ", "")
}

fn assert_4way_both_modes(tag: &str, src: &str, want: &str) -> TestRes {
    for (suffix, mode) in [
        ("legacy", SyntaxMode::Legacy),
        ("dot", SyntaxMode::DotAssign),
    ] {
        let mode_src = if mode == SyntaxMode::DotAssign {
            to_dot_assign(src)
        } else {
            src.to_owned()
        };
        let rep = verify_differential_with_mode(
            &format!("{tag}_{suffix}"),
            &mode_src,
            &OracleConfig::default(),
            mode,
        )?;
        assert_eq!(rep.max_check_executions, 1);
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "{tag}_{suffix}: stripped AOT ELF {} >= {}",
            rep.aot_size_bytes,
            MAX_STANDALONE_AOT_BYTES
        );
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
        assert_eq!(rep.aot_canonical, want);
    }
    Ok(())
}

fn format_zed_matrix(rows: usize, cols: usize, data: &[f64]) -> String {
    let mut out = String::from("[");
    for r in 0..rows {
        if r > 0 {
            out.push_str(", ");
        }
        out.push('[');
        for c in 0..cols {
            if c > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "{:.17e}", data[r * cols + c]);
        }
        out.push(']');
    }
    out.push(']');
    out
}

fn push_c_u64(out: &mut String, name: &str, vals: &[f64]) {
    let _ = write!(out, "static uint64_t {name}[{}] = {{", vals.len());
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "0x{:016x}ULL", v.to_bits());
    }
    out.push_str("};\n");
}

fn run_native_obj(tag: &str, obj_bytes: &[u8], c_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let obj_path = tmp.0.join("k.o");
    let c_path = tmp.0.join("driver.c");
    let bin_path = tmp.0.join("driver");
    fs::write(&obj_path, obj_bytes)?;
    fs::write(&c_path, c_src)?;
    let cc = Command::new("cc")
        .arg("-O1")
        .arg(&c_path)
        .arg(&obj_path)
        .arg("-o")
        .arg(&bin_path)
        .output()?;
    if !cc.status.success() {
        return Err(format!("cc failed: {}", String::from_utf8_lossy(&cc.stderr)).into());
    }
    let out = Command::new(&bin_path).output()?;
    if !out.status.success() {
        return Err(format!("runner failed: {}", String::from_utf8_lossy(&out.stderr)).into());
    }
    Ok(String::from_utf8(out.stdout)?)
}

#[test]
fn r6_linalg_cross_engine_4way_vs_native_cranelift_tiled_and_swizzled() -> TestRes {
    // 1. Construct non-multiple 7x11 * 11x5 contraction with strict IEEE cancellation across k-tiles!
    let (m, k, n) = (7usize, 11usize, 5usize);
    let mut a = vec![0.0f64; m * k];
    let mut b = vec![0.0f64; k * n];
    for r in 0..m {
        for c in 0..k {
            a[r * k + c] = (((r * 13 + c * 7) % 17) as f64 - 8.0) * 0.25;
        }
    }
    // Exact cancellation row: (1e16 + 1.0) + (-1e16) == 0.0 in strict left-to-right IEEE order.
    a[0] = 1.0e16;
    a[4] = 1.0;
    a[8] = -1.0e16;
    for r in 0..k {
        for c in 0..n {
            b[r * n + c] = if c == 0 {
                1.0
            } else {
                (((r * 5 + c * 11) % 13) as f64 - 6.0) * 0.5
            };
        }
    }

    let la = ZirLayout::row_major(
        &[LayoutDim::from_usize(m), LayoutDim::from_usize(k)],
        &[None, None],
    )?;
    let lb = ZirLayout::row_major(
        &[LayoutDim::from_usize(k), LayoutDim::from_usize(n)],
        &[None, None],
    )?;
    let lc = ZirLayout::row_major(
        &[LayoutDim::from_usize(m), LayoutDim::from_usize(n)],
        &[None, None],
    )?;

    let tiled_plan = plan_tiled_matmul(
        "native_tiled_7x11x5",
        &la,
        &lb,
        &lc,
        ScalarElemType::F64,
        TileConfig {
            bm: 4,
            bn: 4,
            bk: 4,
        },
        SwizzleAddrMode::LinearStrideStep,
    )?;

    // 2. Also construct an 8x8 GF(2) XOR swizzled tiled contraction (fail-closed on LinearStrideStep!).
    let l8 = ZirLayout::row_major(
        &[LayoutDim::from_usize(8), LayoutDim::from_usize(8)],
        &[None, None],
    )?;
    let sw = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 6)?)?;
    let l8_sw = l8.with_swizzle(sw.clone());
    assert!(matches!(
        plan_tiled_matmul(
            "reject_swizzle",
            &l8_sw,
            &l8_sw,
            &l8_sw,
            ScalarElemType::F64,
            TileConfig {
                bm: 4,
                bn: 4,
                bk: 4
            },
            SwizzleAddrMode::LinearStrideStep,
        ),
        Err(LinalgLowerError::NonAffineSwizzleStrideStep { width_bits: 6 })
    ));
    let sw_plan = plan_tiled_matmul(
        "native_swizzled_8x8",
        &l8_sw,
        &l8_sw,
        &l8_sw,
        ScalarElemType::F64,
        TileConfig {
            bm: 4,
            bn: 4,
            bk: 4,
        },
        SwizzleAddrMode::ExactAffineXor,
    )?;

    // Populate logical 8x8 matrices and scatter into physical GF(2)-swizzled storage buffers.
    let a8_log: Vec<f64> = (0..64)
        .map(|i| ((i * 3 + 1) % 11) as f64 * 0.5 - 2.5)
        .collect();
    let b8_log: Vec<f64> = (0..64)
        .map(|i| ((i * 7 + 2) % 9) as f64 * 0.25 - 1.0)
        .collect();
    let mut a8_phys = vec![0.0f64; 64];
    let mut b8_phys = vec![0.0f64; 64];
    for idx in 0..64 {
        let phys = sw.apply(idx as u64) as usize;
        a8_phys[phys] = a8_log[idx];
        b8_phys[phys] = b8_log[idx];
    }

    let mut c_tiled_ref = vec![0.0f64; m * n];
    if let LinalgKernelOp::TiledGemm(ref spec) = tiled_plan.op {
        eval_layout_gemm_f64_ref(&spec.a, &spec.b, &spec.c, &a, &b, &mut c_tiled_ref)?;
    }
    let mut c8_phys_ref = vec![0.0f64; 64];
    if let LinalgKernelOp::TiledGemm(ref spec) = sw_plan.op {
        eval_layout_gemm_f64_ref(
            &spec.a,
            &spec.b,
            &spec.c,
            &a8_phys,
            &b8_phys,
            &mut c8_phys_ref,
        )?;
    }
    let mut c8_log_ref = vec![0.0f64; 64];
    for idx in 0..64 {
        c8_log_ref[idx] = c8_phys_ref[sw.apply(idx as u64) as usize];
    }

    // Emit native Cranelift `.o` and verify 0 compiler symbols + bit-exact x86_64 execution.
    let obj = emit_linalg_bundle_object(&[tiled_plan, sw_plan], OptLevel::Speed)?;
    assert!(find_disallowed_symbols(&obj, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let mut c_src = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n\
         extern int64_t native_tiled_7x11x5(int64_t, int64_t, int64_t);\n\
         extern int64_t native_swizzled_8x8(int64_t, int64_t, int64_t);\n",
    );
    push_c_u64(&mut c_src, "a7", &a);
    push_c_u64(&mut c_src, "b7", &b);
    push_c_u64(&mut c_src, "a8", &a8_phys);
    push_c_u64(&mut c_src, "b8", &b8_phys);
    c_src.push_str(
        r#"
int main(void) {
    uint64_t c7[35] = {0}, c8[64] = {0};
    native_tiled_7x11x5((int64_t)a7, (int64_t)b7, (int64_t)c7);
    native_swizzled_8x8((int64_t)a8, (int64_t)b8, (int64_t)c8);
    for (int i = 0; i < 35; i++) printf("%s%016llx", i ? " " : "", (unsigned long long)c7[i]);
    printf("\n");
    for (int i = 0; i < 64; i++) printf("%s%016llx", i ? " " : "", (unsigned long long)c8[i]);
    printf("\n");
    return 0;
}
"#,
    );
    let native_out = run_native_obj("cross_engine", &obj, &c_src)?;
    let out_lines: Vec<&str> = native_out.lines().collect();
    assert_eq!(out_lines.len(), 2);
    let got7: Vec<u64> = out_lines[0]
        .split_whitespace()
        .map(|t| u64::from_str_radix(t, 16))
        .collect::<Result<_, _>>()?;
    let got8: Vec<u64> = out_lines[1]
        .split_whitespace()
        .map(|t| u64::from_str_radix(t, 16))
        .collect::<Result<_, _>>()?;
    let exp7: Vec<u64> = c_tiled_ref.iter().map(|v| v.to_bits()).collect();
    let exp8: Vec<u64> = c8_phys_ref.iter().map(|v| v.to_bits()).collect();
    assert_eq!(
        got7, exp7,
        "native Cranelift tiled 7x11*11x5 diverged from reference bits"
    );
    assert_eq!(
        got8, exp8,
        "native Cranelift swizzled 8x8 diverged from reference bits"
    );

    // 3. Verify 4-way Zed (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
    //    matches EVERY SINGLE ELEMENT of BOTH native Cranelift outputs!
    let zed_a7 = format_zed_matrix(m, k, &a);
    let zed_b7 = format_zed_matrix(k, n, &b);
    let zed_c7 = format_zed_matrix(m, n, &c_tiled_ref);
    let zed_a8 = format_zed_matrix(8, 8, &a8_log);
    let zed_b8 = format_zed_matrix(8, 8, &b8_log);
    let zed_c8 = format_zed_matrix(8, 8, &c8_log_ref);

    let zed_src = format!(
        r#"
row_eq(a: [f64], b: [f64], i: int) -> bool =
    if a.len != b.len {{
        false
    }} else if i >= a.len {{
        true
    }} else {{
        local ai = a[i] else #outOfBounds -> 0.0;
        local bi = b[i] else #outOfBounds -> 0.0;
        ai == bi && row_eq(a, b, i + 1)
    }};

mat_eq(a: [[f64]], b: [[f64]], r: int) -> bool =
    if a.len != b.len {{
        false
    }} else if r >= a.len {{
        true
    }} else {{
        local ar = a[r] else #outOfBounds -> [];
        local br = b[r] else #outOfBounds -> [];
        row_eq(ar, br, 0) && mat_eq(a, b, r + 1)
    }};

main() -> (bool, bool) = {{
    local ok7 = match matmul({zed_a7}, {zed_b7}) {{
        #dimensionMismatch -> false,
        c -> mat_eq(c, {zed_c7}, 0),
    }};
    local ok8 = match matmul({zed_a8}, {zed_b8}) {{
        #dimensionMismatch -> false,
        c -> mat_eq(c, {zed_c8}, 0),
    }};
    (ok7, ok8)
}};
"#
    );
    assert_4way(
        "r6_linalg_cross_engine_7x11x5_and_swizzled_8x8",
        &zed_src,
        "tuple:(bool:true,bool:true)",
    )
}

#[test]
fn r6_linalg_check_and_layout_tiling_integration() -> TestRes {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner)?;
    let src = r#"
contract(a: [f64; 16, 16], b: [f64; 16, 16], d: Diagonal, x: [f64; 16]) -> f64 = {
    c = matmul(a, b);
    y = matvec(d, x);
    z = matvec(c, y);
    dot(y, z)
};
"#;
    let parsed = parse_module(FileId(1), src, &mut interner);
    assert!(parsed.errors.is_empty());
    let report = check_ast_linalg(&mut env, &parsed.arena, &parsed.top_decls, &mut interner);
    assert!(
        report.diagnostics.is_empty(),
        "diags: {:?}",
        report.diagnostics
    );
    assert_eq!(report.checked_calls, 4);

    // Pair checked 16x16 matrix shape with certified hierarchical tiling and blocked_product.
    let l16 = ZirLayout::row_major(
        &[LayoutDim::from_usize(16), LayoutDim::from_usize(16)],
        &[None, None],
    )?;
    let tiled = verify_tiled_layout_partition(&l16, 4, 4)?;
    assert_eq!(tiled.leaf_count(), 4);
    let tile_4x4 = ZirLayout::row_major(
        &[LayoutDim::from_usize(4), LayoutDim::from_usize(4)],
        &[None, None],
    )?;
    let blocked = build_blocked_tiled_layout(&tile_4x4, &tile_4x4)?;
    assert_eq!(blocked.leaf_count(), 4);
    Ok(())
}

#[test]
fn r6_linalg_layout_access_injectivity_bounds_and_ref_carrier_regressions() -> TestRes {
    // Hole 1A: forged non-injective strides (broadcast zero or overlapping) MUST be rejected
    // by `LayoutAccessPlan::validate_for_lowering`, `TiledGemm`, and `SwizzleAddrEval`.
    let l4 = ZirLayout::row_major(
        &[LayoutDim::from_usize(4), LayoutDim::from_usize(4)],
        &[None, None],
    )?;
    let base = plan_layout_access(&l4, SwizzleAddrMode::LinearStrideStep)?;
    for (rs, cs) in [(0, 1), (1, 0), (2, 1), (1, 2)] {
        let bad = LayoutAccessPlan {
            row_stride: rs,
            col_stride: cs,
            ..base.clone()
        };
        assert!(matches!(
            bad.validate_for_lowering(),
            Err(LinalgLowerError::NonInjectiveStride { .. })
        ));
        assert!(matches!(
            LinalgKernelPlan::new(
                "bad_tiled",
                LinalgKernelOp::TiledGemm(Box::new(TiledGemmPlan {
                    a: base.clone(),
                    b: base.clone(),
                    c: bad.clone(),
                    tile: TileConfig {
                        bm: 2,
                        bn: 2,
                        bk: 2
                    },
                    elem: ScalarElemType::F64,
                }))
            ),
            Err(LinalgLowerError::NonInjectiveStride { .. })
        ));
        assert!(matches!(
            LinalgKernelPlan::new(
                "bad_sw_addr",
                LinalgKernelOp::SwizzleAddrEval {
                    layout: Box::new(bad),
                }
            ),
            Err(LinalgLowerError::NonInjectiveStride { .. })
        ));
    }

    // Hole 1B: `usize -> i64` negative wraparound MUST be rejected on ALL 5 fields even when
    // `rows <= 1 || cols <= 1` (preventing `iconst.i64 -1` in `SwizzleAddrEval` / `TiledGemm`).
    let wrap_cases = [
        LayoutAccessPlan {
            rows: usize::MAX,
            cols: 0,
            row_stride: 1,
            col_stride: 1,
            offset: 0,
            ..base.clone()
        },
        LayoutAccessPlan {
            rows: 0,
            cols: usize::MAX,
            row_stride: 1,
            col_stride: 1,
            offset: 0,
            ..base.clone()
        },
        LayoutAccessPlan {
            rows: 1,
            cols: 1,
            row_stride: usize::MAX,
            col_stride: 1,
            offset: 0,
            ..base.clone()
        },
        LayoutAccessPlan {
            rows: 1,
            cols: 1,
            row_stride: 1,
            col_stride: usize::MAX,
            offset: 0,
            ..base.clone()
        },
        LayoutAccessPlan {
            rows: 0,
            cols: 0,
            row_stride: 1,
            col_stride: 1,
            offset: usize::MAX,
            ..base.clone()
        },
    ];
    for bad in wrap_cases {
        assert!(matches!(
            bad.validate_for_lowering(),
            Err(LinalgLowerError::DimensionOverflow { .. })
        ));
        assert!(matches!(
            LinalgKernelPlan::new(
                "bad_wrap",
                LinalgKernelOp::SwizzleAddrEval {
                    layout: Box::new(bad),
                }
            ),
            Err(LinalgLowerError::DimensionOverflow { .. })
        ));
    }

    // P1: every typed `eval_*_ref` oracle MUST reject wrong/mismatched `ScalarElemType` carriers
    // across EVERY operand slot (including `b_d`, `c_d`, `x_d`, `y_d`, `u_d`, `v_d`, `out`, and empty batches).
    let m_f64 = DenseMatDesc::row_major(2, 2, ScalarElemType::F64);
    let m_f32 = DenseMatDesc::row_major(2, 2, ScalarElemType::F32);
    let m_i64 = DenseMatDesc::row_major(2, 2, ScalarElemType::I64);
    let v_f64 = VecDesc::contiguous(2, ScalarElemType::F64);
    let v_f32 = VecDesc::contiguous(2, ScalarElemType::F32);
    let b_f64 = BatchedMatDesc::contiguous(2, m_f64)?;
    let b_f32 = BatchedMatDesc::contiguous(2, m_f32)?;
    let b0_f32 = BatchedMatDesc::contiguous(0, m_f32)?;
    let b0_f64 = BatchedMatDesc::contiguous(0, m_f64)?;
    let z64 = [0.0f64; 8];
    let mut o64 = [0.0f64; 8];
    let z32 = [0.0f32; 4];
    let mut o32 = [0.0f32; 4];
    let zi = [0i64; 4];
    let mut oi = [0i64; 4];

    for (a, b, c) in [
        (m_f32, m_f64, m_f64),
        (m_f64, m_f32, m_f64),
        (m_f64, m_f64, m_i64),
    ] {
        assert!(matches!(
            eval_gemm_f64_ref(a, b, c, &z64, &z64, &mut o64),
            Err(LinalgLowerError::CarrierMismatch { .. })
        ));
        assert!(matches!(
            eval_structured_matmul_f64_ref(StructuredKind::Diagonal, a, b, c, &z64, &z64, &mut o64),
            Err(LinalgLowerError::CarrierMismatch { .. })
        ));
    }
    for (a, b, c) in [
        (m_f64, m_f32, m_f32),
        (m_f32, m_f64, m_f32),
        (m_f32, m_f32, m_i64),
    ] {
        assert!(matches!(
            eval_gemm_f32_ref(a, b, c, &z32, &z32, &mut o32),
            Err(LinalgLowerError::CarrierMismatch { .. })
        ));
    }
    for (a, b, c) in [
        (m_f64, m_i64, m_i64),
        (m_i64, m_f32, m_i64),
        (m_i64, m_i64, m_f64),
    ] {
        assert!(matches!(
            eval_gemm_i64_ref(a, b, c, &zi, &zi, &mut oi),
            Err(LinalgLowerError::CarrierMismatch { .. })
        ));
    }
    for (a, b, c) in [
        (b_f32, b_f64, b_f64),
        (b_f64, b_f32, b_f64),
        (b_f64, b_f64, b_f32),
        (b0_f32, b0_f64, b0_f64),
    ] {
        assert!(matches!(
            eval_batched_gemm_f64_ref(a, b, c, &z64, &z64, &mut o64),
            Err(LinalgLowerError::CarrierMismatch { .. })
        ));
    }
    for (a, x, y) in [
        (m_f32, v_f64, v_f64),
        (m_f64, v_f32, v_f64),
        (m_f64, v_f64, v_f32),
    ] {
        assert!(matches!(
            eval_gemv_f64_ref(a, x, y, &z64, &z64, &mut o64),
            Err(LinalgLowerError::CarrierMismatch { .. })
        ));
        assert!(matches!(
            eval_structured_matvec_f64_ref(
                StructuredKind::Symmetric,
                a,
                x,
                y,
                &z64,
                &z64,
                &mut o64
            ),
            Err(LinalgLowerError::CarrierMismatch { .. })
        ));
    }
    assert!(matches!(
        eval_dot_f64_ref(v_f32, v_f64, &z64, &z64),
        Err(LinalgLowerError::CarrierMismatch { .. })
    ));
    assert!(matches!(
        eval_dot_f64_ref(v_f64, v_f32, &z64, &z64),
        Err(LinalgLowerError::CarrierMismatch { .. })
    ));
    for (u, v, o) in [
        (v_f32, v_f64, m_f64),
        (v_f64, v_f32, m_f64),
        (v_f64, v_f64, m_f32),
    ] {
        assert!(matches!(
            eval_outer_f64_ref(u, v, o, &z64, &z64, &mut o64),
            Err(LinalgLowerError::CarrierMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn r6_linalg_wired_codegen_4way_and_negative_controls() -> TestRes {
    // 1. Dense, batched 3D, structured (Diagonal/Upper/Lower/Symmetric), matvec, dot, outer,
    //    cross3, cross7, solve (with pivoting), inv, and runtime failure atoms (#dimensionMismatch,
    //    #singularMatrix) all routed through `zed-codegen/src/linalg/` with 4-way parity in BOTH
    //    `Legacy` and `DotAssign` syntax modes.
    let full_src = r#"
approx(a: f64, b: f64) -> bool = {
    local d = a - b;
    (if d < 0.0 { -d } else { d }) < 1.0e-11
};

main() -> (bool, bool, bool, bool, bool, bool, bool, bool, bool) = {
    local a = [[1.0, 2.0], [3.0, 4.0]];
    local b = [[5.0, 6.0], [7.0, 8.0]];
    local ok_mm = match matmul(a, b) {
        #dimensionMismatch -> false,
        c -> approx(c[0][0] else #outOfBounds -> 0.0, 19.0)
            && approx(c[0][1] else #outOfBounds -> 0.0, 22.0)
            && approx(c[1][0] else #outOfBounds -> 0.0, 43.0)
            && approx(c[1][1] else #outOfBounds -> 0.0, 50.0),
    };
    local ba = [[[1.0, 2.0], [3.0, 4.0]], [[2.0, 0.0], [0.0, 3.0]]];
    local bb = [[[1.0, 0.0], [0.0, 1.0]], [[4.0, 1.0], [2.0, 5.0]]];
    local ok_batch = match batched_matmul(ba, bb) {
        #dimensionMismatch -> false,
        bc -> approx(bc[0][1][1] else #outOfBounds -> 0.0, 4.0)
            && approx(bc[1][0][0] else #outOfBounds -> 0.0, 8.0)
            && approx(bc[1][1][1] else #outOfBounds -> 0.0, 15.0),
    };
    local ok_vec = match dot([1.0, 2.0, 3.0], [4.0, 5.0, 6.0]) {
        #dimensionMismatch -> false,
        s -> approx(s, 32.0),
    } && match matvec(a, [2.0, -1.0]) {
        #dimensionMismatch -> false,
        y -> approx(y[0] else #outOfBounds -> 0.0, 0.0)
            && approx(y[1] else #outOfBounds -> 0.0, 2.0),
    } && {
        local o = outer([2.0, 3.0], [5.0, 7.0]);
        approx(o[0][1] else #outOfBounds -> 0.0, 14.0)
            && approx(o[1][0] else #outOfBounds -> 0.0, 15.0)
    };
    local ok_cross = match cross3([1.0, 0.0, 0.0], [0.0, 1.0, 0.0]) {
        #dimensionMismatch -> false,
        v3 -> approx(v3[2] else #outOfBounds -> 0.0, 1.0),
    } && match cross7([1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0]) {
        #dimensionMismatch -> false,
        v7 -> approx(v7[2] else #outOfBounds -> 0.0, 1.0),
    };
    local d = Diagonal(diag: [2.0, 3.0]);
    local u = UpperTriangular(rows: [[2.0, 1.0], [99.0, 3.0]]);
    local l = LowerTriangular(rows: [[2.0, 99.0], [1.0, 3.0]]);
    local s = Symmetric(rows: [[2.0, 1.0], [1.0, 3.0]]);
    local ok_struct = match matvec(d, [4.0, 5.0]) {
        #dimensionMismatch -> false,
        y -> approx(y[0] else #outOfBounds -> 0.0, 8.0)
            && approx(y[1] else #outOfBounds -> 0.0, 15.0),
    } && match matmul(d, b) {
        #dimensionMismatch -> false,
        m -> approx(m[0][0] else #outOfBounds -> 0.0, 10.0)
            && approx(m[1][1] else #outOfBounds -> 0.0, 24.0),
    } && match matmul(u, [[1.0], [2.0]]) {
        #dimensionMismatch -> false,
        m -> approx(m[0][0] else #outOfBounds -> 0.0, 4.0)
            && approx(m[1][0] else #outOfBounds -> 0.0, 6.0),
    } && match matmul(l, [[1.0], [2.0]]) {
        #dimensionMismatch -> false,
        m -> approx(m[0][0] else #outOfBounds -> 0.0, 2.0)
            && approx(m[1][0] else #outOfBounds -> 0.0, 7.0),
    } && match matvec(s, [1.0, 2.0]) {
        #dimensionMismatch -> false,
        y -> approx(y[0] else #outOfBounds -> 0.0, 4.0)
            && approx(y[1] else #outOfBounds -> 0.0, 7.0),
    } && match matmul(s, [[1.0], [2.0]]) {
        #dimensionMismatch -> false,
        m -> approx(m[0][0] else #outOfBounds -> 0.0, 4.0)
            && approx(m[1][0] else #outOfBounds -> 0.0, 7.0),
    };
    local ok_solve = match solve([[0.0, 2.0], [1.0, 1.0]], [4.0, 3.0]) {
        #dimensionMismatch -> false,
        #singularMatrix -> false,
        x -> approx(x[0] else #outOfBounds -> 0.0, 1.0)
            && approx(x[1] else #outOfBounds -> 0.0, 2.0),
    };
    local ok_inv = match inv([[4.0, 7.0], [2.0, 6.0]]) {
        #dimensionMismatch -> false,
        #singularMatrix -> false,
        ai -> approx(ai[0][0] else #outOfBounds -> 0.0, 0.6)
            && approx(ai[0][1] else #outOfBounds -> 0.0, -0.7)
            && approx(ai[1][0] else #outOfBounds -> 0.0, -0.2)
            && approx(ai[1][1] else #outOfBounds -> 0.0, 0.4),
    };
    local ok_dim_err = match matmul([[1.0, 2.0]], [[1.0], [2.0], [3.0]]) {
        #dimensionMismatch -> true,
        _ -> false,
    };
    local ok_sing_err = match solve([[1.0, 2.0], [2.0, 4.0]], [3.0, 6.0]) {
        #singularMatrix -> true,
        _ -> false,
    };
    (ok_mm, ok_batch, ok_vec, ok_cross, ok_struct, ok_solve, ok_inv, ok_dim_err, ok_sing_err)
};
"#;
    let want_all = "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)";
    assert_4way_both_modes("r6_linalg_wired_all_ops", full_src, want_all)?;
    verify_wired_linalg_kernel_counts(full_src, 10)?;
    Ok(())
}

fn verify_wired_linalg_kernel_counts(src: &str, min_kernels: usize) -> TestRes {
    let dot = to_dot_assign(src);
    let unit = compile_source("wired_linalg.zed", &dot, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_pre = run_jit(
        &unit,
        &RunConfig {
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    let jit_post = run_jit(
        &unit,
        &RunConfig {
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert!(
        jit_pre.opt_stats.linalg_kernels_lowered >= min_kernels,
        "expected >= {min_kernels} pre-PE linalg kernels, got {}",
        jit_pre.opt_stats.linalg_kernels_lowered
    );
    assert!(
        jit_post.opt_stats.linalg_kernels_lowered >= min_kernels,
        "expected >= {min_kernels} post-PE linalg kernels, got {}",
        jit_post.opt_stats.linalg_kernels_lowered
    );
    assert_eq!(jit_pre.live_objects, 0);
    assert_eq!(jit_post.live_objects, 0);
    let tmp = TempDirGuard::new("wired_aot")?;
    let aot = build_aot(&unit, &BuildConfig::new(tmp.0.join("wired_linalg")))?;
    assert!(aot.opt_stats.linalg_kernels_lowered >= min_kernels);
    assert!(aot.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn r6_linalg_wired_swizzled_tiled_and_negative_controls() -> TestRes {
    // Static-shape tiled GEMM + GF(2) XOR swizzled layout end-to-end through `compile_source`.
    let tiled_sw_src = r#"
type Sw4 = [[f64]] with layout(((4, 4), (4, 1)), swizzle(2, 0, 2, 4));
type Mat4 = [[f64]] with layout(((4, 4), (4, 1)));

run_sw(a: Sw4, b: Mat4) -> [[f64]] | #dimensionMismatch = matmul(a, b);

main() -> bool = {
    local a: Sw4 = [
        [1.0, 2.0, 0.0, 1.0],
        [0.0, 1.0, 3.0, 0.0],
        [2.0, 0.0, 1.0, 2.0],
        [1.0, 1.0, 1.0, 1.0]
    ];
    local b: Mat4 = [
        [1.0, 0.0, 2.0, 0.0],
        [0.0, 1.0, 0.0, 1.0],
        [1.0, 2.0, 1.0, 0.0],
        [0.0, 1.0, 1.0, 2.0]
    ];
    match run_sw(a, b) {
        #dimensionMismatch -> false,
        c -> (c[0][0] else #outOfBounds -> 0.0) == 1.0
            && (c[0][2] else #outOfBounds -> 0.0) == 3.0
            && (c[1][1] else #outOfBounds -> 0.0) == 7.0
            && (c[3][3] else #outOfBounds -> 0.0) == 3.0,
    }
};
"#;
    assert_4way_both_modes(
        "r6_linalg_wired_swizzled_tiled_4x4",
        tiled_sw_src,
        "bool:true",
    )?;
    let tiled_sw_dot = to_dot_assign(tiled_sw_src);
    let sw_unit = compile_source_with_mode(
        "swizzled_4x4.zed",
        &tiled_sw_dot,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !sw_unit.has_errors(),
        "{}",
        sw_unit.render_diagnostics(DiagFormat::Plain)
    );
    let sw_run = run_jit(&sw_unit, &RunConfig::default(), None)?;
    assert!(sw_run.opt_stats.linalg_kernels_lowered >= 1);
    assert_eq!(sw_run.live_objects, 0);

    // Static negative control: compile-time mismatched matrix contraction shapes MUST be rejected.
    let bad_shape = r#"
bad_mm(a: [f64; 3, 4], b: [f64; 5, 2]) -> [[f64]] | #dimensionMismatch = matmul(a, b);
"#;
    let bad_unit = compile_source("bad_mm.zed", bad_shape, CompileConfig::default())?;
    assert!(
        bad_unit.has_errors(),
        "mismatched static shapes [3,4] * [5,2] must fail type/shape checking"
    );
    Ok(())
}
