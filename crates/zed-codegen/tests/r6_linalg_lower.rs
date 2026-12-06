//! Native Cranelift SSA lowering, BLAS strided descriptor validation, cache-blocked
//! affine tiling, normative `is_affine == false` GF(2) XOR swizzle guard, and
//! bit-exact x86_64 execution tests (`R6-02a/linalg-lower`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::linalg::*;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, find_disallowed_symbols, list_elf_symbols};
use zed_hash::FastHashMap;
use zed_num::Int;
use zed_zir::layout::{
    LayoutDim, LayoutDimVar, LayoutMode, LayoutSwizzle, SwizzleSpec, ZirLayout, eval_layout_offset,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-linalg-lower-{tag}-{}-{seq}",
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

fn dm(r: usize, c: usize, rs: isize, cs: isize) -> DenseMatDesc {
    DenseMatDesc::strided(r, c, rs, cs, ScalarElemType::F64)
}
fn rm(r: usize, c: usize) -> DenseMatDesc {
    DenseMatDesc::row_major(r, c, ScalarElemType::F64)
}
fn bm(batch: usize, batch_stride: isize, mat: DenseMatDesc) -> BatchedMatDesc {
    BatchedMatDesc {
        batch,
        batch_stride,
        mat,
    }
}
fn lp_mod(b: &LayoutAccessPlan, dims: [usize; 5]) -> LayoutAccessPlan {
    LayoutAccessPlan {
        rows: dims[0],
        cols: dims[1],
        row_stride: dims[2],
        col_stride: dims[3],
        offset: dims[4],
        ..b.clone()
    }
}
fn gemm_p(s: &str, m: [DenseMatDesc; 3]) -> Result<LinalgKernelPlan, LinalgLowerError> {
    LinalgKernelPlan::new(
        s,
        LinalgKernelOp::Gemm {
            a: m[0],
            b: m[1],
            c: m[2],
        },
    )
}
fn tiled_p(
    s: &str,
    l: [&ZirLayout; 3],
    mode: SwizzleAddrMode,
) -> Result<LinalgKernelPlan, LinalgLowerError> {
    plan_tiled_matmul(s, l[0], l[1], l[2], ScalarElemType::F64, tc(4, 4, 4), mode)
}
fn eval_tiled_ref(
    p: &LinalgKernelPlan,
    a: &[f64],
    b: &[f64],
    c: &mut [f64],
) -> Result<(), LinalgLowerError> {
    if let LinalgKernelOp::TiledGemm(spec) = &p.op {
        eval_layout_gemm_f64_ref(&spec.a, &spec.b, &spec.c, a, b, c)?;
    }
    Ok(())
}
fn vc(len: usize) -> VecDesc {
    VecDesc::contiguous(len, ScalarElemType::F64)
}
fn vs(len: usize, stride: isize) -> VecDesc {
    VecDesc::strided(len, stride, ScalarElemType::F64)
}
fn tc(bm: usize, bn: usize, bk: usize) -> TileConfig {
    TileConfig { bm, bn, bk }
}
fn assert_neg<T>(r: Result<T, LinalgLowerError>) {
    assert!(matches!(r, Err(LinalgLowerError::NegativeStride { .. })));
}
fn assert_ovf<T>(r: Result<T, LinalgLowerError>) {
    assert!(matches!(r, Err(LinalgLowerError::DimensionOverflow { .. })));
}
fn assert_noninj<T>(r: Result<T, LinalgLowerError>) {
    assert!(matches!(
        r,
        Err(LinalgLowerError::NonInjectiveStride { .. })
    ));
}
fn assert_dim<T>(r: Result<T, LinalgLowerError>) {
    assert!(matches!(r, Err(LinalgLowerError::DimensionMismatch { .. })));
}
fn assert_unsup<T>(r: Result<T, LinalgLowerError>) {
    assert!(matches!(r, Err(LinalgLowerError::UnsupportedLayout { .. })));
}
fn assert_invsym<T>(r: Result<T, LinalgLowerError>) {
    assert!(matches!(r, Err(LinalgLowerError::InvalidSymbol { .. })));
}
fn assert_cm<T>(r: Result<T, LinalgLowerError>) {
    assert!(matches!(r, Err(LinalgLowerError::CarrierMismatch { .. })));
}
fn assert_non_affine<T>(r: Result<T, LinalgLowerError>, bits: u8) {
    assert!(
        matches!(r, Err(LinalgLowerError::NonAffineSwizzleStrideStep { width_bits }) if width_bits == bits)
    );
}

fn row_layout_2d(rows: usize, cols: usize) -> Result<ZirLayout, Box<dyn Error>> {
    Ok(ZirLayout::row_major(
        &[LayoutDim::from_usize(rows), LayoutDim::from_usize(cols)],
        &[None, None],
    )?)
}

fn run_c_harness(tag: &str, obj_bytes: &[u8], c_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let (obj_p, c_p, bin_p) = (tmp.0.join("k.o"), tmp.0.join("h.c"), tmp.0.join("h"));
    fs::write(&obj_p, obj_bytes)?;
    fs::write(&c_p, c_src)?;
    let cc = Command::new("cc")
        .args(["-O1"])
        .args([&c_p, &obj_p])
        .arg("-o")
        .arg(&bin_p)
        .output()?;
    if !cc.status.success() {
        return Err(format!("cc failed: {}", String::from_utf8_lossy(&cc.stderr)).into());
    }
    let out = Command::new(&bin_p).output()?;
    if !out.status.success() {
        return Err(format!("harness failed: {}", String::from_utf8_lossy(&out.stderr)).into());
    }
    Ok(String::from_utf8(out.stdout)?)
}

fn push_arr(out: &mut String, ty: &str, name: &str, vals: &[u64], fmt_u32: bool) {
    let _ = write!(out, "static {ty} {name}[{}] = {{", vals.len().max(1));
    for (i, &v) in vals.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        if fmt_u32 {
            let _ = write!(out, "0x{v:08x}U");
        } else {
            let _ = write!(out, "0x{v:016x}ULL");
        }
    }
    out.push_str("};\n");
}
fn push_f64_arr(out: &mut String, name: &str, vals: &[f64]) {
    let bits: Vec<u64> = vals.iter().map(|v| v.to_bits()).collect();
    push_arr(out, "uint64_t", name, &bits, false);
}

fn parse_hex(line: &str) -> Result<Vec<u64>, Box<dyn Error>> {
    line.split_whitespace()
        .map(|t| u64::from_str_radix(t.trim_start_matches("0x"), 16).map_err(Into::into))
        .collect()
}

fn assert_f64_bits(label: &str, got: &[u64], exp: &[f64]) {
    assert_eq!(got.len(), exp.len(), "{label}: len mismatch");
    for (i, (&gb, &ev)) in got.iter().zip(exp).enumerate() {
        let gv = f64::from_bits(gb);
        if ev.is_nan() {
            assert!(gv.is_nan(), "{label}[{i}]: expected NaN, got {gv}");
        } else {
            assert_eq!(gb, ev.to_bits(), "{label}[{i}]: got={gv} vs exp={ev}");
        }
    }
}

#[test]
fn r6_linalg_descriptors_plans_and_aliasing_validation() -> TestRes {
    for (e, sz, l2, s) in [
        (ScalarElemType::F64, 8, 3, "f64"),
        (ScalarElemType::F32, 4, 2, "f32"),
        (ScalarElemType::I64, 8, 3, "i64"),
    ] {
        assert_eq!((e.byte_size(), e.log2_bytes(), e.as_str()), (sz, l2, s));
    }

    let imax = i64::MAX as usize;
    assert_eq!(rm(0, 5).required_elems()?, 0);
    rm(0, 5).validate()?;
    rm(1, 1).validate()?;
    for bad in [dm(2, 2, -1, 1), dm(2, 2, 2, -3)] {
        assert_neg(bad.validate());
    }
    for bad in [
        dm(2, 2, 0, 1),
        dm(2, 2, 2, 0),
        dm(3, 4, 2, 1),
        dm(4, 3, 1, 2),
    ] {
        assert_noninj(bad.validate());
    }
    for bad in [
        dm(usize::MAX, 1, 1, 1),
        dm(1, usize::MAX, 1, 1),
        dm(imax / 2, 2, 8, 16),
    ] {
        assert_ovf(bad.validate());
    }
    for bad in [
        dm(imax, 1, 4, 1),
        dm(1, imax, 1, 4),
        dm(imax / 2 + 10, imax / 2 + 10, 2, 2),
    ] {
        assert_ovf(bad.required_elems());
    }
    for bad in [dm(imax / 8 + 1, 1, 1, 1), dm(imax / 2, 1, 2, 1)] {
        assert_ovf(bad.required_bytes());
    }

    let m2 = rm(2, 2);
    assert_eq!(BatchedMatDesc::contiguous(3, m2)?.batch_stride, 4);
    bm(0, 0, m2).validate()?;
    assert_neg(bm(2, -1, m2).validate());
    assert_noninj(bm(2, 3, m2).validate());
    for bad in [
        bm(usize::MAX, 4, m2),
        bm(imax, 8, m2),
        bm(imax / 4, 4, m2),
        bm(imax / 20, 4, m2),
    ] {
        assert_ovf(bad.validate());
    }
    let huge_f32 = DenseMatDesc::strided((isize::MAX as usize) / 2, 1, 2, 1, ScalarElemType::F32);
    assert!(BatchedMatDesc::contiguous(2, huge_f32).is_err());

    let v0 = vc(0);
    v0.validate()?;
    assert_eq!(v0.required_elems()?, 0);
    let v_neg = vs(4, -2);
    assert_neg(v_neg.validate());
    assert_neg(v_neg.required_elems());
    assert_noninj(vs(4, 0).validate());
    assert_ovf(vs(usize::MAX, 1).validate());
    for (n, st) in [(imax, 4), (imax / 2, 1), (imax / 4, 1)] {
        assert_ovf(vs(n, st).required_elems());
    }

    let (s0, s1, s2, emp) = (
        BufferSpan::new(100, 64),
        BufferSpan::new(164, 64),
        BufferSpan::new(132, 32),
        BufferSpan::new(100, 0),
    );
    assert!(!s0.overlaps(s1)? && s0.overlaps(s2)? && !emp.overlaps(s0)? && !s0.overlaps(emp)?);
    let ovf_s = BufferSpan::new(usize::MAX - 4, 16);
    assert!(ovf_s.overlaps(s0).is_err() && s0.overlaps(ovf_s).is_err());
    check_non_aliasing_output(&[s0, s0], s1)?;
    assert!(matches!(
        check_non_aliasing_output(&[s0, s1], s2),
        Err(LinalgLowerError::OutputAliasing { input_index: 0 })
    ));
    assert!(matches!(
        check_non_aliasing_output(&[s1, s2], s0),
        Err(LinalgLowerError::OutputAliasing { input_index: 1 })
    ));

    TileConfig::DEFAULT.validate()?;
    for bm_v in [0usize, usize::MAX] {
        assert!(matches!(
            tc(bm_v, 4, 4).validate(),
            Err(LinalgLowerError::InvalidTileConfig { .. })
        ));
    }
    let (m2_f32, m3, v2, v3) = (
        DenseMatDesc::row_major(2, 2, ScalarElemType::F32),
        rm(3, 2),
        vc(2),
        vc(3),
    );
    for sym in ["", "bad-sym"] {
        assert_invsym(gemm_p(sym, [m2, m2, m2]));
    }
    assert_cm(gemm_p("ce", [m2, m2_f32, m2]));
    let (bad_neg, v_f32, v_bad) = (
        dm(2, 2, -1, 1),
        VecDesc::contiguous(2, ScalarElemType::F32),
        vs(2, -1),
    );
    let op_gv = |a, x, y| LinalgKernelOp::Gemv { a, x, y };
    let op_ou = |u, v, out| LinalgKernelOp::Outer { u, v, out };
    let op_dt = |u, v| LinalgKernelOp::Dot { u, v };
    for op in [
        LinalgKernelOp::Gemm {
            a: bad_neg,
            b: m2,
            c: m2,
        },
        LinalgKernelOp::BatchedGemm {
            a: bm(2, -1, m2),
            b: bm(2, 4, m2),
            c: bm(2, 4, m2),
        },
        op_gv(bad_neg, v2, v2),
        op_gv(m2, v_bad, v2),
        op_gv(m2, v_f32, v2),
        op_dt(v_bad, v2),
        op_dt(v_f32, v2),
        op_ou(v2, v2, bad_neg),
        op_ou(v_bad, v2, m2),
        op_ou(v_f32, v2, m2),
    ] {
        assert!(LinalgKernelPlan::new("bad_op", op).is_err());
    }
    for op in [
        LinalgKernelOp::Gemm {
            a: m2,
            b: m3,
            c: m2,
        },
        LinalgKernelOp::BatchedGemm {
            a: BatchedMatDesc::contiguous(2, m2)?,
            b: BatchedMatDesc::contiguous(3, m2)?,
            c: BatchedMatDesc::contiguous(2, m2)?,
        },
        op_gv(m2, v3, v2),
        op_dt(v2, v3),
        op_ou(v2, v3, m2),
        LinalgKernelOp::StructuredMatmul {
            kind: StructuredKind::Diagonal,
            a: m3,
            b: m2,
            c: m3,
        },
        LinalgKernelOp::StructuredMatvec {
            kind: StructuredKind::Symmetric,
            a: m3,
            x: v2,
            y: v3,
        },
    ] {
        assert_dim(LinalgKernelPlan::new("err_op", op));
    }
    let dup = gemm_p("dup", [m2, m2, m2])?;
    assert_invsym(emit_linalg_bundle_object(&[], OptLevel::Speed));
    assert_invsym(emit_linalg_bundle_object(
        &[dup.clone(), dup],
        OptLevel::Speed,
    ));
    let inv_p = LinalgKernelPlan {
        symbol: String::new(),
        op: LinalgKernelOp::Gemm {
            a: m2,
            b: m2,
            c: m2,
        },
    };
    assert_invsym(compile_linalg_kernel_jit(&inv_p, OptLevel::Speed));
    assert_invsym(emit_linalg_kernel_object(&inv_p, OptLevel::Speed));
    assert_invsym(dump_linalg_kernel_clif(&inv_p));
    Ok(())
}

#[test]
fn r6_linalg_swizzle_guard_tiling_and_reference_error_paths() -> TestRes {
    let base_8x8 = row_layout_2d(8, 8)?;
    let sw_spec = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 6)?)?;
    let sw_gen = LayoutSwizzle::from_gf2_masks(6, vec![1, 2, 4, 9, 18, 44])?;
    let sw_id = LayoutSwizzle::from_gf2_masks(6, (0..6).map(|j| 1u64 << j).collect())?;
    let (l_spec, l_gen, l_id) = (
        base_8x8.clone().with_swizzle(sw_spec),
        base_8x8.clone().with_swizzle(sw_gen),
        base_8x8.clone().with_swizzle(sw_id),
    );
    assert!(!l_spec.is_affine() && !l_gen.is_affine() && l_id.is_affine());

    validate_stride_step_eligible(&l_id)?;
    assert!(plan_layout_access(&l_id, SwizzleAddrMode::LinearStrideStep)?.is_affine);
    assert_non_affine(validate_stride_step_eligible(&l_spec), 6);
    assert_non_affine(
        plan_layout_access(&l_spec, SwizzleAddrMode::LinearStrideStep),
        6,
    );
    for ls in [
        [&l_spec, &base_8x8, &base_8x8],
        [&base_8x8, &l_spec, &base_8x8],
        [&base_8x8, &base_8x8, &l_spec],
    ] {
        assert_non_affine(tiled_p("b", ls, SwizzleAddrMode::LinearStrideStep), 6);
    }
    assert_non_affine(
        plan_swizzle_addr_eval("b", &l_gen, SwizzleAddrMode::LinearStrideStep),
        6,
    );
    assert_non_affine(verify_tiled_layout_partition(&l_spec, 4, 4), 6);

    let p_spec = plan_swizzle_addr_eval("sw_spec", &l_spec, SwizzleAddrMode::ExactAffineXor)?;
    let p_gen = plan_swizzle_addr_eval("sw_gen", &l_gen, SwizzleAddrMode::ExactAffineXor)?;
    let (cs, cg) = (
        dump_linalg_kernel_clif(&p_spec)?,
        dump_linalg_kernel_clif(&p_gen)?,
    );
    assert!(
        cs.contains("bxor") && cs.contains("ushr") && cg.contains("bxor") && cg.contains("band")
    );

    let sw_obj = emit_linalg_bundle_object(&[p_spec, p_gen], OptLevel::Speed)?;
    assert!(find_disallowed_symbols(&sw_obj, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let c_sw = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t sw_spec(int64_t,int64_t);\nextern int64_t sw_gen(int64_t,int64_t);\nint main(void){for(int64_t r=0;r<8;r++)for(int64_t c=0;c<8;c++)printf(\"%llx %llx\\n\",(unsigned long long)sw_spec(r,c),(unsigned long long)sw_gen(r,c));return 0;}\n";
    let sw_out = run_c_harness("swizzle_addr", &sw_obj, c_sw)?;
    let env: FastHashMap<LayoutDimVar, Int> = FastHashMap::default();
    let lines: Vec<&str> = sw_out.lines().collect();
    assert_eq!(lines.len(), 64);
    for r in 0..8u64 {
        for c in 0..8u64 {
            let pair = parse_hex(lines[(r * 8 + c) as usize])?;
            assert_eq!(
                Int::from(pair[0]),
                eval_layout_offset(&l_spec, &[Int::from(r), Int::from(c)], &env)?
            );
            assert_eq!(
                Int::from(pair[1]),
                eval_layout_offset(&l_gen, &[Int::from(r), Int::from(c)], &env)?
            );
        }
    }

    assert_eq!(
        verify_tiled_layout_partition(&base_8x8, 4, 4)?.leaf_count(),
        4
    );
    assert!(verify_tiled_layout_partition(&base_8x8, 3, 3).is_err());
    let tile_4 = row_layout_2d(4, 4)?;
    assert_eq!(
        build_blocked_tiled_layout(&tile_4, &row_layout_2d(2, 2)?)?.leaf_count(),
        4
    );

    let l1 = ZirLayout::new(LayoutMode::leaf(LayoutDim::from_usize(8), LayoutDim::one()));
    assert!(build_blocked_tiled_layout(&l1, &row_layout_2d(2, 2)?).is_err());
    let noninj_l = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(LayoutDim::from_usize(4), LayoutDim::from_usize(2)),
        LayoutMode::leaf(LayoutDim::from_usize(4), LayoutDim::one()),
    ]));
    assert!(matches!(
        plan_layout_access(&noninj_l, SwizzleAddrMode::LinearStrideStep),
        Err(LinalgLowerError::Layout(_))
    ));
    let huge_l = row_layout_2d(2, 2)?.with_offset(LayoutDim::Static(Int::from(u128::MAX)));
    assert_ovf(plan_layout_access(
        &huge_l,
        SwizzleAddrMode::LinearStrideStep,
    ));
    let hi_off_l = row_layout_2d(2, 2)?.with_offset(LayoutDim::from_usize((i64::MAX as usize) / 4));
    assert_ovf(plan_layout_access(
        &hi_off_l,
        SwizzleAddrMode::LinearStrideStep,
    ));
    let sym_l = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(LayoutDim::var(LayoutDimVar(1)), LayoutDim::from_usize(4)),
        LayoutMode::leaf(LayoutDim::from_usize(4), LayoutDim::one()),
    ]));
    assert_unsup(plan_layout_access(&l1, SwizzleAddrMode::LinearStrideStep));
    assert_unsup(plan_layout_access(
        &sym_l,
        SwizzleAddrMode::LinearStrideStep,
    ));

    let mut forged = plan_layout_access(&l_spec, SwizzleAddrMode::ExactAffineXor)?;
    if let Some(ref mut sw) = forged.swizzle {
        sw.is_identity = true;
    }
    assert!(matches!(
        forged.validate_for_lowering(),
        Err(LinalgLowerError::Layout(_))
    ));
    let mut forged = plan_layout_access(&l_spec, SwizzleAddrMode::ExactAffineXor)?;
    forged.is_affine = true;
    assert_unsup(forged.validate_for_lowering());
    (forged.is_affine, forged.mode) = (false, SwizzleAddrMode::LinearStrideStep);
    assert_non_affine(forged.validate_for_lowering(), 6);
    (forged.swizzle, forged.mode) = (None, SwizzleAddrMode::ExactAffineXor);
    assert_unsup(forged.validate_for_lowering());

    // Incompatible redeclaration via `lower_linalg_plan_into_module` covers `declare_function` & `Codegen`.
    let isa = cranelift_native::builder()
        .map_err(|e| e.to_string())?
        .finish(cranelift_codegen::settings::Flags::new(
            cranelift_codegen::settings::builder(),
        ))?;
    let mut obj_m = cranelift_object::ObjectModule::new(cranelift_object::ObjectBuilder::new(
        isa,
        "t",
        cranelift_module::default_libcall_names(),
    )?);
    let c2 = plan_swizzle_addr_eval("clash", &base_8x8, SwizzleAddrMode::LinearStrideStep)?;
    let c3 = gemm_p("clash", [rm(2, 2), rm(2, 2), rm(2, 2)])?;
    lower_linalg_plan_into_module(&mut obj_m, &c2)?;
    assert!(matches!(
        lower_linalg_plan_into_module(&mut obj_m, &c2),
        Err(LinalgLowerError::Codegen(_))
    ));
    assert!(matches!(
        lower_linalg_plan_into_module(&mut obj_m, &c3),
        Err(LinalgLowerError::Codegen(_))
    ));

    let blp = plan_layout_access(&base_8x8, SwizzleAddrMode::LinearStrideStep)?;
    let empty_lp = lp_mod(&blp, [0, 8, 8, 1, 0]);
    assert_eq!(
        (empty_lp.max_raw_offset()?, empty_lp.required_elems()?),
        (0, 0)
    );
    assert_ovf(lp_mod(&blp, [usize::MAX, 8, 4, 1, 0]).max_raw_offset());
    assert_ovf(lp_mod(&blp, [usize::MAX, 8, 4, 1, 0]).required_elems());
    assert_ovf(lp_mod(&blp, [2, usize::MAX, 8, 4, 0]).max_raw_offset());
    assert_ovf(lp_mod(&blp, [2, 2, 1, 1, usize::MAX]).max_raw_offset());
    assert_ovf(lp_mod(&blp, [2, 2, 1, 1, usize::MAX - 2]).required_elems());
    assert_ovf(lp_mod(&blp, [2, 2, 2, 1, (i64::MAX as usize) / 4]).validate_for_lowering());
    let sw_lp = plan_layout_access(&l_spec, SwizzleAddrMode::ExactAffineXor)?;
    assert_ovf(lp_mod(&sw_lp, [1, 1, 1, 1, usize::MAX - 63]).required_elems());

    let lp_4 = plan_layout_access(&tile_4, SwizzleAddrMode::LinearStrideStep)?;
    let mk_tg = |a, b, c, t| {
        LinalgKernelPlan::new(
            "tg",
            LinalgKernelOp::TiledGemm(Box::new(TiledGemmPlan {
                a,
                b,
                c,
                tile: t,
                elem: ScalarElemType::F64,
            })),
        )
    };
    assert_dim(mk_tg(blp.clone(), lp_4.clone(), blp.clone(), tc(4, 4, 4)));
    assert_unsup(mk_tg(forged.clone(), blp.clone(), blp.clone(), tc(4, 4, 4)));
    assert!(mk_tg(blp.clone(), blp.clone(), blp.clone(), tc(0, 4, 4)).is_err());
    for cols in [usize::MAX, (i64::MAX as usize) - 1] {
        assert_ovf(mk_tg(
            lp_mod(&blp, [0, cols, 1, 1, 0]),
            lp_mod(&blp, [cols, 0, 1, 1, 0]),
            lp_mod(&blp, [0, 0, 1, 1, 0]),
            tc(1, 1, 4),
        ));
    }

    let (d4, d3, d2, d2_f32, bad_d) = (
        rm(4, 4),
        rm(3, 4),
        rm(2, 2),
        DenseMatDesc::row_major(2, 2, ScalarElemType::F32),
        dm(2, 2, -1, 1),
    );
    let ct = check_tile_and_stride_zero_alloc;
    ct(&d4, &d4, &d4, tc(2, 2, 2), true)?;
    assert_non_affine(ct(&d4, &d4, &d4, tc(2, 2, 2), false), 0);
    assert_neg(ct(&bad_d, &d4, &d4, tc(2, 2, 2), true));
    assert!(ct(&d4, &d4, &d4, tc(0, 2, 2), true).is_err());
    assert!(ct(&d2, &d2_f32, &d2, tc(2, 2, 2), true).is_err());
    assert_dim(ct(&d4, &d3, &d4, tc(2, 2, 2), true));
    let (dzh, dhz, dzz) = (
        dm(0, (i64::MAX as usize) - 1, 1, 1),
        dm((i64::MAX as usize) - 1, 0, 1, 1),
        dm(0, 0, 1, 1),
    );
    assert_ovf(ct(&dzh, &dhz, &dzz, tc(1, 1, 4), true));

    let (v2, v3, vb, z) = (vc(2), vc(3), vs(2, -1), [0.0f64; 64]);
    let mut o = [0.0f64; 64];
    let sd = StructuredKind::Diagonal;
    let (eg, el, eb) = (
        eval_gemm_f64_ref,
        eval_layout_gemm_f64_ref,
        eval_batched_gemm_f64_ref,
    );
    let (ev, ed, eo) = (eval_gemv_f64_ref, eval_dot_f64_ref, eval_outer_f64_ref);
    let (esm, esv) = (
        eval_structured_matmul_f64_ref,
        eval_structured_matvec_f64_ref,
    );
    assert_neg(eg(bad_d, d2, d2, &z, &z, &mut o));
    assert_dim(eg(d2, d2, d2, &z[..2], &z[..4], &mut o[..4]));
    assert_dim(eg(d2, d3, d2, &z[..4], &z, &mut o[..4]));
    let (ef, ei) = (eval_gemm_f32_ref, eval_gemm_i64_ref);
    let d2_i64 = DenseMatDesc::row_major(2, 2, ScalarElemType::I64);
    assert_dim(ef(
        d2_f32,
        d2_f32,
        d2_f32,
        &[0.0; 1],
        &[0.0; 4],
        &mut [0.0; 4],
    ));
    assert_dim(ei(d2_i64, d2_i64, d2_i64, &[0; 1], &[0; 4], &mut [0; 4]));
    assert_cm(ei(d2, d2_i64, d2_i64, &[0; 4], &[0; 4], &mut [0; 4]));
    assert_unsup(el(&forged, &blp, &blp, &z, &z, &mut o));
    assert_dim(el(&blp, &blp, &blp, &z[..4], &z, &mut o));
    assert_dim(el(&blp, &lp_4, &blp, &z, &z, &mut o));
    let b2 = BatchedMatDesc::contiguous(2, d2)?;
    let b3 = BatchedMatDesc::contiguous(3, d2)?;
    let b0 = BatchedMatDesc::contiguous(0, d2)?;
    let b2_3 = BatchedMatDesc::contiguous(2, d3)?;
    assert_neg(eb(bm(2, -1, d2), b2, b2, &z, &z, &mut o));
    assert_dim(eb(b2, b3, b2, &z[..8], &z, &mut o[..8]));
    assert_dim(eb(b2, b2, b2, &z[..5], &z[..8], &mut o[..8]));
    assert_dim(eb(b2, b2_3, b2, &z, &z, &mut o));
    eb(b0, b0, b0, &[], &[], &mut [])?;
    assert_neg(ev(bad_d, v2, v2, &z, &z, &mut o));
    assert_dim(ev(d2, v2, v2, &z[..1], &z, &mut o));
    assert_neg(ev(d2, vb, v2, &z, &z, &mut o));
    assert_dim(ev(d2, v2, v2, &z, &z[..1], &mut o));
    assert_dim(ev(d2, v3, v2, &z[..4], &z[..3], &mut o[..2]));
    assert_neg(ed(vb, v2, &z, &z));
    assert_dim(ed(v2, v2, &z[..1], &z));
    assert_dim(ed(v2, v3, &z[..2], &z[..3]));
    assert_neg(eo(v2, v2, bad_d, &z, &z, &mut o));
    assert_dim(eo(v2, v2, d2, &z, &z, &mut o[..1]));
    assert_neg(eo(vb, v2, d2, &z, &z, &mut o));
    assert_dim(eo(v2, v2, d2, &z[..1], &z, &mut o));
    assert_dim(eo(v2, v3, d2, &z[..2], &z[..3], &mut o[..4]));
    let (vf, bf) = (
        VecDesc::contiguous(2, ScalarElemType::F32),
        BatchedMatDesc::contiguous(2, d2_f32)?,
    );
    assert_cm(eb(bf, b2, b2, &z, &z, &mut o));
    assert_cm(ev(d2_f32, v2, v2, &z, &z, &mut o));
    assert_cm(ev(d2, vf, v2, &z, &z, &mut o));
    assert_cm(ed(vf, v2, &z, &z));
    assert_cm(eo(v2, v2, d2_f32, &z, &z, &mut o));
    assert_cm(eo(vf, v2, d2, &z, &z, &mut o));
    assert_cm(esm(sd, d2, d2_f32, d2, &z, &z, &mut o));
    assert_noninj(lp_mod(&blp, [4, 4, 0, 1, 0]).validate_for_lowering());
    assert_noninj(lp_mod(&blp, [4, 4, 2, 1, 0]).validate_for_lowering());
    assert_ovf(lp_mod(&blp, [1, 1, usize::MAX, 1, 0]).validate_for_lowering());
    assert_dim(esm(sd, d3, d2, d3, &z, &z, &mut o));
    assert_dim(esm(sd, d2, d2, d2, &z[..1], &z, &mut o));
    assert_dim(esv(sd, d3, v2, v3, &z, &z, &mut o));
    assert_dim(esv(sd, d2, v3, v2, &z, &z, &mut o));
    Ok(())
}

#[test]
fn r6_linalg_native_cranelift_execution_bit_exact_parity_all_kernels() -> TestRes {
    let (a_rm_d, b_rm_d, c_rm_d) = (rm(4, 3), rm(3, 3), rm(4, 3));
    let q = f64::NAN;
    let a_rm = vec![
        1.0e16, 1.0, -1.0e16, -0.0, 0.0, 0.0, 1.5, -2.25, 3.75, q, 1.0, 2.0,
    ];
    let b_rm = vec![1.0, -1.0, 0.5, 1.0, 2.0, -0.25, 1.0, 0.0, 4.0];
    let mut c_rm_ref = vec![0.0; 12];
    eval_gemm_f64_ref(a_rm_d, b_rm_d, c_rm_d, &a_rm, &b_rm, &mut c_rm_ref)?;

    let cm = |r, c| DenseMatDesc::col_major(r, c, ScalarElemType::F64);
    let (a_cm_d, b_cm_d, c_cm_d) = (cm(3, 4), cm(4, 2), cm(3, 2));
    let a_cm: Vec<f64> = (0..12).map(|i| (i as f64) * 0.5 - 2.0).collect();
    let b_cm: Vec<f64> = (0..8).map(|i| 1.25 - (i as f64) * 0.3).collect();
    let mut c_cm_ref = vec![0.0; 6];
    eval_gemm_f64_ref(a_cm_d, b_cm_d, c_cm_d, &a_cm, &b_cm, &mut c_cm_ref)?;

    let (a_st_d, b_st_d, c_st_d) = (dm(2, 3, 5, 1), dm(3, 2, 4, 2), dm(2, 2, 4, 2));
    let a_st: Vec<f64> = (0..10).map(|i| (i as f64) + 0.25).collect();
    let b_st: Vec<f64> = (0..12).map(|i| (i as f64) * -0.5 + 3.0).collect();
    let mut c_st_ref = vec![-99.0; 8];
    eval_gemm_f64_ref(a_st_d, b_st_d, c_st_d, &a_st, &b_st, &mut c_st_ref)?;

    let la_7 = row_layout_2d(7, 11)?.with_offset(LayoutDim::from_usize(2));
    let (lb_11, lc_7) = (
        row_layout_2d(11, 5)?,
        row_layout_2d(7, 5)?.with_offset(LayoutDim::from_usize(1)),
    );
    let plan_fr = tiled_p(
        "k_tiled_fringe",
        [&la_7, &lb_11, &lc_7],
        SwizzleAddrMode::LinearStrideStep,
    )?;
    let mut a_fr: Vec<f64> = (0..79)
        .map(|i| ((i * 7) % 19) as f64 * 0.25 - 2.0)
        .collect();
    (a_fr[2], a_fr[6], a_fr[10]) = (1.0e16, 1.0, -1.0e16);
    let b_fr: Vec<f64> = (0..55)
        .map(|i| {
            if i % 5 == 0 {
                1.0
            } else {
                (i as f64) * 0.1 - 1.5
            }
        })
        .collect();
    let mut c_fr_ref = vec![-7.0; 36];
    eval_tiled_ref(&plan_fr, &a_fr, &b_fr, &mut c_fr_ref)?;

    let l8 = row_layout_2d(8, 8)?;
    let l8_s = l8
        .clone()
        .with_swizzle(LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 6)?)?);
    let l8_g = l8.with_swizzle(LayoutSwizzle::from_gf2_masks(6, vec![1, 2, 4, 9, 18, 44])?);
    let plan_sws = tiled_p(
        "k_tiled_sw_spec",
        [&l8_s, &l8_s, &l8_s],
        SwizzleAddrMode::ExactAffineXor,
    )?;
    let plan_swg = tiled_p(
        "k_tiled_sw_gen",
        [&l8_g, &l8_g, &l8_g],
        SwizzleAddrMode::ExactAffineXor,
    )?;
    let a_sw: Vec<f64> = (0..64).map(|i| (i as f64) * 0.125 - 3.0).collect();
    let b_sw: Vec<f64> = (0..64)
        .map(|i| ((i * 5 + 3) % 23) as f64 * 0.2 - 2.0)
        .collect();
    let (mut c_sws_ref, mut c_swg_ref) = (vec![0.0; 64], vec![0.0; 64]);
    eval_tiled_ref(&plan_sws, &a_sw, &b_sw, &mut c_sws_ref)?;
    eval_tiled_ref(&plan_swg, &a_sw, &b_sw, &mut c_swg_ref)?;

    let r32 = |r, c| DenseMatDesc::row_major(r, c, ScalarElemType::F32);
    let ri64 = |r, c| DenseMatDesc::row_major(r, c, ScalarElemType::I64);
    let (a32_d, b32_d, c32_d) = (r32(3, 4), r32(4, 2), r32(3, 2));
    let a32: Vec<f32> = (0..12).map(|i| (i as f32) * 0.5 - 1.5).collect();
    let b32: Vec<f32> = (0..8).map(|i| 2.0 - (i as f32) * 0.25).collect();
    let mut c32_ref = vec![0.0f32; 6];
    eval_gemm_f32_ref(a32_d, b32_d, c32_d, &a32, &b32, &mut c32_ref)?;

    let (ai_d, bi_d, ci_d) = (ri64(2, 3), ri64(3, 2), ri64(2, 2));
    let (ai, bi) = (
        vec![3i64, -7, 11, 13, 17, -19],
        vec![2i64, -5, 7, 11, -13, 17],
    );
    let mut ci_ref = vec![0i64; 4];
    eval_gemm_i64_ref(ai_d, bi_d, ci_d, &ai, &bi, &mut ci_ref)?;

    let mut czk_ref = vec![-1.0f64; 6];
    eval_gemm_f64_ref(rm(2, 0), rm(0, 3), rm(2, 3), &[], &[], &mut czk_ref)?;

    let (ba_d, bb_d, bc_d) = (
        BatchedMatDesc::contiguous(3, rm(2, 3))?,
        BatchedMatDesc::contiguous(3, rm(3, 2))?,
        BatchedMatDesc::contiguous(3, rm(2, 2))?,
    );
    let ba: Vec<f64> = (0..18).map(|i| (i as f64) * 0.5 - 4.0).collect();
    let bb: Vec<f64> = (0..18).map(|i| 3.0 - (i as f64) * 0.25).collect();
    let mut bc_ref = vec![0.0; 12];
    eval_batched_gemm_f64_ref(ba_d, bb_d, bc_d, &ba, &bb, &mut bc_ref)?;

    let (gv_a_d, gv_x_d, gv_y_d) = (rm(3, 4), vs(4, 2), vs(3, 2));
    let gv_a: Vec<f64> = (0..12).map(|i| (i as f64) - 5.0).collect();
    let gv_x: Vec<f64> = (0..8).map(|i| (i as f64) * 0.5 + 1.0).collect();
    let mut gv_y_ref = vec![-5.0; 6];
    eval_gemv_f64_ref(gv_a_d, gv_x_d, gv_y_d, &gv_a, &gv_x, &mut gv_y_ref)?;

    let (dot_u_d, dot_v_d, dot_e_d) = (vs(5, 2), vc(5), vc(0));
    let dot_u: Vec<f64> = (0..10).map(|i| (i as f64) * 0.75 - 2.0).collect();
    let dot_v = vec![1.5, -2.5, 3.0, -0.5, 4.0];
    let dot_ref = eval_dot_f64_ref(dot_u_d, dot_v_d, &dot_u, &dot_v)?;
    let dot_e_ref = eval_dot_f64_ref(dot_e_d, dot_e_d, &[], &[])?;

    let (out_u_d, out_v_d, out_m_d) = (vc(3), vs(2, 2), rm(3, 2));
    let (out_u, out_v) = (vec![2.0, -3.5, 5.0], vec![4.0, 99.0, -6.0, 99.0]);
    let mut out_m_ref = vec![0.0; 6];
    eval_outer_f64_ref(out_u_d, out_v_d, out_m_d, &out_u, &out_v, &mut out_m_ref)?;

    let (sm_a_d, sm_b_d, sm_c_d, sm_x_d, sm_y_d) = (rm(4, 4), rm(4, 3), rm(4, 3), vc(4), vs(4, 2));
    let sm_b: Vec<f64> = (0..12).map(|i| (i as f64) * 0.5 - 2.5).collect();
    let sm_x = vec![1.0, -2.0, 3.5, -4.25];
    let a_diag = vec![2.0, q, q, q, q, -3.0, q, q, q, q, 4.5, q, q, q, q, -5.0];
    let a_upper = vec![
        2.0, 1.0, -3.0, 4.0, q, 5.0, 2.0, -1.0, q, q, 3.0, 6.0, q, q, q, -2.0,
    ];
    let a_lower = vec![
        2.0, q, q, q, -1.0, 5.0, q, q, 3.0, -2.0, 4.0, q, 1.5, 2.5, -3.5, 6.0,
    ];
    let a_sym = vec![
        2.0, 1.5, -2.0, 3.0, q, 4.0, 0.5, -1.5, q, q, 5.0, 2.5, q, q, q, 6.0,
    ];
    let struct_cases = [
        ("diag", StructuredKind::Diagonal, &a_diag),
        ("upper", StructuredKind::UpperTriangular, &a_upper),
        ("lower", StructuredKind::LowerTriangular, &a_lower),
        ("sym", StructuredKind::Symmetric, &a_sym),
    ];
    let (mut smm_refs, mut smv_refs) = (Vec::new(), Vec::new());
    for &(_, kind, mat) in &struct_cases {
        let (mut cm_o, mut ym_o) = (vec![0.0; 12], vec![-11.0; 8]);
        eval_structured_matmul_f64_ref(kind, sm_a_d, sm_b_d, sm_c_d, mat, &sm_b, &mut cm_o)?;
        eval_structured_matvec_f64_ref(kind, sm_a_d, sm_x_d, sm_y_d, mat, &sm_x, &mut ym_o)?;
        smm_refs.push(cm_o);
        smv_refs.push(ym_o);
    }

    let mut plans = vec![
        gemm_p("k_gemm_rm", [a_rm_d, b_rm_d, c_rm_d])?,
        gemm_p("k_gemm_cm", [a_cm_d, b_cm_d, c_cm_d])?,
        gemm_p("k_gemm_st", [a_st_d, b_st_d, c_st_d])?,
        plan_fr,
        plan_sws,
        plan_swg,
        gemm_p("k_gemm_f32", [a32_d, b32_d, c32_d])?,
        gemm_p("k_gemm_i64", [ai_d, bi_d, ci_d])?,
        gemm_p("k_gemm_zk", [rm(2, 0), rm(0, 3), rm(2, 3)])?,
        gemm_p("k_gemm_zm", [rm(0, 3), rm(3, 2), rm(0, 2)])?,
    ];
    let extra: [(&str, LinalgKernelOp); 5] = [
        (
            "k_batched",
            LinalgKernelOp::BatchedGemm {
                a: ba_d,
                b: bb_d,
                c: bc_d,
            },
        ),
        (
            "k_gemv",
            LinalgKernelOp::Gemv {
                a: gv_a_d,
                x: gv_x_d,
                y: gv_y_d,
            },
        ),
        (
            "k_dot",
            LinalgKernelOp::Dot {
                u: dot_u_d,
                v: dot_v_d,
            },
        ),
        (
            "k_dot_e",
            LinalgKernelOp::Dot {
                u: dot_e_d,
                v: dot_e_d,
            },
        ),
        (
            "k_outer",
            LinalgKernelOp::Outer {
                u: out_u_d,
                v: out_v_d,
                out: out_m_d,
            },
        ),
    ];
    for (s, op) in extra {
        plans.push(LinalgKernelPlan::new(s, op)?);
    }
    for &(name, kind, _) in &struct_cases {
        let m = LinalgKernelOp::StructuredMatmul {
            kind,
            a: sm_a_d,
            b: sm_b_d,
            c: sm_c_d,
        };
        let v = LinalgKernelOp::StructuredMatvec {
            kind,
            a: sm_a_d,
            x: sm_x_d,
            y: sm_y_d,
        };
        plans.push(LinalgKernelPlan::new(format!("k_smm_{name}"), m)?);
        plans.push(LinalgKernelPlan::new(format!("k_smv_{name}"), v)?);
    }

    for p in &plans {
        let jit = compile_linalg_kernel_jit(p, OptLevel::Speed)?;
        assert_eq!((jit.symbol(), jit.plan()), (p.symbol.as_str(), p));
        assert!(!jit.entry_ptr().is_null());
    }
    let s_obj = emit_linalg_kernel_object(&plans[0], OptLevel::Speed)?;
    assert!(find_disallowed_symbols(&s_obj, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let bundle_obj = emit_linalg_bundle_object(&plans, OptLevel::Speed)?;
    assert!(find_disallowed_symbols(&bundle_obj, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let syms = list_elf_symbols(&bundle_obj)?;
    assert!(plans.iter().all(|p| syms.iter().any(|s| s == &p.symbol)));

    let mut c = String::from("#include <stdint.h>\n#include <stdio.h>\n");
    for p in &plans {
        let _ = writeln!(c, "extern int64_t {}(int64_t,int64_t,int64_t);", p.symbol);
    }
    push_f64_arr(&mut c, "a_rm", &a_rm);
    push_f64_arr(&mut c, "b_rm", &b_rm);
    push_f64_arr(&mut c, "a_cm", &a_cm);
    push_f64_arr(&mut c, "b_cm", &b_cm);
    push_f64_arr(&mut c, "a_st", &a_st);
    push_f64_arr(&mut c, "b_st", &b_st);
    push_f64_arr(&mut c, "a_fr", &a_fr);
    push_f64_arr(&mut c, "b_fr", &b_fr);
    push_f64_arr(&mut c, "a_sw", &a_sw);
    push_f64_arr(&mut c, "b_sw", &b_sw);
    push_f64_arr(&mut c, "ba", &ba);
    push_f64_arr(&mut c, "bb", &bb);
    push_f64_arr(&mut c, "gv_a", &gv_a);
    push_f64_arr(&mut c, "gv_x", &gv_x);
    push_f64_arr(&mut c, "dot_u", &dot_u);
    push_f64_arr(&mut c, "dot_v", &dot_v);
    push_f64_arr(&mut c, "out_u", &out_u);
    push_f64_arr(&mut c, "out_v", &out_v);
    push_f64_arr(&mut c, "sm_b", &sm_b);
    push_f64_arr(&mut c, "sm_x", &sm_x);
    let a32b: Vec<u64> = a32.iter().map(|v| u64::from(v.to_bits())).collect();
    let b32b: Vec<u64> = b32.iter().map(|v| u64::from(v.to_bits())).collect();
    let aib: Vec<u64> = ai.iter().map(|&v| v as u64).collect();
    let bib: Vec<u64> = bi.iter().map(|&v| v as u64).collect();
    push_arr(&mut c, "uint32_t", "a32", &a32b, true);
    push_arr(&mut c, "uint32_t", "b32", &b32b, true);
    push_arr(&mut c, "uint64_t", "ai", &aib, false);
    push_arr(&mut c, "uint64_t", "bi", &bib, false);
    for &(name, _, mat) in &struct_cases {
        push_f64_arr(&mut c, &format!("a_{name}"), mat);
    }
    let (s99, s7, s5, s11) = (
        (-99.0f64).to_bits(),
        (-7.0f64).to_bits(),
        (-5.0f64).to_bits(),
        (-11.0f64).to_bits(),
    );
    let _ = write!(
        c,
        "static void d64(const uint64_t *p,int n){{for(int i=0;i<n;i++)printf(\"%s%016llx\",i?\" \":\"\",(unsigned long long)p[i]);printf(\"\\n\");}}\n\
         static void d32(const uint32_t *p,int n){{for(int i=0;i<n;i++)printf(\"%s%08x\",i?\" \":\"\",(unsigned)p[i]);printf(\"\\n\");}}\n\
         int main(void){{uint64_t c_rm[12]={{0}},c_cm[6]={{0}},c_st[8],c_fr[36],c_sws[64]={{0}},c_swg[64]={{0}},ci[4]={{0}},czk[6],czm[2]={{0xdeadbeefULL,0xcafebabeULL}},bc[12]={{0}},gv_y[6],d_o[1]={{0}},d_e[1]={{1ULL}},om[6]={{0}};uint32_t c32[6]={{0}};\n\
         for(int i=0;i<8;i++)c_st[i]=0x{s99:016x}ULL;for(int i=0;i<36;i++)c_fr[i]=0x{s7:016x}ULL;for(int i=0;i<6;i++){{czk[i]=0x{s5:016x}ULL;gv_y[i]=0x{s5:016x}ULL;}}\n\
         k_gemm_rm((int64_t)a_rm,(int64_t)b_rm,(int64_t)c_rm);d64(c_rm,12);\n\
         k_gemm_cm((int64_t)a_cm,(int64_t)b_cm,(int64_t)c_cm);d64(c_cm,6);\n\
         k_gemm_st((int64_t)a_st,(int64_t)b_st,(int64_t)c_st);d64(c_st,8);\n\
         k_tiled_fringe((int64_t)a_fr,(int64_t)b_fr,(int64_t)c_fr);d64(c_fr,36);\n\
         k_tiled_sw_spec((int64_t)a_sw,(int64_t)b_sw,(int64_t)c_sws);d64(c_sws,64);\n\
         k_tiled_sw_gen((int64_t)a_sw,(int64_t)b_sw,(int64_t)c_swg);d64(c_swg,64);\n\
         k_gemm_f32((int64_t)a32,(int64_t)b32,(int64_t)c32);d32(c32,6);\n\
         k_gemm_i64((int64_t)ai,(int64_t)bi,(int64_t)ci);d64(ci,4);\n\
         k_gemm_zk((int64_t)a_rm,(int64_t)b_rm,(int64_t)czk);d64(czk,6);\n\
         k_gemm_zm((int64_t)a_rm,(int64_t)b_rm,(int64_t)czm);d64(czm,2);\n\
         k_batched((int64_t)ba,(int64_t)bb,(int64_t)bc);d64(bc,12);\n\
         k_gemv((int64_t)gv_a,(int64_t)gv_x,(int64_t)gv_y);d64(gv_y,6);\n\
         k_dot((int64_t)dot_u,(int64_t)dot_v,(int64_t)d_o);d64(d_o,1);\n\
         k_dot_e((int64_t)dot_u,(int64_t)dot_v,(int64_t)d_e);d64(d_e,1);\n\
         k_outer((int64_t)out_u,(int64_t)out_v,(int64_t)om);d64(om,6);\n"
    );
    for &(name, _, _) in &struct_cases {
        let _ = writeln!(
            c,
            "{{uint64_t cm[12]={{0}},ym[8];for(int i=0;i<8;i++)ym[i]=0x{s11:016x}ULL;k_smm_{name}((int64_t)a_{name},(int64_t)sm_b,(int64_t)cm);d64(cm,12);k_smv_{name}((int64_t)a_{name},(int64_t)sm_x,(int64_t)ym);d64(ym,8);}}"
        );
    }
    c.push_str("return 0;}\n");

    let out = run_c_harness("all_kernels", &bundle_obj, &c)?;
    let ls: Vec<&str> = out.lines().collect();
    assert_eq!(ls.len(), 23);
    assert_f64_bits("rm", &parse_hex(ls[0])?, &c_rm_ref);
    assert_f64_bits("cm", &parse_hex(ls[1])?, &c_cm_ref);
    assert_f64_bits("st", &parse_hex(ls[2])?, &c_st_ref);
    assert_f64_bits("fr", &parse_hex(ls[3])?, &c_fr_ref);
    assert_f64_bits("sws", &parse_hex(ls[4])?, &c_sws_ref);
    assert_f64_bits("swg", &parse_hex(ls[5])?, &c_swg_ref);
    let g32: Vec<u32> = parse_hex(ls[6])?.into_iter().map(|v| v as u32).collect();
    let e32: Vec<u32> = c32_ref.iter().map(|v| v.to_bits()).collect();
    let gi: Vec<i64> = parse_hex(ls[7])?.into_iter().map(|v| v as i64).collect();
    assert_eq!((g32, gi), (e32, ci_ref));
    assert_f64_bits("zk", &parse_hex(ls[8])?, &czk_ref);
    assert_eq!(parse_hex(ls[9])?, vec![0xdeadbeef, 0xcafebabe]);
    assert_f64_bits("bat", &parse_hex(ls[10])?, &bc_ref);
    assert_f64_bits("gv", &parse_hex(ls[11])?, &gv_y_ref);
    assert_f64_bits("dot", &parse_hex(ls[12])?, &[dot_ref]);
    assert_f64_bits("dote", &parse_hex(ls[13])?, &[dot_e_ref]);
    assert_f64_bits("out", &parse_hex(ls[14])?, &out_m_ref);
    for (idx, &(name, _, _)) in struct_cases.iter().enumerate() {
        assert_f64_bits(name, &parse_hex(ls[15 + idx * 2])?, &smm_refs[idx]);
        assert_f64_bits(name, &parse_hex(ls[16 + idx * 2])?, &smv_refs[idx]);
    }
    Ok(())
}
