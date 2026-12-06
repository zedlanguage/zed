//! Pure-Rust exact reference evaluators for [`super::desc`] and
//! [`super::tiling`] plans (`100% #![forbid(unsafe_code)]`), providing the
//! bit-exact IEEE 754 / `i64` oracle verified against native Cranelift output.

#![forbid(unsafe_code)]

use super::desc::{
    BatchedMatDesc, DenseMatDesc, LinalgLowerError, ScalarElemType, VecDesc, check_same_elem,
};
use super::plan::StructuredKind;
use super::tiling::{LayoutAccessPlan, SwizzleAddrMode};

fn check_buf_len(context: &'static str, got: usize, need: usize) -> Result<(), LinalgLowerError> {
    if got < need {
        Err(LinalgLowerError::DimensionMismatch {
            op: context,
            detail: format!("buffer len {got} < required {need}"),
        })
    } else {
        Ok(())
    }
}

fn mat_elems_after_validate(d: DenseMatDesc) -> usize {
    if d.rows == 0 || d.cols == 0 {
        0
    } else {
        (d.rows - 1) * (d.row_stride as usize) + (d.cols - 1) * (d.col_stride as usize) + 1
    }
}

fn vec_elems_after_validate(v: VecDesc) -> usize {
    if v.len == 0 {
        0
    } else {
        (v.len - 1) * (v.stride as usize) + 1
    }
}

fn check_gemm_shapes(
    op: &'static str,
    a_rows: usize,
    a_cols: usize,
    b_rows: usize,
    b_cols: usize,
    c_rows: usize,
    c_cols: usize,
) -> Result<(), LinalgLowerError> {
    if a_cols != b_rows || c_rows != a_rows || c_cols != b_cols {
        return Err(LinalgLowerError::DimensionMismatch {
            op,
            detail: format!("A={a_rows}x{a_cols}, B={b_rows}x{b_cols}, C={c_rows}x{c_cols}"),
        });
    }
    Ok(())
}

fn check_square(op: &'static str, d: DenseMatDesc) -> Result<(), LinalgLowerError> {
    if d.rows != d.cols {
        return Err(LinalgLowerError::DimensionMismatch {
            op,
            detail: format!("expected square matrix, got {}x{}", d.rows, d.cols),
        });
    }
    Ok(())
}

fn validate_gemm_bufs(
    op: &'static str,
    elem: ScalarElemType,
    descs: [DenseMatDesc; 3],
    lens: [usize; 3],
) -> Result<(), LinalgLowerError> {
    for (d, len) in descs.into_iter().zip(lens) {
        check_same_elem(op, d.elem, elem)?;
        d.validate()?;
        check_buf_len(op, len, mat_elems_after_validate(d))?;
    }
    let [a, b, c] = descs;
    check_gemm_shapes(op, a.rows, a.cols, b.rows, b.cols, c.rows, c.cols)
}

fn validate_gemv_bufs(
    op: &'static str,
    elem: ScalarElemType,
    a: DenseMatDesc,
    x: VecDesc,
    y: VecDesc,
    lens: [usize; 3],
) -> Result<(), LinalgLowerError> {
    check_same_elem(op, a.elem, elem)?;
    a.validate()?;
    check_buf_len(op, lens[0], mat_elems_after_validate(a))?;
    for (v, len) in [x, y].into_iter().zip(&lens[1..]) {
        check_same_elem(op, v.elem, elem)?;
        v.validate()?;
        check_buf_len(op, *len, vec_elems_after_validate(v))?;
    }
    if a.cols != x.len || a.rows != y.len {
        return Err(LinalgLowerError::DimensionMismatch {
            op,
            detail: format!("A={}x{}, x={}, y={}", a.rows, a.cols, x.len, y.len),
        });
    }
    Ok(())
}

fn batched_required_elems(d: BatchedMatDesc) -> Result<usize, LinalgLowerError> {
    d.validate()?;
    let slice_elems = mat_elems_after_validate(d.mat);
    if d.batch == 0 || slice_elems == 0 {
        return Ok(0);
    }
    Ok((d.batch - 1) * (d.batch_stride as usize) + slice_elems)
}

fn mat_idx(d: DenseMatDesc, r: usize, c: usize) -> usize {
    r * (d.row_stride as usize) + c * (d.col_stride as usize)
}

fn layout_idx(p: &LayoutAccessPlan, r: usize, c: usize) -> usize {
    let raw = p.offset + r * p.row_stride + c * p.col_stride;
    match (&p.mode, &p.swizzle) {
        (SwizzleAddrMode::ExactAffineXor, Some(sw)) if !sw.is_affine() => {
            sw.apply(raw as u64) as usize
        }
        _ => raw,
    }
}

/// Exact `f64` strided `GEMM` reference (`k = 0..K` strict IEEE order).
pub fn eval_gemm_f64_ref(
    a_d: DenseMatDesc,
    b_d: DenseMatDesc,
    c_d: DenseMatDesc,
    a: &[f64],
    b: &[f64],
    c: &mut [f64],
) -> Result<(), LinalgLowerError> {
    validate_gemm_bufs(
        "gemm_f64",
        ScalarElemType::F64,
        [a_d, b_d, c_d],
        [a.len(), b.len(), c.len()],
    )?;
    for i in 0..a_d.rows {
        for j in 0..b_d.cols {
            let mut acc = 0.0f64;
            for k in 0..a_d.cols {
                acc += a[mat_idx(a_d, i, k)] * b[mat_idx(b_d, k, j)];
            }
            c[mat_idx(c_d, i, j)] = acc;
        }
    }
    Ok(())
}

/// Exact `f32` strided `GEMM` reference (`k = 0..K` strict IEEE order).
pub fn eval_gemm_f32_ref(
    a_d: DenseMatDesc,
    b_d: DenseMatDesc,
    c_d: DenseMatDesc,
    a: &[f32],
    b: &[f32],
    c: &mut [f32],
) -> Result<(), LinalgLowerError> {
    validate_gemm_bufs(
        "gemm_f32",
        ScalarElemType::F32,
        [a_d, b_d, c_d],
        [a.len(), b.len(), c.len()],
    )?;
    for i in 0..a_d.rows {
        for j in 0..b_d.cols {
            let mut acc = 0.0f32;
            for k in 0..a_d.cols {
                acc += a[mat_idx(a_d, i, k)] * b[mat_idx(b_d, k, j)];
            }
            c[mat_idx(c_d, i, j)] = acc;
        }
    }
    Ok(())
}

/// Exact `i64` strided `GEMM` reference (`k = 0..K`, wrapping 64-bit matching Cranelift `imul`/`iadd`).
pub fn eval_gemm_i64_ref(
    a_d: DenseMatDesc,
    b_d: DenseMatDesc,
    c_d: DenseMatDesc,
    a: &[i64],
    b: &[i64],
    c: &mut [i64],
) -> Result<(), LinalgLowerError> {
    validate_gemm_bufs(
        "gemm_i64",
        ScalarElemType::I64,
        [a_d, b_d, c_d],
        [a.len(), b.len(), c.len()],
    )?;
    for i in 0..a_d.rows {
        for j in 0..b_d.cols {
            let mut acc = 0i64;
            for k in 0..a_d.cols {
                acc = acc.wrapping_add(a[mat_idx(a_d, i, k)].wrapping_mul(b[mat_idx(b_d, k, j)]));
            }
            c[mat_idx(c_d, i, j)] = acc;
        }
    }
    Ok(())
}

/// Exact `f64` layout-addressed `GEMM` reference supporting BOTH affine and GF(2) XOR swizzles.
pub fn eval_layout_gemm_f64_ref(
    a_p: &LayoutAccessPlan,
    b_p: &LayoutAccessPlan,
    c_p: &LayoutAccessPlan,
    a: &[f64],
    b: &[f64],
    c: &mut [f64],
) -> Result<(), LinalgLowerError> {
    for (lp, len) in [(a_p, a.len()), (b_p, b.len()), (c_p, c.len())] {
        lp.validate_for_lowering()?;
        check_buf_len("layout_gemm", len, lp.required_elems()?)?;
    }
    check_gemm_shapes(
        "layout_gemm",
        a_p.rows,
        a_p.cols,
        b_p.rows,
        b_p.cols,
        c_p.rows,
        c_p.cols,
    )?;
    for i in 0..a_p.rows {
        for j in 0..b_p.cols {
            let mut acc = 0.0f64;
            for k in 0..a_p.cols {
                acc += a[layout_idx(a_p, i, k)] * b[layout_idx(b_p, k, j)];
            }
            c[layout_idx(c_p, i, j)] = acc;
        }
    }
    Ok(())
}

/// Exact `f64` batched 3D `GEMM` reference.
pub fn eval_batched_gemm_f64_ref(
    a_d: BatchedMatDesc,
    b_d: BatchedMatDesc,
    c_d: BatchedMatDesc,
    a: &[f64],
    b: &[f64],
    c: &mut [f64],
) -> Result<(), LinalgLowerError> {
    for (d, len) in [(a_d, a.len()), (b_d, b.len()), (c_d, c.len())] {
        check_same_elem("batched_gemm", d.mat.elem, ScalarElemType::F64)?;
        check_buf_len("batched_gemm", len, batched_required_elems(d)?)?;
    }
    if a_d.batch != b_d.batch || a_d.batch != c_d.batch {
        return Err(LinalgLowerError::DimensionMismatch {
            op: "batched_gemm",
            detail: format!("batch mismatch {}, {}, {}", a_d.batch, b_d.batch, c_d.batch),
        });
    }
    let (a_bs, b_bs, c_bs) = (
        a_d.batch_stride as usize,
        b_d.batch_stride as usize,
        c_d.batch_stride as usize,
    );
    for batch in 0..a_d.batch {
        let a_sl = &a[batch * a_bs..];
        let b_sl = &b[batch * b_bs..];
        let c_sl = &mut c[batch * c_bs..];
        eval_gemm_f64_ref(a_d.mat, b_d.mat, c_d.mat, a_sl, b_sl, c_sl)?;
    }
    Ok(())
}

/// Exact `f64` strided `GEMV` reference.
pub fn eval_gemv_f64_ref(
    a_d: DenseMatDesc,
    x_d: VecDesc,
    y_d: VecDesc,
    a: &[f64],
    x: &[f64],
    y: &mut [f64],
) -> Result<(), LinalgLowerError> {
    validate_gemv_bufs(
        "gemv_f64",
        ScalarElemType::F64,
        a_d,
        x_d,
        y_d,
        [a.len(), x.len(), y.len()],
    )?;
    let (xs, ys) = (x_d.stride as usize, y_d.stride as usize);
    for i in 0..a_d.rows {
        let mut acc = 0.0f64;
        for j in 0..a_d.cols {
            acc += a[mat_idx(a_d, i, j)] * x[j * xs];
        }
        y[i * ys] = acc;
    }
    Ok(())
}

/// Exact `f64` strided `dot` reference.
pub fn eval_dot_f64_ref(
    u_d: VecDesc,
    v_d: VecDesc,
    u: &[f64],
    v: &[f64],
) -> Result<f64, LinalgLowerError> {
    for (vd, len) in [(u_d, u.len()), (v_d, v.len())] {
        check_same_elem("dot_f64", vd.elem, ScalarElemType::F64)?;
        vd.validate()?;
        check_buf_len("dot_f64", len, vec_elems_after_validate(vd))?;
    }
    if u_d.len != v_d.len {
        return Err(LinalgLowerError::DimensionMismatch {
            op: "dot_f64",
            detail: format!("u={}, v={}", u_d.len, v_d.len),
        });
    }
    let (us, vs) = (u_d.stride as usize, v_d.stride as usize);
    let mut acc = 0.0f64;
    for i in 0..u_d.len {
        acc += u[i * us] * v[i * vs];
    }
    Ok(acc)
}

/// Exact `f64` strided `outer` reference.
pub fn eval_outer_f64_ref(
    u_d: VecDesc,
    v_d: VecDesc,
    o_d: DenseMatDesc,
    u: &[f64],
    v: &[f64],
    out: &mut [f64],
) -> Result<(), LinalgLowerError> {
    check_same_elem("outer_f64", o_d.elem, ScalarElemType::F64)?;
    o_d.validate()?;
    check_buf_len("outer_f64", out.len(), mat_elems_after_validate(o_d))?;
    for (vd, len) in [(u_d, u.len()), (v_d, v.len())] {
        check_same_elem("outer_f64", vd.elem, ScalarElemType::F64)?;
        vd.validate()?;
        check_buf_len("outer_f64", len, vec_elems_after_validate(vd))?;
    }
    if o_d.rows != u_d.len || o_d.cols != v_d.len {
        return Err(LinalgLowerError::DimensionMismatch {
            op: "outer_f64",
            detail: format!(
                "u={}, v={}, out={}x{}",
                u_d.len, v_d.len, o_d.rows, o_d.cols
            ),
        });
    }
    let (us, vs) = (u_d.stride as usize, v_d.stride as usize);
    for i in 0..u_d.len {
        for j in 0..v_d.len {
            out[mat_idx(o_d, i, j)] = u[i * us] * v[j * vs];
        }
    }
    Ok(())
}

/// Exact `f64` structured matmul reference (`Diagonal`, `UpperTriangular`, `LowerTriangular`, `Symmetric`).
pub fn eval_structured_matmul_f64_ref(
    kind: StructuredKind,
    a_d: DenseMatDesc,
    b_d: DenseMatDesc,
    c_d: DenseMatDesc,
    a: &[f64],
    b: &[f64],
    c: &mut [f64],
) -> Result<(), LinalgLowerError> {
    check_square("s_mm::a", a_d)?;
    validate_gemm_bufs(
        "s_mm",
        ScalarElemType::F64,
        [a_d, b_d, c_d],
        [a.len(), b.len(), c.len()],
    )?;
    for i in 0..a_d.rows {
        for j in 0..b_d.cols {
            c[mat_idx(c_d, i, j)] = match kind {
                StructuredKind::Diagonal => a[mat_idx(a_d, i, i)] * b[mat_idx(b_d, i, j)],
                StructuredKind::UpperTriangular => (i..a_d.rows).fold(0.0f64, |acc, k| {
                    acc + a[mat_idx(a_d, i, k)] * b[mat_idx(b_d, k, j)]
                }),
                StructuredKind::LowerTriangular => (0..=i).fold(0.0f64, |acc, k| {
                    acc + a[mat_idx(a_d, i, k)] * b[mat_idx(b_d, k, j)]
                }),
                StructuredKind::Symmetric => (0..a_d.rows).fold(0.0f64, |acc, k| {
                    acc + a[mat_idx(a_d, i.min(k), i.max(k))] * b[mat_idx(b_d, k, j)]
                }),
            };
        }
    }
    Ok(())
}

/// Exact `f64` structured matvec reference (`Diagonal`, `UpperTriangular`, `LowerTriangular`, `Symmetric`).
pub fn eval_structured_matvec_f64_ref(
    kind: StructuredKind,
    a_d: DenseMatDesc,
    x_d: VecDesc,
    y_d: VecDesc,
    a: &[f64],
    x: &[f64],
    y: &mut [f64],
) -> Result<(), LinalgLowerError> {
    check_square("s_mv::a", a_d)?;
    validate_gemv_bufs(
        "s_mv",
        ScalarElemType::F64,
        a_d,
        x_d,
        y_d,
        [a.len(), x.len(), y.len()],
    )?;
    let (xs, ys) = (x_d.stride as usize, y_d.stride as usize);
    for i in 0..a_d.rows {
        y[i * ys] = match kind {
            StructuredKind::Diagonal => a[mat_idx(a_d, i, i)] * x[i * xs],
            StructuredKind::UpperTriangular => {
                (i..a_d.rows).fold(0.0f64, |acc, j| acc + a[mat_idx(a_d, i, j)] * x[j * xs])
            }
            StructuredKind::LowerTriangular => {
                (0..=i).fold(0.0f64, |acc, j| acc + a[mat_idx(a_d, i, j)] * x[j * xs])
            }
            StructuredKind::Symmetric => (0..a_d.rows).fold(0.0f64, |acc, j| {
                acc + a[mat_idx(a_d, i.min(j), i.max(j))] * x[j * xs]
            }),
        };
    }
    Ok(())
}
