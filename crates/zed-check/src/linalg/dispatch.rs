//! `O(1)` zero-allocation structured matrix dispatch planning, complexity
//! classification, and failure-atom elision (`R6-02a/linalg-ops`,
//! `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use super::structure::{StructuredMatrixKind, closure_inv, closure_matmul, closure_transpose};

/// Linear-algebra operation kind classified by [`plan_dispatch`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LinalgOpKind {
    /// Matrix or batched tensor contraction `matmul(a, b)`.
    Matmul,
    /// Matrix-vector product `matvec(a, x)`.
    Matvec,
    /// Inner / Frobenius product `dot(u, v)`.
    Dot,
    /// Outer product `outer(u, v)`.
    Outer,
    /// Hurwitz 3D or 7D cross product `cross(u, v)`.
    Cross,
    /// Linear system solve `solve(a, b)`.
    Solve,
    /// Matrix inverse `inv(a)`.
    Inv,
    /// Cholesky factorization `cholesky(a)`.
    Cholesky,
    /// Matrix transpose `transpose(a)`.
    Transpose,
    /// Matrix trace `trace(a)`.
    Trace,
    /// Matrix determinant `det(a)`.
    Det,
    /// Euclidean vector 2-norm `norm2(v)`.
    Norm2,
    /// Matrix Frobenius norm `frobeniusNorm(a)`.
    FrobeniusNorm,
    /// Explicit-index contraction `einsum(spec, ...)`.
    Einsum,
}

/// Selected specialized algorithm lowered by structured matrix dispatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LinalgAlgorithm {
    /// `O(n)` elementwise diagonal scaling or reciprocal division.
    DiagonalScale,
    /// `O(n)` or `O(n^2)` diagonal matrix product.
    DiagonalMatmul,
    /// `O(n^2)` lower-triangular forward substitution.
    ForwardSubstitution,
    /// `O(n^2)` upper-triangular back substitution.
    BackSubstitution,
    /// `O(n^3/3)` triangular matrix product.
    TriangularMatmul,
    /// `O(n^3/3)` triangular matrix inversion via substitution.
    TriangularSolveInv,
    /// `O(n^2)` orthogonal transpose (`Q^T b` / `Q^T`).
    OrthogonalTranspose,
    /// `O(n^2)` unitary conjugate transpose (`U^H b` / `U^H`).
    UnitaryConjTranspose,
    /// `O(n^3/3)` Cholesky factorization `L L^T = A`.
    CholeskyFactor,
    /// `O(n^3/3)` Cholesky linear solve / inverse via `L` and `L^T`.
    CholeskySolve,
    /// `O(n * bw^2)` banded partial-pivoting LU factorization & solve.
    BandedLu,
    /// `O(n^2 * bw)` banded matrix contraction.
    BandedMatmul,
    /// `O(n^3)` dense Gaussian elimination with partial pivoting.
    DenseLuPartialPivot,
    /// `O(m * k * n)` dense general matrix multiplication.
    DenseGemm,
    /// `O(m * n)` dense matrix-vector product.
    DenseGemv,
    /// `O(n)` inner product reduction.
    VectorDot,
    /// `O(m * n)` rank-1 outer product.
    VectorOuter,
    /// `O(1)` Hurwitz 3D cross product.
    HurwitzCross3,
    /// `O(1)` Hurwitz 7D octonion Fano-plane cross product.
    HurwitzCross7,
    /// `O(n)` diagonal determinant product.
    DiagonalDet,
    /// `O(n)` triangular determinant product.
    TriangularDet,
    /// `O(n^3)` dense LU determinant with pivot sign tracking.
    DenseLuDet,
    /// `O(n)` diagonal trace sum.
    DiagonalTrace,
    /// `O(n)` dense main-diagonal trace sum.
    DenseTrace,
    /// `O(n)` overflow-safe scaled Euclidean 2-norm.
    ScaledNorm2,
    /// `O(m * n)` overflow-safe scaled Frobenius norm.
    ScaledFrobenius,
    /// `O(1)` zero-copy metadata-only transpose for symmetric/diagonal/SPD matrices.
    ZeroCopyTranspose,
    /// `O(m * n)` general matrix transpose.
    DenseTranspose,
    /// General index-contraction loop nest.
    EinsumContraction,
}

/// Asymptotic cost class for a dispatched linear-algebra kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ComplexityClass {
    /// Constant `O(1)`.
    O1,
    /// Linear `O(n)`.
    ON,
    /// Banded linear `O(n * bw)`.
    ONBw,
    /// Banded LU `O(n * bw^2)`.
    ONBw2,
    /// Quadratic `O(n^2)`.
    ON2,
    /// Banded matrix product `O(n^2 * bw)`.
    ON2Bw,
    /// One-third cubic `O(n^3 / 3)` (Cholesky / triangular inversion).
    ON3Third,
    /// Cubic `O(n^3)` (dense LU / dense GEMM on square inputs).
    ON3,
    /// General rectangular contraction `O(m * k * n)`.
    OMkn,
}

/// Static failure-atom surface carried by a linear-algebra operation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FailureAtomSet {
    /// Operation may produce `#singularMatrix`.
    pub singular_matrix: bool,
    /// Operation may produce `#notPositiveDefinite`.
    pub not_positive_definite: bool,
    /// Operation may produce `#dimensionMismatch` (elided when shapes unify statically).
    pub dimension_mismatch: bool,
}

impl FailureAtomSet {
    /// Returns `true` when zero runtime failure atoms remain in the result type.
    #[must_use]
    pub const fn is_infallible(self) -> bool {
        !self.singular_matrix && !self.not_positive_definite && !self.dimension_mismatch
    }

    /// Returns canonical Zed failure-atom spellings in deterministic order.
    #[must_use]
    pub fn atom_names(self) -> Vec<&'static str> {
        let mut out = Vec::with_capacity(3);
        if self.singular_matrix {
            out.push("#singularMatrix");
        }
        if self.not_positive_definite {
            out.push("#notPositiveDefinite");
        }
        if self.dimension_mismatch {
            out.push("#dimensionMismatch");
        }
        out
    }
}

/// Complete `O(1)` dispatch decision selecting algorithm, asymptotic cost,
/// preserved output structure, and statically un-elided failure atoms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LinalgDispatchPlan {
    /// Operation kind.
    pub op: LinalgOpKind,
    /// Chosen specialized kernel.
    pub algorithm: LinalgAlgorithm,
    /// Asymptotic complexity class of `algorithm`.
    pub complexity: ComplexityClass,
    /// Output algebraic structure preserved by closure laws.
    pub result_structure: StructuredMatrixKind,
    /// Residual runtime failure atoms after static elision.
    pub failures: FailureAtomSet,
}

/// `O(1)` zero-allocation structured dispatch planner for linear-algebra ops.
#[must_use]
pub const fn plan_dispatch(
    op: LinalgOpKind,
    lhs: StructuredMatrixKind,
    rhs: Option<StructuredMatrixKind>,
    dims_statically_verified: bool,
) -> LinalgDispatchPlan {
    let dm = !dims_statically_verified;
    match op {
        LinalgOpKind::Solve => plan_solve(lhs, dm),
        LinalgOpKind::Inv => plan_inv(lhs, dm),
        LinalgOpKind::Cholesky => plan_cholesky(lhs, dm),
        LinalgOpKind::Matmul => plan_matmul(lhs, rhs, dm),
        LinalgOpKind::Matvec => plan_matvec(lhs, dm),
        LinalgOpKind::Transpose => plan_transpose(lhs),
        LinalgOpKind::Det => plan_det(lhs, dm),
        LinalgOpKind::Trace => plan_trace(lhs, dm),
        LinalgOpKind::Dot => fixed_plan(op, LinalgAlgorithm::VectorDot, ComplexityClass::ON, dm),
        LinalgOpKind::Outer => fixed_plan(
            op,
            LinalgAlgorithm::VectorOuter,
            ComplexityClass::ON2,
            false,
        ),
        LinalgOpKind::Cross => {
            fixed_plan(op, LinalgAlgorithm::HurwitzCross3, ComplexityClass::O1, dm)
        }
        LinalgOpKind::Norm2 => {
            fixed_plan(op, LinalgAlgorithm::ScaledNorm2, ComplexityClass::ON, false)
        }
        LinalgOpKind::FrobeniusNorm => fixed_plan(
            op,
            LinalgAlgorithm::ScaledFrobenius,
            ComplexityClass::ON2,
            false,
        ),
        LinalgOpKind::Einsum => fixed_plan(
            op,
            LinalgAlgorithm::EinsumContraction,
            ComplexityClass::OMkn,
            dm,
        ),
    }
}

const fn fixed_plan(
    op: LinalgOpKind,
    algorithm: LinalgAlgorithm,
    complexity: ComplexityClass,
    dimension_mismatch: bool,
) -> LinalgDispatchPlan {
    LinalgDispatchPlan {
        op,
        algorithm,
        complexity,
        result_structure: StructuredMatrixKind::Dense,
        failures: FailureAtomSet {
            singular_matrix: false,
            not_positive_definite: false,
            dimension_mismatch,
        },
    }
}

const fn plan_solve(lhs: StructuredMatrixKind, dm: bool) -> LinalgDispatchPlan {
    use LinalgAlgorithm as A;
    use StructuredMatrixKind as S;
    let (algorithm, complexity) = match lhs {
        S::Diagonal { .. } => (A::DiagonalScale, ComplexityClass::ON),
        S::LowerTriangular { .. } => (A::ForwardSubstitution, ComplexityClass::ON2),
        S::UpperTriangular { .. } => (A::BackSubstitution, ComplexityClass::ON2),
        S::Orthogonal => (A::OrthogonalTranspose, ComplexityClass::ON2),
        S::Unitary => (A::UnitaryConjTranspose, ComplexityClass::ON2),
        S::Spd => (A::CholeskySolve, ComplexityClass::ON3Third),
        S::Banded { .. } => (A::BandedLu, ComplexityClass::ONBw2),
        S::Dense | S::Symmetric | S::Hermitian => (A::DenseLuPartialPivot, ComplexityClass::ON3),
    };
    LinalgDispatchPlan {
        op: LinalgOpKind::Solve,
        algorithm,
        complexity,
        result_structure: S::Dense,
        failures: FailureAtomSet {
            singular_matrix: !lhs.is_guaranteed_nonsingular(),
            not_positive_definite: false,
            dimension_mismatch: dm,
        },
    }
}

const fn plan_inv(lhs: StructuredMatrixKind, dm: bool) -> LinalgDispatchPlan {
    use LinalgAlgorithm as A;
    use StructuredMatrixKind as S;
    let (algorithm, complexity) = match lhs {
        S::Diagonal { .. } => (A::DiagonalScale, ComplexityClass::ON),
        S::LowerTriangular { .. } | S::UpperTriangular { .. } => {
            (A::TriangularSolveInv, ComplexityClass::ON3Third)
        }
        S::Orthogonal => (A::OrthogonalTranspose, ComplexityClass::ON2),
        S::Unitary => (A::UnitaryConjTranspose, ComplexityClass::ON2),
        S::Spd => (A::CholeskySolve, ComplexityClass::ON3Third),
        S::Banded { .. } | S::Dense | S::Symmetric | S::Hermitian => {
            (A::DenseLuPartialPivot, ComplexityClass::ON3)
        }
    };
    LinalgDispatchPlan {
        op: LinalgOpKind::Inv,
        algorithm,
        complexity,
        result_structure: closure_inv(lhs),
        failures: FailureAtomSet {
            singular_matrix: !lhs.is_guaranteed_nonsingular(),
            not_positive_definite: false,
            dimension_mismatch: dm,
        },
    }
}

const fn plan_cholesky(lhs: StructuredMatrixKind, dm: bool) -> LinalgDispatchPlan {
    LinalgDispatchPlan {
        op: LinalgOpKind::Cholesky,
        algorithm: LinalgAlgorithm::CholeskyFactor,
        complexity: ComplexityClass::ON3Third,
        result_structure: StructuredMatrixKind::LowerTriangular {
            unit_diag: false,
            nonzero_diag: true,
        },
        failures: FailureAtomSet {
            singular_matrix: false,
            not_positive_definite: !lhs.is_guaranteed_spd(),
            dimension_mismatch: dm,
        },
    }
}

const fn plan_matmul(
    lhs: StructuredMatrixKind,
    rhs: Option<StructuredMatrixKind>,
    dm: bool,
) -> LinalgDispatchPlan {
    use LinalgAlgorithm as A;
    use StructuredMatrixKind as S;
    let r = match rhs {
        Some(v) => v,
        None => S::Dense,
    };
    let (algorithm, complexity) = match (lhs, r) {
        (S::Diagonal { .. }, S::Diagonal { .. }) => (A::DiagonalMatmul, ComplexityClass::ON),
        (S::Diagonal { .. }, _) | (_, S::Diagonal { .. }) => {
            (A::DiagonalMatmul, ComplexityClass::ON2)
        }
        (S::Banded { .. }, _) | (_, S::Banded { .. }) => (A::BandedMatmul, ComplexityClass::ON2Bw),
        (S::UpperTriangular { .. }, S::UpperTriangular { .. })
        | (S::LowerTriangular { .. }, S::LowerTriangular { .. }) => {
            (A::TriangularMatmul, ComplexityClass::ON3Third)
        }
        _ => (A::DenseGemm, ComplexityClass::OMkn),
    };
    LinalgDispatchPlan {
        op: LinalgOpKind::Matmul,
        algorithm,
        complexity,
        result_structure: closure_matmul(lhs, r),
        failures: FailureAtomSet {
            singular_matrix: false,
            not_positive_definite: false,
            dimension_mismatch: dm,
        },
    }
}

const fn plan_matvec(lhs: StructuredMatrixKind, dm: bool) -> LinalgDispatchPlan {
    use LinalgAlgorithm as A;
    use StructuredMatrixKind as S;
    let (algorithm, complexity) = match lhs {
        S::Diagonal { .. } => (A::DiagonalScale, ComplexityClass::ON),
        S::Banded { .. } => (A::BandedMatmul, ComplexityClass::ONBw),
        _ => (A::DenseGemv, ComplexityClass::ON2),
    };
    LinalgDispatchPlan {
        op: LinalgOpKind::Matvec,
        algorithm,
        complexity,
        result_structure: S::Dense,
        failures: FailureAtomSet {
            singular_matrix: false,
            not_positive_definite: false,
            dimension_mismatch: dm,
        },
    }
}

const fn plan_transpose(lhs: StructuredMatrixKind) -> LinalgDispatchPlan {
    use LinalgAlgorithm as A;
    use StructuredMatrixKind as S;
    let (algorithm, complexity) = match lhs {
        S::Diagonal { .. } | S::Symmetric | S::Spd => (A::ZeroCopyTranspose, ComplexityClass::O1),
        _ => (A::DenseTranspose, ComplexityClass::ON2),
    };
    LinalgDispatchPlan {
        op: LinalgOpKind::Transpose,
        algorithm,
        complexity,
        result_structure: closure_transpose(lhs),
        failures: FailureAtomSet {
            singular_matrix: false,
            not_positive_definite: false,
            dimension_mismatch: false,
        },
    }
}

const fn plan_det(lhs: StructuredMatrixKind, dm: bool) -> LinalgDispatchPlan {
    use LinalgAlgorithm as A;
    use StructuredMatrixKind as S;
    let (algorithm, complexity) = match lhs {
        S::Diagonal { .. } => (A::DiagonalDet, ComplexityClass::ON),
        S::UpperTriangular { .. } | S::LowerTriangular { .. } => {
            (A::TriangularDet, ComplexityClass::ON)
        }
        _ => (A::DenseLuDet, ComplexityClass::ON3),
    };
    LinalgDispatchPlan {
        op: LinalgOpKind::Det,
        algorithm,
        complexity,
        result_structure: S::Dense,
        failures: FailureAtomSet {
            singular_matrix: false,
            not_positive_definite: false,
            dimension_mismatch: dm && !matches!(lhs, S::Diagonal { .. }),
        },
    }
}

const fn plan_trace(lhs: StructuredMatrixKind, dm: bool) -> LinalgDispatchPlan {
    use LinalgAlgorithm as A;
    use StructuredMatrixKind as S;
    let (algorithm, dim_err) = match lhs {
        S::Diagonal { .. } => (A::DiagonalTrace, false),
        _ => (A::DenseTrace, dm),
    };
    LinalgDispatchPlan {
        op: LinalgOpKind::Trace,
        algorithm,
        complexity: ComplexityClass::ON,
        result_structure: S::Dense,
        failures: FailureAtomSet {
            singular_matrix: false,
            not_positive_definite: false,
            dimension_mismatch: dim_err,
        },
    }
}
