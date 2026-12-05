//! Structured matrix algebra (`Diagonal`, `UpperTriangular`, `LowerTriangular`,
//! `Symmetric`, `Hermitian`, `Orthogonal`, `Unitary`, `Banded`, `Spd`) and
//! `O(1)` zero-allocation closure tables (`R6-02a/linalg-ops`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

/// Static algebraic structure tag attached to a matrix value or parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StructuredMatrixKind {
    /// General unstructured dense matrix.
    Dense,
    /// Diagonal matrix (`A[i, j] == 0` for `i != j`).
    Diagonal {
        /// `true` when every diagonal entry is statically proven non-zero.
        nonzero_proven: bool,
    },
    /// Upper-triangular matrix (`A[i, j] == 0` for `i > j`).
    UpperTriangular {
        /// `true` when every diagonal entry equals `1`.
        unit_diag: bool,
        /// `true` when every diagonal entry is statically proven non-zero.
        nonzero_diag: bool,
    },
    /// Lower-triangular matrix (`A[i, j] == 0` for `i < j`).
    LowerTriangular {
        /// `true` when every diagonal entry equals `1`.
        unit_diag: bool,
        /// `true` when every diagonal entry is statically proven non-zero.
        nonzero_diag: bool,
    },
    /// Real symmetric matrix (`A^T == A`).
    Symmetric,
    /// Complex Hermitian matrix (`A^H == A`).
    Hermitian,
    /// Real orthogonal matrix (`Q^T Q == I`).
    Orthogonal,
    /// Complex unitary matrix (`U^H U == I`).
    Unitary,
    /// Banded matrix with lower bandwidth `lower_bw` and upper bandwidth `upper_bw`.
    Banded {
        /// Maximum non-zero sub-diagonal offset (`i - j <= lower_bw`).
        lower_bw: u16,
        /// Maximum non-zero super-diagonal offset (`j - i <= upper_bw`).
        upper_bw: u16,
    },
    /// Symmetric positive-definite matrix (`A^T == A`, `x^T A x > 0` for `x != 0`).
    Spd,
}

impl StructuredMatrixKind {
    /// Maps a `prelude.linalg` struct name to its default [`StructuredMatrixKind`].
    #[must_use]
    pub fn from_prelude_name(name: &str) -> Option<Self> {
        match name {
            "Diagonal" => Some(Self::Diagonal {
                nonzero_proven: false,
            }),
            "UpperTriangular" => Some(Self::UpperTriangular {
                unit_diag: false,
                nonzero_diag: false,
            }),
            "LowerTriangular" => Some(Self::LowerTriangular {
                unit_diag: false,
                nonzero_diag: false,
            }),
            "Symmetric" => Some(Self::Symmetric),
            "Hermitian" => Some(Self::Hermitian),
            "Orthogonal" => Some(Self::Orthogonal),
            "Unitary" => Some(Self::Unitary),
            "Banded" => Some(Self::Banded {
                lower_bw: 1,
                upper_bw: 1,
            }),
            "Spd" => Some(Self::Spd),
            _ => None,
        }
    }

    /// Canonical Zed display name for diagnostics and reporting.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Dense => "Dense",
            Self::Diagonal { .. } => "Diagonal",
            Self::UpperTriangular { .. } => "UpperTriangular",
            Self::LowerTriangular { .. } => "LowerTriangular",
            Self::Symmetric => "Symmetric",
            Self::Hermitian => "Hermitian",
            Self::Orthogonal => "Orthogonal",
            Self::Unitary => "Unitary",
            Self::Banded { .. } => "Banded",
            Self::Spd => "Spd",
        }
    }

    /// Returns `true` when this structure statically guarantees nonsingularity,
    /// allowing `#singularMatrix` to be elided from `solve`/`inv`.
    #[must_use]
    pub const fn is_guaranteed_nonsingular(self) -> bool {
        matches!(
            self,
            Self::Orthogonal
                | Self::Unitary
                | Self::Spd
                | Self::Diagonal {
                    nonzero_proven: true
                }
                | Self::UpperTriangular {
                    unit_diag: true,
                    ..
                }
                | Self::UpperTriangular {
                    nonzero_diag: true,
                    ..
                }
                | Self::LowerTriangular {
                    unit_diag: true,
                    ..
                }
                | Self::LowerTriangular {
                    nonzero_diag: true,
                    ..
                }
        )
    }

    /// Returns `true` when this structure statically guarantees SPD, eliding
    /// `#notPositiveDefinite` from `cholesky` and SPD `solve`/`inv`.
    #[must_use]
    pub const fn is_guaranteed_spd(self) -> bool {
        matches!(self, Self::Spd)
    }

    /// Returns `true` when the structure intrinsically denotes a square matrix.
    #[must_use]
    pub const fn requires_square(self) -> bool {
        !matches!(self, Self::Dense | Self::Banded { .. })
    }
}

/// `O(1)` zero-allocation algebraic closure law for matrix multiplication `A * B`.
#[must_use]
pub const fn closure_matmul(
    lhs: StructuredMatrixKind,
    rhs: StructuredMatrixKind,
) -> StructuredMatrixKind {
    use StructuredMatrixKind as S;
    match (lhs, rhs) {
        (S::Diagonal { nonzero_proven: a }, S::Diagonal { nonzero_proven: b }) => S::Diagonal {
            nonzero_proven: a && b,
        },
        (S::Orthogonal, S::Orthogonal) => S::Orthogonal,
        (S::Unitary, S::Unitary) => S::Unitary,
        (
            S::Banded {
                lower_bw: l1,
                upper_bw: u1,
            },
            S::Banded {
                lower_bw: l2,
                upper_bw: u2,
            },
        ) => S::Banded {
            lower_bw: l1.saturating_add(l2),
            upper_bw: u1.saturating_add(u2),
        },
        (S::Diagonal { .. }, S::Banded { lower_bw, upper_bw })
        | (S::Banded { lower_bw, upper_bw }, S::Diagonal { .. }) => {
            S::Banded { lower_bw, upper_bw }
        }
        _ => closure_matmul_triangular(lhs, rhs),
    }
}

const fn closure_matmul_triangular(
    lhs: StructuredMatrixKind,
    rhs: StructuredMatrixKind,
) -> StructuredMatrixKind {
    use StructuredMatrixKind as S;
    match (lhs, rhs) {
        (
            S::UpperTriangular {
                unit_diag: u1,
                nonzero_diag: n1,
            },
            S::UpperTriangular {
                unit_diag: u2,
                nonzero_diag: n2,
            },
        ) => S::UpperTriangular {
            unit_diag: u1 && u2,
            nonzero_diag: (u1 || n1) && (u2 || n2),
        },
        (
            S::LowerTriangular {
                unit_diag: u1,
                nonzero_diag: n1,
            },
            S::LowerTriangular {
                unit_diag: u2,
                nonzero_diag: n2,
            },
        ) => S::LowerTriangular {
            unit_diag: u1 && u2,
            nonzero_diag: (u1 || n1) && (u2 || n2),
        },
        (
            S::Diagonal { nonzero_proven },
            S::UpperTriangular {
                unit_diag,
                nonzero_diag,
            },
        )
        | (
            S::UpperTriangular {
                unit_diag,
                nonzero_diag,
            },
            S::Diagonal { nonzero_proven },
        ) => S::UpperTriangular {
            unit_diag: false,
            nonzero_diag: nonzero_proven && (unit_diag || nonzero_diag),
        },
        (
            S::Diagonal { nonzero_proven },
            S::LowerTriangular {
                unit_diag,
                nonzero_diag,
            },
        )
        | (
            S::LowerTriangular {
                unit_diag,
                nonzero_diag,
            },
            S::Diagonal { nonzero_proven },
        ) => S::LowerTriangular {
            unit_diag: false,
            nonzero_diag: nonzero_proven && (unit_diag || nonzero_diag),
        },
        _ => S::Dense,
    }
}

/// `O(1)` zero-allocation algebraic closure law for matrix addition `A + B`.
#[must_use]
pub const fn closure_add(
    lhs: StructuredMatrixKind,
    rhs: StructuredMatrixKind,
) -> StructuredMatrixKind {
    use StructuredMatrixKind as S;
    match (lhs, rhs) {
        (S::Diagonal { .. }, S::Diagonal { .. }) => S::Diagonal {
            nonzero_proven: false,
        },
        (S::UpperTriangular { .. }, S::UpperTriangular { .. }) => S::UpperTriangular {
            unit_diag: false,
            nonzero_diag: false,
        },
        (S::LowerTriangular { .. }, S::LowerTriangular { .. }) => S::LowerTriangular {
            unit_diag: false,
            nonzero_diag: false,
        },
        (S::Spd, S::Spd) => S::Spd,
        (
            S::Symmetric | S::Spd | S::Diagonal { .. },
            S::Symmetric | S::Spd | S::Diagonal { .. },
        ) => S::Symmetric,
        (S::Hermitian, S::Hermitian | S::Symmetric | S::Spd)
        | (S::Symmetric | S::Spd, S::Hermitian) => S::Hermitian,
        (
            S::Banded {
                lower_bw: l1,
                upper_bw: u1,
            },
            S::Banded {
                lower_bw: l2,
                upper_bw: u2,
            },
        ) => S::Banded {
            lower_bw: if l1 >= l2 { l1 } else { l2 },
            upper_bw: if u1 >= u2 { u1 } else { u2 },
        },
        _ => S::Dense,
    }
}

/// `O(1)` zero-allocation algebraic closure law for matrix transpose `A^T`.
#[must_use]
pub const fn closure_transpose(kind: StructuredMatrixKind) -> StructuredMatrixKind {
    use StructuredMatrixKind as S;
    match kind {
        S::UpperTriangular {
            unit_diag,
            nonzero_diag,
        } => S::LowerTriangular {
            unit_diag,
            nonzero_diag,
        },
        S::LowerTriangular {
            unit_diag,
            nonzero_diag,
        } => S::UpperTriangular {
            unit_diag,
            nonzero_diag,
        },
        S::Banded { lower_bw, upper_bw } => S::Banded {
            lower_bw: upper_bw,
            upper_bw: lower_bw,
        },
        other => other,
    }
}

/// `O(1)` zero-allocation algebraic closure law for matrix negation `-A`.
#[must_use]
pub const fn closure_neg(kind: StructuredMatrixKind) -> StructuredMatrixKind {
    use StructuredMatrixKind as S;
    match kind {
        S::Spd => S::Symmetric,
        S::UpperTriangular {
            unit_diag,
            nonzero_diag,
        } => S::UpperTriangular {
            unit_diag: false,
            nonzero_diag: unit_diag || nonzero_diag,
        },
        S::LowerTriangular {
            unit_diag,
            nonzero_diag,
        } => S::LowerTriangular {
            unit_diag: false,
            nonzero_diag: unit_diag || nonzero_diag,
        },
        other => other,
    }
}

/// `O(1)` zero-allocation algebraic closure law for matrix inversion `A^{-1}`.
#[must_use]
pub const fn closure_inv(kind: StructuredMatrixKind) -> StructuredMatrixKind {
    use StructuredMatrixKind as S;
    match kind {
        S::Diagonal { .. } => S::Diagonal {
            nonzero_proven: true,
        },
        S::UpperTriangular { unit_diag, .. } => S::UpperTriangular {
            unit_diag,
            nonzero_diag: true,
        },
        S::LowerTriangular { unit_diag, .. } => S::LowerTriangular {
            unit_diag,
            nonzero_diag: true,
        },
        S::Banded { .. } | S::Dense => S::Dense,
        other => other,
    }
}
