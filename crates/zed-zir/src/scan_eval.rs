//! Exact iterative associative combiner algebra and two-pass Blelloch parallel
//! prefix-scan reference evaluator for differential verification against
//! sequential left-to-right scans.

use std::cmp::Ordering;

use zed_num::Int;

use crate::scan::{ScanDirection, ScanSemiring};

/// Extended arbitrary-precision integer supporting tropical semiring identities
/// (`-inf` for `MaxAdd`/`MaxMin`, `+inf` for `MinAdd`/`MaxMin`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExtInt {
    /// Negative infinity (`-inf`, additive identity for `max`).
    NegInf,
    /// Exact arbitrary-precision integer value.
    Finite(Int),
    /// Positive infinity (`+inf`, additive identity for `min`).
    PosInf,
}

impl ExtInt {
    /// Wraps a signed 64-bit integer as [`ExtInt::Finite`].
    #[must_use]
    pub fn finite(v: i64) -> Self {
        Self::Finite(Int::from(v))
    }

    /// Returns the finite [`Int`] value if not infinite.
    #[must_use]
    pub const fn as_finite(&self) -> Option<&Int> {
        match self {
            Self::Finite(v) => Some(v),
            Self::NegInf | Self::PosInf => None,
        }
    }

    /// Evaluates semiring addition `self oplus other` under `semiring`.
    #[must_use]
    pub fn semiring_add(&self, other: &Self, semiring: ScanSemiring) -> Self {
        match semiring {
            ScanSemiring::AddMul => ext_add_standard(self, other),
            ScanSemiring::MaxAdd | ScanSemiring::MaxMin => {
                if self >= other {
                    self.clone()
                } else {
                    other.clone()
                }
            }
            ScanSemiring::MinAdd => {
                if self <= other {
                    self.clone()
                } else {
                    other.clone()
                }
            }
            ScanSemiring::OrAnd => Self::finite(i64::from(self.as_bool() || other.as_bool())),
        }
    }

    /// Evaluates semiring multiplication `self otimes other` under `semiring`.
    #[must_use]
    pub fn semiring_mul(&self, other: &Self, semiring: ScanSemiring) -> Self {
        match semiring {
            ScanSemiring::AddMul => ext_mul_standard(self, other),
            ScanSemiring::MaxAdd => match (self, other) {
                (Self::NegInf, _) | (_, Self::NegInf) => Self::NegInf,
                (Self::PosInf, _) | (_, Self::PosInf) => Self::PosInf,
                (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.add(b)),
            },
            ScanSemiring::MinAdd => match (self, other) {
                (Self::PosInf, _) | (_, Self::PosInf) => Self::PosInf,
                (Self::NegInf, _) | (_, Self::NegInf) => Self::NegInf,
                (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.add(b)),
            },
            ScanSemiring::MaxMin => {
                if self <= other {
                    self.clone()
                } else {
                    other.clone()
                }
            }
            ScanSemiring::OrAnd => Self::finite(i64::from(self.as_bool() && other.as_bool())),
        }
    }

    /// Additive identity `0_oplus` of `semiring`.
    #[must_use]
    pub fn semiring_zero(semiring: ScanSemiring) -> Self {
        match semiring {
            ScanSemiring::AddMul | ScanSemiring::OrAnd => Self::finite(0),
            ScanSemiring::MaxAdd | ScanSemiring::MaxMin => Self::NegInf,
            ScanSemiring::MinAdd => Self::PosInf,
        }
    }

    /// Multiplicative identity `1_otimes` of `semiring`.
    #[must_use]
    pub fn semiring_one(semiring: ScanSemiring) -> Self {
        match semiring {
            ScanSemiring::AddMul | ScanSemiring::OrAnd => Self::finite(1),
            ScanSemiring::MaxAdd | ScanSemiring::MinAdd => Self::finite(0),
            ScanSemiring::MaxMin => Self::PosInf,
        }
    }

    fn as_bool(&self) -> bool {
        match self {
            Self::Finite(v) => !v.is_zero(),
            Self::PosInf => true,
            Self::NegInf => false,
        }
    }
}

impl Ord for ExtInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::NegInf, Self::NegInf) | (Self::PosInf, Self::PosInf) => Ordering::Equal,
            (Self::NegInf, _) | (_, Self::PosInf) => Ordering::Less,
            (Self::PosInf, _) | (_, Self::NegInf) => Ordering::Greater,
            (Self::Finite(a), Self::Finite(b)) => a.cmp(b),
        }
    }
}

impl PartialOrd for ExtInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn ext_add_standard(lhs: &ExtInt, rhs: &ExtInt) -> ExtInt {
    match (lhs, rhs) {
        (ExtInt::Finite(a), ExtInt::Finite(b)) => ExtInt::Finite(a.add(b)),
        (ExtInt::NegInf, _) | (_, ExtInt::NegInf) => ExtInt::NegInf,
        (ExtInt::PosInf, _) | (_, ExtInt::PosInf) => ExtInt::PosInf,
    }
}

fn ext_mul_standard(lhs: &ExtInt, rhs: &ExtInt) -> ExtInt {
    match (lhs, rhs) {
        (ExtInt::Finite(a), ExtInt::Finite(b)) => ExtInt::Finite(a.mul(b)),
        (ExtInt::Finite(z), _) | (_, ExtInt::Finite(z)) if z.is_zero() => ExtInt::finite(0),
        _ => {
            let lhs_neg = matches!(lhs, ExtInt::NegInf)
                || matches!(lhs, ExtInt::Finite(v) if *v < Int::zero());
            let rhs_neg = matches!(rhs, ExtInt::NegInf)
                || matches!(rhs, ExtInt::Finite(v) if *v < Int::zero());
            if lhs_neg ^ rhs_neg {
                ExtInt::NegInf
            } else {
                ExtInt::PosInf
            }
        }
    }
}

/// Element `(a, b)` of the associative semiring-affine function monoid
/// `f(s) = (a otimes s) oplus b`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AffineElem<T> {
    /// Multiplicative coefficient `a`.
    pub a: T,
    /// Additive offset `b`.
    pub b: T,
}

impl<T> AffineElem<T> {
    /// Constructs an affine pair `(a, b)`.
    #[must_use]
    pub const fn new(a: T, b: T) -> Self {
        Self { a, b }
    }
}

/// Returns the identity affine element `(1_otimes, 0_oplus)` for `semiring`.
#[must_use]
pub fn affine_identity(semiring: ScanSemiring) -> AffineElem<ExtInt> {
    AffineElem {
        a: ExtInt::semiring_one(semiring),
        b: ExtInt::semiring_zero(semiring),
    }
}

/// Left-to-right associative composition `second o first` over `semiring`:
/// `(a2, b2) o (a1, b1) = (a2 otimes a1, (a2 otimes b1) oplus b2)`.
#[must_use]
pub fn compose_affine(
    semiring: ScanSemiring,
    first: &AffineElem<ExtInt>,
    second: &AffineElem<ExtInt>,
) -> AffineElem<ExtInt> {
    let a = second.a.semiring_mul(&first.a, semiring);
    let b = second
        .a
        .semiring_mul(&first.b, semiring)
        .semiring_add(&second.b, semiring);
    AffineElem { a, b }
}

/// Evaluates an affine function `(a, b)` on initial state `seed`:
/// `(a otimes seed) oplus b`.
#[must_use]
pub fn apply_affine(semiring: ScanSemiring, elem: &AffineElem<ExtInt>, seed: &ExtInt) -> ExtInt {
    elem.a
        .semiring_mul(seed, semiring)
        .semiring_add(&elem.b, semiring)
}

/// Row-major `dim x dim` semiring matrix for coupled linear/tropical prefix scans.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SemiringMatrix {
    /// Square matrix side length (`cells.len() == dim * dim`).
    pub dim: usize,
    /// Row-major matrix entries.
    pub cells: Vec<ExtInt>,
}

impl SemiringMatrix {
    /// Constructs a `dim x dim` matrix from row-major `cells` if length matches.
    #[must_use]
    pub fn new(dim: usize, cells: Vec<ExtInt>) -> Option<Self> {
        let expected = dim.checked_mul(dim)?;
        if cells.len() == expected {
            Some(Self { dim, cells })
        } else {
            None
        }
    }

    /// Reads entry `(row, col)` if in bounds.
    #[must_use]
    pub fn get(&self, row: usize, col: usize) -> Option<&ExtInt> {
        if row < self.dim && col < self.dim {
            self.cells.get(row * self.dim + col)
        } else {
            None
        }
    }
}

/// Returns the `dim x dim` identity matrix `I_dim` over `semiring`.
#[must_use]
pub fn matrix_identity(dim: usize, semiring: ScanSemiring) -> SemiringMatrix {
    let zero = ExtInt::semiring_zero(semiring);
    let one = ExtInt::semiring_one(semiring);
    let mut cells = vec![zero; dim.saturating_mul(dim)];
    for i in 0..dim {
        if let Some(slot) = cells.get_mut(i * dim + i) {
            *slot = one.clone();
        }
    }
    SemiringMatrix { dim, cells }
}

/// Left-to-right associative composition `second * first` of two `dim x dim`
/// semiring matrices (`O(dim^3)` work, 100% iterative).
#[must_use]
pub fn compose_matrix(
    semiring: ScanSemiring,
    first: &SemiringMatrix,
    second: &SemiringMatrix,
) -> SemiringMatrix {
    let d = first.dim.min(second.dim);
    let zero = ExtInt::semiring_zero(semiring);
    let mut out = vec![zero.clone(); d.saturating_mul(d)];
    for r in 0..d {
        for c in 0..d {
            let mut acc = zero.clone();
            for k in 0..d {
                let lhs = &second.cells[r * second.dim + k];
                let rhs = &first.cells[k * first.dim + c];
                let prod = lhs.semiring_mul(rhs, semiring);
                acc = acc.semiring_add(&prod, semiring);
            }
            out[r * d + c] = acc;
        }
    }
    SemiringMatrix { dim: d, cells: out }
}

/// Evaluates `mat * vec` over `semiring`.
#[must_use]
pub fn apply_matrix(
    semiring: ScanSemiring,
    mat: &SemiringMatrix,
    vec_in: &[ExtInt],
) -> Vec<ExtInt> {
    let d = mat.dim.min(vec_in.len());
    let zero = ExtInt::semiring_zero(semiring);
    let mut out = Vec::with_capacity(d);
    for r in 0..d {
        let mut acc = zero.clone();
        for (c, v) in vec_in.iter().take(d).enumerate() {
            let prod = mat.cells[r * mat.dim + c].semiring_mul(v, semiring);
            acc = acc.semiring_add(&prod, semiring);
        }
        out.push(acc);
    }
    out
}

/// Finite-state transition function `f: {0..|S|-1} -> {0..|S|-1}` for `ScanFSM`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FsmMap {
    /// Transition image table where `table[s] = f(s)`.
    pub table: Vec<u32>,
}

/// Returns the identity transition map `id_S = [0, 1, ..., states - 1]`.
#[must_use]
pub fn fsm_identity(states: u32) -> FsmMap {
    FsmMap {
        table: (0..states).collect(),
    }
}

/// Left-to-right associative transition-table composition `(second o first)(s) = second[first[s]]`.
#[must_use]
pub fn compose_fsm(first: &FsmMap, second: &FsmMap) -> FsmMap {
    let mut out = Vec::with_capacity(first.table.len());
    for &mid in &first.table {
        let mapped = second.table.get(mid as usize).copied().unwrap_or(mid);
        out.push(mapped);
    }
    FsmMap { table: out }
}

/// Evaluates a finite-state transition map on initial state `seed`.
#[must_use]
pub fn apply_fsm(map: &FsmMap, seed: u32) -> u32 {
    map.table.get(seed as usize).copied().unwrap_or(seed)
}

/// Iterative two-pass Blelloch parallel prefix-scan reference evaluator
/// supporting arbitrary (including non-power-of-two) sequence lengths.
///
/// Returns `(prefixes, total_reduction)` where `prefixes.len() == elems.len()`.
#[must_use]
pub fn blelloch_scan_monoid<T: Clone, F>(
    direction: ScanDirection,
    elems: &[T],
    identity: T,
    combine: F,
) -> (Vec<T>, T)
where
    F: Fn(&T, &T) -> T,
{
    let n = elems.len();
    if n == 0 {
        return (Vec::new(), identity);
    }
    let m = n.next_power_of_two();
    let mut buf = Vec::with_capacity(m);
    buf.extend_from_slice(elems);
    buf.resize(m, identity.clone());

    // Up-sweep (reduction) phase.
    let mut step = 1usize;
    while step < m {
        let stride = step * 2;
        let mut i = stride - 1;
        while i < m {
            let merged = combine(&buf[i - step], &buf[i]);
            buf[i] = merged;
            i += stride;
        }
        step = stride;
    }

    let total = buf[m - 1].clone();
    buf[m - 1] = identity;

    // Down-sweep (prefix distribution) phase.
    let mut step = m / 2;
    while step >= 1 {
        let stride = step * 2;
        let mut i = stride - 1;
        while i < m {
            let left = buf[i - step].clone();
            let parent = buf[i].clone();
            buf[i - step] = parent.clone();
            buf[i] = combine(&parent, &left);
            i += stride;
        }
        step /= 2;
    }

    buf.truncate(n);
    match direction {
        ScanDirection::Exclusive => (buf, total),
        ScanDirection::Inclusive => {
            let mut inc = Vec::with_capacity(n);
            for (prefix, elem) in buf.iter().zip(elems.iter()) {
                inc.push(combine(prefix, elem));
            }
            (inc, total)
        }
    }
}

/// Strict left-to-right sequential prefix scan for differential parity testing
/// against [`blelloch_scan_monoid`].
#[must_use]
pub fn sequential_scan_monoid<T: Clone, F>(
    direction: ScanDirection,
    elems: &[T],
    identity: T,
    combine: F,
) -> (Vec<T>, T)
where
    F: Fn(&T, &T) -> T,
{
    let mut acc = identity;
    let mut out = Vec::with_capacity(elems.len());
    for elem in elems {
        match direction {
            ScanDirection::Exclusive => {
                out.push(acc.clone());
                acc = combine(&acc, elem);
            }
            ScanDirection::Inclusive => {
                acc = combine(&acc, elem);
                out.push(acc.clone());
            }
        }
    }
    (out, acc)
}
