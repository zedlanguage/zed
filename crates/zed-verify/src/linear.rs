//! Exact sparse linear inequality rows, linear problems, and the 3-opcode
//! Farkas / Gomory–Chvátal linear contradiction certificate (`LinearCert`).
//!
//! Every row denotes `Σ coeff_i · x[var_i] <= bound` over exact integers.
//! Rational-coefficient constraints are represented by their positively scaled
//! integer form, which denotes the identical solution set.

use zed_num::{Int, Rat};

/// Value domain of one linear variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VarDomain {
    /// Integer-valued variable (eligible for Gomory–Chvátal tightening).
    Int,
    /// Rational-valued variable (only positive linear combination is sound).
    Rat,
}

/// One sparse term `coeff · x[var]`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinearTerm {
    /// Variable index into [`LinearProblem::domains`].
    pub var: u32,
    /// Exact nonzero integer coefficient.
    pub coeff: Int,
}

/// Canonical sparse inequality `Σ coeff_i · x[var_i] <= bound`.
///
/// Canonical form: `terms` strictly ascending by `var` with every `coeff`
/// nonzero. The empty term list denotes the constant inequality `0 <= bound`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct LinearIneq {
    /// Strictly ascending nonzero sparse terms.
    pub terms: Vec<LinearTerm>,
    /// Exact right-hand side.
    pub bound: Int,
}

impl LinearIneq {
    /// Builds an inequality from `(var, coeff)` pairs without canonicalizing.
    #[must_use]
    pub fn from_pairs(pairs: &[(u32, i64)], bound: i64) -> Self {
        Self {
            terms: pairs
                .iter()
                .map(|&(var, coeff)| LinearTerm {
                    var,
                    coeff: Int::from(coeff),
                })
                .collect(),
            bound: Int::from(bound),
        }
    }

    /// Builds an equivalent exact integer inequality from rational `(var, coeff)`
    /// pairs and a rational bound by scaling through the positive `lcm` of all
    /// denominators (zero floating point, exact solution-set preservation).
    #[must_use]
    pub fn from_rat_pairs(pairs: &[(u32, Rat)], bound: &Rat) -> Self {
        let mut scale = bound.den_ref().clone();
        for (_, coeff) in pairs {
            scale = scale.lcm(coeff.den_ref());
        }
        let scale_rat = |r: &Rat| -> Int {
            let one = Int::one();
            let factor = scale.div_floor(r.den_ref()).unwrap_or(one);
            r.num_ref().mul(&factor)
        };
        Self {
            terms: pairs
                .iter()
                .map(|(var, coeff)| LinearTerm {
                    var: *var,
                    coeff: scale_rat(coeff),
                })
                .collect(),
            bound: scale_rat(bound),
        }
    }

    /// Returns `true` when this row is the trivially false constant `0 <= b`, `b < 0`.
    #[must_use]
    pub fn is_contradiction(&self) -> bool {
        self.terms.is_empty() && self.bound.is_negative()
    }
}

/// Structural defect in a premise or goal row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowDefect {
    /// Term `position` repeats or precedes the previous variable index.
    UnsortedOrDuplicateVar {
        /// Zero-based term position.
        position: usize,
    },
    /// Term `position` carries a zero coefficient.
    ZeroCoefficient {
        /// Zero-based term position.
        position: usize,
    },
    /// Term references a variable outside the declared domain table.
    VarOutOfRange {
        /// Offending variable index.
        var: u32,
    },
}

/// Linear constraint store cited by a [`FarkasCert`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct LinearProblem {
    /// Value domain of every variable `x[0..domains.len()]`.
    pub domains: Vec<VarDomain>,
    /// Premise inequalities cited by `FarkasStep::Premise(id)`.
    pub premises: Vec<LinearIneq>,
    /// Optional target inequality refuted through `FarkasStep::NegatedGoal`.
    pub goal: Option<LinearIneq>,
}

/// Strictly positive exact combination `w1 · row[r1] + w2 · row[r2]`, followed
/// by optional Gomory–Chvátal divide-and-floor tightening by `divisor`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Combine {
    /// Strictly positive weight of `row[r1]`.
    pub w1: Int,
    /// Earlier step index of the first row.
    pub r1: u32,
    /// Strictly positive weight of `row[r2]`.
    pub w2: Int,
    /// Earlier step index of the second row (may equal `r1`).
    pub r2: u32,
    /// Optional strictly positive integer tightening divisor.
    pub divisor: Option<Int>,
}

/// One opcode of the 3-opcode linear contradiction certificate.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FarkasStep {
    /// Cites premise `LinearProblem::premises[id]`.
    Premise(u32),
    /// Cites the integer negation `-a · x <= -b - 1` of the goal `a · x <= b`.
    NegatedGoal,
    /// Positive combination plus optional tightening of two earlier rows.
    Combine(Combine),
}

impl FarkasStep {
    /// Constructs a pure positive linear combination `w1 · row[r1] + w2 · row[r2]`.
    #[must_use]
    pub fn add_scaled(w1: Int, r1: u32, w2: Int, r2: u32) -> Self {
        Self::Combine(Combine {
            w1,
            r1,
            w2,
            r2,
            divisor: None,
        })
    }

    /// Constructs a single-row Gomory–Chvátal divide-and-floor tightening of
    /// `row` by `divisor` (encoded via `1·row + 1·row` divided by `2·divisor`,
    /// preserving exact floor division `floor(2b / 2d) == floor(b / d)`).
    #[must_use]
    pub fn gomory_cut(row: u32, divisor: Int) -> Self {
        Self::Combine(Combine {
            w1: Int::one(),
            r1: row,
            w2: Int::one(),
            r2: row,
            divisor: Some(divisor.mul(&Int::from(2))),
        })
    }
}

/// Ordered 3-opcode linear contradiction certificate whose final row must be
/// a constant inequality `0 <= b` with `b < 0`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct FarkasCert {
    /// Topologically ordered steps (every reference points strictly backward).
    pub steps: Vec<FarkasStep>,
}

/// Design-level name of the 3-opcode linear contradiction witness.
pub type LinearCert = FarkasCert;

/// Checks that `row` is canonical and only references declared variables.
pub(crate) fn check_row(row: &LinearIneq, var_count: usize) -> Result<(), RowDefect> {
    let mut prev: Option<u32> = None;
    for (position, term) in row.terms.iter().enumerate() {
        if term.var as usize >= var_count {
            return Err(RowDefect::VarOutOfRange { var: term.var });
        }
        if prev.is_some_and(|p| term.var <= p) {
            return Err(RowDefect::UnsortedOrDuplicateVar { position });
        }
        if term.coeff.is_zero() {
            return Err(RowDefect::ZeroCoefficient { position });
        }
        prev = Some(term.var);
    }
    Ok(())
}

/// Returns `w1 · a + w2 · b` by a single sparse merge in `O(nnz(a) + nnz(b))`,
/// dropping cancelled terms so the result stays canonical.
pub(crate) fn weighted_sum(w1: &Int, a: &LinearIneq, w2: &Int, b: &LinearIneq) -> LinearIneq {
    let mut terms = Vec::with_capacity(a.terms.len() + b.terms.len());
    let (mut i, mut j) = (0usize, 0usize);
    loop {
        let (var, coeff) = match (a.terms.get(i), b.terms.get(j)) {
            (Some(ta), Some(tb)) if ta.var == tb.var => {
                i += 1;
                j += 1;
                (ta.var, w1.mul(&ta.coeff).add(&w2.mul(&tb.coeff)))
            }
            (Some(ta), Some(tb)) if ta.var < tb.var => {
                i += 1;
                (ta.var, w1.mul(&ta.coeff))
            }
            (Some(ta), None) => {
                i += 1;
                (ta.var, w1.mul(&ta.coeff))
            }
            (_, Some(tb)) => {
                j += 1;
                (tb.var, w2.mul(&tb.coeff))
            }
            (None, None) => break,
        };
        if !coeff.is_zero() {
            terms.push(LinearTerm { var, coeff });
        }
    }
    LinearIneq {
        terms,
        bound: w1.mul(&a.bound).add(&w2.mul(&b.bound)),
    }
}
