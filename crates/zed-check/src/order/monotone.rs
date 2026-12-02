//! Iterative monotonicity classification over `zed-domains` algebraic [`KeyExpr`]
//! and [`InjectivityWitness`] values (`R3-02b2`).

use std::cmp::Ordering;

use zed_domains::{
    Bound, Congruence, InjectivityWitness, IntDomain, Interval, KeyDomain, KeyExpr, PieceBranch,
    WitnessDetail,
};
use zed_num::{DEFAULT_CRT_MAX_BITS, Int, Rat};

use crate::order::mono_alg::Monotonicity;

/// Classifies the global monotonicity of univariate key expression `expr` over
/// coordinate `0` with domain `domain`, optionally cross-checked against an
/// [`InjectivityWitness`].
///
/// Uses an explicit worklist stack (100% iterative, zero recursion).
#[must_use]
pub fn classify_key_expr_monotonicity(
    expr: &KeyExpr,
    domain: &KeyDomain,
    witness: Option<&InjectivityWitness>,
) -> Monotonicity {
    let direct = classify_key_expr_iter(expr, domain);
    if direct.is_monotone() {
        return direct;
    }
    witness.map_or(Monotonicity::NonMonotone, |w| {
        classify_witness_monotonicity(w, domain)
    })
}

/// Classifies global monotonicity directly from a verified [`InjectivityWitness`].
///
/// Conservatively returns [`Monotonicity::NonMonotone`] for witnesses that prove
/// injectivity without global order preservation (permutations, modulo,
/// Euclidean packing, multi-column affine maps, or uninspected piecewise maps).
#[must_use]
pub fn classify_witness_monotonicity(
    witness: &InjectivityWitness,
    domain: &KeyDomain,
) -> Monotonicity {
    let mut cur = witness;
    loop {
        match &cur.detail {
            WitnessDetail::Identity => return Monotonicity::StrictIncreasing,
            WitnessDetail::MonotoneIntAffine { slope, .. } => {
                return if matches!(domain, KeyDomain::Int(_)) {
                    classify_int_slope(slope)
                } else {
                    Monotonicity::NonMonotone
                };
            }
            WitnessDetail::MonotoneRatAffine { slope, .. } => {
                return if matches!(domain, KeyDomain::Rat { .. } | KeyDomain::Int(_)) {
                    classify_rat_slope(slope)
                } else {
                    Monotonicity::NonMonotone
                };
            }
            WitnessDetail::MonotonePower { exp } => {
                return classify_int_pow_monotonicity(*exp, domain);
            }
            WitnessDetail::Tagged { .. } => {
                if let Some(sub) = cur.sub_witnesses.first() {
                    cur = sub;
                } else {
                    return Monotonicity::NonMonotone;
                }
            }
            WitnessDetail::PiecewiseMonotone { .. }
            | WitnessDetail::Permutation { .. }
            | WitnessDetail::ComponentProduct { .. }
            | WitnessDetail::Residue { .. }
            | WitnessDetail::ContiguousMod { .. }
            | WitnessDetail::EuclideanStride { .. }
            | WitnessDetail::EuclideanUnpack { .. }
            | WitnessDetail::AffineRank { .. }
            | WitnessDetail::VerifiedCall { .. }
            | WitnessDetail::UniqueField { .. }
            | WitnessDetail::BitSwizzle { .. } => return Monotonicity::NonMonotone,
        }
    }
}

fn classify_key_expr_iter(root: &KeyExpr, domain: &KeyDomain) -> Monotonicity {
    enum Step<'a> {
        Eval(&'a KeyExpr),
        ComposeOuter(Monotonicity),
    }
    let mut work = vec![Step::Eval(root)];
    let mut vals: Vec<Monotonicity> = Vec::new();

    while let Some(step) = work.pop() {
        match step {
            Step::ComposeOuter(outer) => {
                let inner = vals.pop().unwrap_or(Monotonicity::NonMonotone);
                vals.push(outer.compose(inner));
            }
            Step::Eval(expr) => match expr {
                KeyExpr::Coord(0) => vals.push(Monotonicity::StrictIncreasing),
                KeyExpr::ConstInt(_) | KeyExpr::ConstRat(_) | KeyExpr::ConstTag(_) => {
                    vals.push(Monotonicity::Constant);
                }
                KeyExpr::IntLinear { terms, .. } if matches!(domain, KeyDomain::Int(_)) => {
                    vals.push(classify_int_linear_terms(terms));
                }
                KeyExpr::RatLinear { terms, .. }
                    if matches!(domain, KeyDomain::Rat { .. } | KeyDomain::Int(_)) =>
                {
                    vals.push(classify_rat_linear_terms(terms));
                }
                KeyExpr::IntPow { coord: 0, exp } => {
                    vals.push(classify_int_pow_monotonicity(*exp, domain));
                }
                KeyExpr::Tag { inner, .. } => work.push(Step::Eval(inner)),
                KeyExpr::Div { inner, divisor }
                    if divisor.is_positive() && matches!(domain, KeyDomain::Int(_)) =>
                {
                    work.push(Step::ComposeOuter(Monotonicity::WeakIncreasing));
                    work.push(Step::Eval(inner));
                }
                KeyExpr::Piecewise { coord: 0, branches } => {
                    vals.push(classify_piecewise_monotonicity(branches, domain));
                }
                _ => vals.push(Monotonicity::NonMonotone),
            },
        }
    }
    vals.pop().unwrap_or(Monotonicity::NonMonotone)
}

fn classify_int_slope(slope: &Int) -> Monotonicity {
    if slope.is_zero() {
        Monotonicity::Constant
    } else if slope.is_positive() {
        Monotonicity::StrictIncreasing
    } else {
        Monotonicity::StrictDecreasing
    }
}

fn classify_rat_slope(slope: &Rat) -> Monotonicity {
    if slope.is_zero() {
        Monotonicity::Constant
    } else if slope.is_positive() {
        Monotonicity::StrictIncreasing
    } else {
        Monotonicity::StrictDecreasing
    }
}

fn classify_int_linear_terms(terms: &[(u32, Int)]) -> Monotonicity {
    let mut slope = Int::zero();
    for (coord, coeff) in terms {
        if coeff.is_zero() {
            continue;
        }
        if *coord != 0 {
            return Monotonicity::NonMonotone;
        }
        slope = slope.add(coeff);
    }
    classify_int_slope(&slope)
}

fn classify_rat_linear_terms(terms: &[(u32, Rat)]) -> Monotonicity {
    let mut slope = Rat::zero();
    for (coord, coeff) in terms {
        if coeff.is_zero() {
            continue;
        }
        if *coord != 0 {
            return Monotonicity::NonMonotone;
        }
        slope = slope.add(coeff);
    }
    classify_rat_slope(&slope)
}

fn classify_int_pow_monotonicity(exp: u32, domain: &KeyDomain) -> Monotonicity {
    let KeyDomain::Int(id) = domain else {
        return Monotonicity::NonMonotone;
    };
    if exp == 0 {
        return Monotonicity::Constant;
    }
    if exp % 2 == 1 {
        return Monotonicity::StrictIncreasing;
    }
    let non_neg = id
        .interval()
        .lo()
        .is_some_and(|lo| *lo >= Bound::Finite(Int::zero()));
    if non_neg {
        return Monotonicity::StrictIncreasing;
    }
    let non_pos = id
        .interval()
        .hi()
        .is_some_and(|hi| *hi <= Bound::Finite(Int::zero()));
    if non_pos {
        return Monotonicity::StrictDecreasing;
    }
    Monotonicity::NonMonotone
}

struct ActivePiece {
    dom: IntDomain,
    slope: Int,
    img_lo: Bound,
    img_hi: Bound,
    is_singleton: bool,
}

/// Verifies global monotonicity of a piecewise integer map over disjoint
/// intervals covering `domain`, ensuring both consistent branch slopes AND
/// monotonic image separation between adjacent sorted intervals.
#[must_use]
pub fn classify_piecewise_monotonicity(
    branches: &[PieceBranch],
    domain: &KeyDomain,
) -> Monotonicity {
    let KeyDomain::Int(base_dom) = domain else {
        return Monotonicity::NonMonotone;
    };
    let Some(mut pieces) = collect_active_pieces(branches, base_dom) else {
        return Monotonicity::NonMonotone;
    };
    if pieces.is_empty() {
        return Monotonicity::NonMonotone;
    }
    pieces.sort_by(|a, b| cmp_interval_lo(a.dom.interval(), b.dom.interval()));
    if !pieces_disjoint_and_cover(base_dom, &pieces) {
        return Monotonicity::NonMonotone;
    }
    classify_sorted_pieces(&pieces)
}

fn collect_active_pieces(
    branches: &[PieceBranch],
    base_dom: &IntDomain,
) -> Option<Vec<ActivePiece>> {
    let mut out = Vec::with_capacity(branches.len());
    for br in branches {
        let Some(br_dom) = IntDomain::reduce(br.domain.clone(), Congruence::top(), None) else {
            continue;
        };
        let active_dom = match br_dom.meet(base_dom, DEFAULT_CRT_MAX_BITS) {
            Ok(Some(d)) => d,
            Ok(None) => continue,
            Err(_) => return None,
        };
        let (a, b) = extract_univariate_linear(&br.expr)?;
        let img = active_dom
            .interval()
            .mul(&Interval::singleton(a.clone()))
            .add(&Interval::singleton(b));
        let img_lo = img.lo()?.clone();
        let img_hi = img.hi()?.clone();
        let is_singleton = active_dom.interval().as_singleton().is_some();
        out.push(ActivePiece {
            dom: active_dom,
            slope: a,
            img_lo,
            img_hi,
            is_singleton,
        });
    }
    Some(out)
}

pub(crate) fn extract_univariate_linear(expr: &KeyExpr) -> Option<(Int, Int)> {
    match expr {
        KeyExpr::Coord(0) => Some((Int::one(), Int::zero())),
        KeyExpr::ConstInt(c) => Some((Int::zero(), c.clone())),
        KeyExpr::IntLinear { terms, offset } => {
            let mut slope = Int::zero();
            for (c, v) in terms {
                if v.is_zero() {
                    continue;
                }
                if *c != 0 {
                    return None;
                }
                slope = slope.add(v);
            }
            Some((slope, offset.clone()))
        }
        _ => None,
    }
}

fn cmp_interval_lo(a: &Interval, b: &Interval) -> Ordering {
    a.lo().cmp(&b.lo())
}

fn pieces_disjoint_and_cover(base_dom: &IntDomain, pieces: &[ActivePiece]) -> bool {
    let (Some(base_lo), Some(base_hi), Some(first_lo), Some(last_hi)) = (
        base_dom.interval().lo(),
        base_dom.interval().hi(),
        pieces.first().and_then(|p| p.dom.interval().lo()),
        pieces.last().and_then(|p| p.dom.interval().hi()),
    ) else {
        return false;
    };
    if first_lo > base_lo || last_hi < base_hi {
        return false;
    }
    for win in pieces.windows(2) {
        if !win[0].dom.interval().meet(win[1].dom.interval()).is_empty() {
            return false;
        }
        let adjacent = matches!(
            (win[0].dom.interval().hi(), win[1].dom.interval().lo()),
            (Some(Bound::Finite(hi)), Some(Bound::Finite(lo))) if hi.add(&Int::one()) >= *lo
        );
        if !adjacent {
            return false;
        }
    }
    true
}

fn classify_sorted_pieces(pieces: &[ActivePiece]) -> Monotonicity {
    let all_const = pieces.iter().all(|p| p.img_lo == p.img_hi)
        && pieces.windows(2).all(|w| w[0].img_lo == w[1].img_lo);
    if all_const {
        return Monotonicity::Constant;
    }
    let inc_ok = pieces
        .iter()
        .all(|p| p.is_singleton || !p.slope.is_negative());
    if inc_ok && pieces.windows(2).all(|w| w[0].img_hi <= w[1].img_lo) {
        let strict = pieces
            .iter()
            .all(|p| p.is_singleton || p.slope.is_positive())
            && pieces.windows(2).all(|w| w[0].img_hi < w[1].img_lo);
        return if strict {
            Monotonicity::StrictIncreasing
        } else {
            Monotonicity::WeakIncreasing
        };
    }
    let dec_ok = pieces
        .iter()
        .all(|p| p.is_singleton || !p.slope.is_positive());
    if dec_ok && pieces.windows(2).all(|w| w[0].img_lo >= w[1].img_hi) {
        let strict = pieces
            .iter()
            .all(|p| p.is_singleton || p.slope.is_negative())
            && pieces.windows(2).all(|w| w[0].img_lo > w[1].img_hi);
        return if strict {
            Monotonicity::StrictDecreasing
        } else {
            Monotonicity::WeakDecreasing
        };
    }
    Monotonicity::NonMonotone
}
