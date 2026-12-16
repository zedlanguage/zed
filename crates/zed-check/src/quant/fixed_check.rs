//! Static overflow checking and worst-case bit-width derivation for
//! `Fixed(intBits: m, fracBits: n)` / `UFixed(intBits: m, fracBits: n)` via
//! `zed-domains` intervals (`design/04-05 §5`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::{Bound, CanonFloat, FloatInterval, Interval};
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_types::FloatDomain;
use zed_types::quant::{FixedSpec, FixedStorage, MAX_FIXED_TOTAL_BITS};

use super::E_QUANT_INVALID_SPEC;
use super::fixed_witness::{build_corner_witness, diag_fixed_overflow};

/// Single topologically ordered operation node for static `Fixed`/`UFixed` range checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FixedExpr {
    /// Statically bounded input variable `[lo, hi]` derived from `zed-domains`.
    Input {
        /// Parameter or binding name (used in concrete overflow witnesses).
        name: String,
        /// Exact rational lower bound.
        lo: Rat,
        /// Exact rational upper bound.
        hi: Rat,
        /// Optional source `FixedSpec` of this input.
        spec: Option<FixedSpec>,
    },
    /// Exact rational constant.
    Const(Rat),
    /// Unary negation `-a`.
    Neg(u32),
    /// Absolute value `|a|`.
    Abs(u32),
    /// Addition `a + b`.
    Add(u32, u32),
    /// Subtraction `a - b`.
    Sub(u32, u32),
    /// Exact widening multiplication `a * b` (`Qm1.n1 * Qm2.n2 -> Q(m1+m2).(n1+n2)`).
    Mul(u32, u32),
    /// Exact `min(a, b)`.
    Min(u32, u32),
    /// Exact `max(a, b)`.
    Max(u32, u32),
    /// Control-flow interval hull (`[min(al, bl), max(ah, bh)]`) across live branches.
    Join(u32, u32),
    /// Exact monotone ties-to-even rescaling into `dst` (verified against `dst` bounds).
    Rescale {
        /// Source node index.
        src: u32,
        /// Target Q-format.
        dst: FixedSpec,
    },
}

/// Verified non-overflowing summary for a `Fixed(m, n)` / `UFixed(m, n)` expression DAG.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedCheckSummary {
    /// Declared target fixed-point specification.
    pub target: FixedSpec,
    /// Minimum integer bits `m_req` required to represent the output without overflow.
    pub required_int_bits: u16,
    /// Peak intermediate accumulator width `m + n` (accounting for widening multiplies).
    pub peak_accum_bits: u16,
    /// Minimal integer storage container for the peak intermediate accumulator.
    pub accumulator_storage: FixedStorage,
    /// Exact derived output lower bound.
    pub out_lo: Rat,
    /// Exact derived output upper bound.
    pub out_hi: Rat,
}

/// Converts a finite `zed-domains` [`Interval`] into exact rational bounds `[lo, hi]`.
#[must_use]
pub fn int_interval_to_fixed_bounds(iv: &Interval) -> Option<(Rat, Rat)> {
    match (iv.lo(), iv.hi()) {
        (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) if lo <= hi => {
            Some((Rat::from_int(lo.clone()), Rat::from_int(hi.clone())))
        }
        _ => None,
    }
}

/// Converts a finite non-NaN `zed-types` [`FloatDomain`] into exact rational bounds `[lo, hi]`.
#[must_use]
pub fn float_domain_to_fixed_bounds(fd: FloatDomain) -> Option<(Rat, Rat)> {
    match fd {
        FloatDomain::F16(iv) => float_iv_to_bounds(iv),
        FloatDomain::Bf16(iv) => float_iv_to_bounds(iv),
        FloatDomain::F32(iv) => float_iv_to_bounds(iv),
        FloatDomain::F64(iv) => float_iv_to_bounds(iv),
    }
}

/// Derives the minimum integer bit count `m` needed so `Fixed(m, frac_bits)` (or `UFixed`)
/// contains every value in `[lo, hi]` with zero overflow (`None` if exceeds 128 total bits
/// or negative value in unsigned `UFixed`).
#[must_use]
pub fn derive_required_int_bits(lo: &Rat, hi: &Rat, frac_bits: u16, signed: bool) -> Option<u16> {
    if lo > hi
        || (!signed && lo.is_negative())
        || frac_bits > MAX_FIXED_TOTAL_BITS
        || (signed && frac_bits == MAX_FIXED_TOTAL_BITS)
    {
        return None;
    }
    let scale = Rat::from_int(Int::pow2(frac_bits));
    let ql = lo.mul(&scale).floor();
    let qh = hi.mul(&scale).ceil();
    let start = u16::from(signed);
    for m in start..=MAX_FIXED_TOTAL_BITS {
        let tot = u32::from(m) + u32::from(frac_bits);
        if tot == 0 || tot > u32::from(MAX_FIXED_TOTAL_BITS) {
            continue;
        }
        let Ok(spec) = FixedSpec::new(m, frac_bits, signed) else {
            continue;
        };
        if spec.contains_raw(&ql) && spec.contains_raw(&qh) {
            return Some(m);
        }
    }
    None
}

/// Verifies in strictly `O(V + E)` that `nodes` (whose output is the final node) cannot
/// overflow `target` or any intermediate `Rescale`, emitting `E_FIXED_OVERFLOW` with a
/// polarity-verified corner witness on failure and `E_QUANT_INVALID_SPEC` on invalid indices.
pub fn check_fixed_overflow(
    nodes: &[FixedExpr],
    target: FixedSpec,
    span: Span,
) -> Result<FixedCheckSummary, Box<DiagDoc>> {
    if nodes.is_empty() {
        return Ok(FixedCheckSummary {
            target,
            required_int_bits: target.int_bits,
            peak_accum_bits: target.total_bits(),
            accumulator_storage: target.storage(),
            out_lo: Rat::zero(),
            out_hi: Rat::zero(),
        });
    }
    let mut bounds: Vec<(Rat, Rat)> = Vec::with_capacity(nodes.len());
    let mut fracs: Vec<u16> = Vec::with_capacity(nodes.len());
    let mut peak_accum = target.total_bits();

    for node in nodes {
        let (lo, hi, frac, node_bits) =
            eval_fixed_node(nodes, node, &bounds, &fracs, target, span)?;
        peak_accum = peak_accum.max(node_bits);
        bounds.push((lo, hi));
        fracs.push(frac);
    }

    let last_idx = nodes.len() - 1;
    let (out_lo, out_hi) = bounds[last_idx].clone();
    if peak_accum > MAX_FIXED_TOTAL_BITS {
        let want_max = out_hi.abs() >= out_lo.abs();
        let witness = build_corner_witness(nodes, &bounds, last_idx, want_max);
        return Err(Box::new(diag_fixed_overflow(
            span,
            target,
            peak_accum.saturating_sub(target.frac_bits),
            &out_lo,
            &out_hi,
            &witness,
        )));
    }
    if !(target.contains_rat(&out_lo) && target.contains_rat(&out_hi)) {
        let req_m = derive_required_int_bits(&out_lo, &out_hi, target.frac_bits, target.signed)
            .unwrap_or(MAX_FIXED_TOTAL_BITS);
        let want_max = out_hi > target.max_rat();
        let witness = build_corner_witness(nodes, &bounds, last_idx, want_max);
        return Err(Box::new(diag_fixed_overflow(
            span, target, req_m, &out_lo, &out_hi, &witness,
        )));
    }

    let req_m = derive_required_int_bits(&out_lo, &out_hi, target.frac_bits, target.signed)
        .unwrap_or(target.int_bits);
    let accum_spec = FixedSpec::new(
        peak_accum
            .saturating_sub(target.frac_bits)
            .max(u16::from(target.signed)),
        target
            .frac_bits
            .min(peak_accum.saturating_sub(u16::from(target.signed))),
        target.signed,
    )
    .unwrap_or(target);
    Ok(FixedCheckSummary {
        target,
        required_int_bits: req_m,
        peak_accum_bits: peak_accum,
        accumulator_storage: accum_spec.storage(),
        out_lo,
        out_hi,
    })
}

fn child_of<'a>(
    idx: u32,
    bounds: &'a [(Rat, Rat)],
    fracs: &[u16],
    span: Span,
) -> Result<(&'a (Rat, Rat), u16), Box<DiagDoc>> {
    let i = idx as usize;
    if i < bounds.len() {
        Ok((&bounds[i], fracs[i]))
    } else {
        Err(Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            format!(
                "invalid `FixedExpr` child index {idx} (must reference an earlier node < {})",
                bounds.len()
            ),
        )))
    }
}

fn eval_fixed_node(
    nodes: &[FixedExpr],
    node: &FixedExpr,
    bounds: &[(Rat, Rat)],
    fracs: &[u16],
    target: FixedSpec,
    span: Span,
) -> Result<(Rat, Rat, u16, u16), Box<DiagDoc>> {
    match node {
        FixedExpr::Input { lo, hi, spec, .. } => {
            if lo > hi {
                return Err(Box::new(DiagDoc::error(
                    E_QUANT_INVALID_SPEC,
                    span,
                    format!("inverted `FixedExpr::Input` bounds [{lo}, {hi}]"),
                )));
            }
            let f = spec.map_or(target.frac_bits, |s| s.frac_bits);
            let bits = spec.map_or_else(
                || node_total_bits(lo, hi, f, target.signed || lo.is_negative()),
                FixedSpec::total_bits,
            );
            Ok((lo.clone(), hi.clone(), f, bits))
        }
        FixedExpr::Const(v) => {
            let bits = node_total_bits(v, v, target.frac_bits, target.signed || v.is_negative());
            Ok((v.clone(), v.clone(), target.frac_bits, bits))
        }
        FixedExpr::Neg(a) => {
            let ((al, ah), f) = child_of(*a, bounds, fracs, span)?;
            let (lo, hi) = (ah.neg(), al.neg());
            let bits = node_total_bits(&lo, &hi, f, true);
            Ok((lo, hi, f, bits))
        }
        FixedExpr::Abs(a) => {
            let (ab, f) = child_of(*a, bounds, fracs, span)?;
            Ok(eval_fixed_abs(ab, f, target))
        }
        FixedExpr::Add(a, b) => {
            let ((al, ah), fa) = child_of(*a, bounds, fracs, span)?;
            let ((bl, bh), fb) = child_of(*b, bounds, fracs, span)?;
            let f = fa.max(fb);
            let (lo, hi) = (al.add(bl), ah.add(bh));
            let bits = node_total_bits(&lo, &hi, f, target.signed || lo.is_negative());
            Ok((lo, hi, f, bits))
        }
        FixedExpr::Sub(a, b) => {
            let ((al, ah), fa) = child_of(*a, bounds, fracs, span)?;
            let ((bl, bh), fb) = child_of(*b, bounds, fracs, span)?;
            let f = fa.max(fb);
            let (lo, hi) = (al.sub(bh), ah.sub(bl));
            let bits = node_total_bits(&lo, &hi, f, target.signed || lo.is_negative());
            Ok((lo, hi, f, bits))
        }
        FixedExpr::Mul(a, b) => {
            let (ab, fa) = child_of(*a, bounds, fracs, span)?;
            let (bb, fb) = child_of(*b, bounds, fracs, span)?;
            Ok(eval_fixed_mul(ab, bb, fa.saturating_add(fb), target))
        }
        FixedExpr::Min(a, b) | FixedExpr::Max(a, b) => {
            let (ab, fa) = child_of(*a, bounds, fracs, span)?;
            let (bb, fb) = child_of(*b, bounds, fracs, span)?;
            let is_max = matches!(node, FixedExpr::Max(_, _));
            Ok(eval_fixed_minmax(ab, bb, fa.max(fb), is_max, target))
        }
        FixedExpr::Join(a, b) => {
            let ((al, ah), fa) = child_of(*a, bounds, fracs, span)?;
            let ((bl, bh), fb) = child_of(*b, bounds, fracs, span)?;
            let f = fa.max(fb);
            let lo = if al <= bl { al.clone() } else { bl.clone() };
            let hi = if ah >= bh { ah.clone() } else { bh.clone() };
            let bits = node_total_bits(&lo, &hi, f, target.signed || lo.is_negative());
            Ok((lo, hi, f, bits))
        }
        FixedExpr::Rescale { src, dst } => {
            eval_fixed_rescale(nodes, bounds, fracs, *src, *dst, span)
        }
    }
}

fn eval_fixed_rescale(
    nodes: &[FixedExpr],
    bounds: &[(Rat, Rat)],
    fracs: &[u16],
    src: u32,
    dst: FixedSpec,
    span: Span,
) -> Result<(Rat, Rat, u16, u16), Box<DiagDoc>> {
    let ((sl, sh), _) = child_of(src, bounds, fracs, span)?;
    let pow2 = Int::pow2(dst.frac_bits);
    let scale = Rat::from_int(pow2.clone());
    let rl_raw = round_rat_ties_to_even(&sl.mul(&scale));
    let rh_raw = round_rat_ties_to_even(&sh.mul(&scale));
    let rl_rat = Rat::new(rl_raw.clone(), pow2.clone()).unwrap_or_default();
    let rh_rat = Rat::new(rh_raw.clone(), pow2).unwrap_or_default();
    if !dst.contains_raw(&rl_raw) || !dst.contains_raw(&rh_raw) {
        let req_m = derive_required_int_bits(&rl_rat, &rh_rat, dst.frac_bits, dst.signed)
            .unwrap_or(MAX_FIXED_TOTAL_BITS);
        let want_max = rh_raw > dst.max_raw();
        let witness = build_corner_witness(nodes, bounds, src as usize, want_max);
        return Err(Box::new(diag_fixed_overflow(
            span, dst, req_m, &rl_rat, &rh_rat, &witness,
        )));
    }
    Ok((rl_rat, rh_rat, dst.frac_bits, dst.total_bits()))
}

fn round_rat_ties_to_even(r: &Rat) -> Int {
    let q = r.floor();
    let rem = r.sub(&Rat::from_int(q.clone()));
    let half = Rat::new(Int::one(), Int::from(2)).unwrap_or_default();
    if rem > half || (rem == half && q.is_odd()) {
        q.add(&Int::one())
    } else {
        q
    }
}

fn eval_fixed_abs((al, ah): &(Rat, Rat), f: u16, target: FixedSpec) -> (Rat, Rat, u16, u16) {
    let (lo, hi) = if !al.is_negative() {
        (al.clone(), ah.clone())
    } else if !ah.is_positive() {
        (ah.neg(), al.neg())
    } else {
        let m = if al.abs() >= ah.abs() {
            al.abs()
        } else {
            ah.abs()
        };
        (Rat::zero(), m)
    };
    let bits = node_total_bits(&lo, &hi, f, target.signed);
    (lo, hi, f, bits)
}

fn eval_fixed_mul(
    (al, ah): &(Rat, Rat),
    (bl, bh): &(Rat, Rat),
    f: u16,
    target: FixedSpec,
) -> (Rat, Rat, u16, u16) {
    let ps = [al.mul(bl), al.mul(bh), ah.mul(bl), ah.mul(bh)];
    let (mut lo, mut hi) = (ps[0].clone(), ps[0].clone());
    for p in &ps[1..] {
        if *p < lo {
            lo = p.clone();
        }
        if *p > hi {
            hi = p.clone();
        }
    }
    let bits = node_total_bits(&lo, &hi, f, target.signed || lo.is_negative());
    (lo, hi, f, bits)
}

fn eval_fixed_minmax(
    (al, ah): &(Rat, Rat),
    (bl, bh): &(Rat, Rat),
    f: u16,
    is_max: bool,
    target: FixedSpec,
) -> (Rat, Rat, u16, u16) {
    let (lo, hi) = if is_max {
        (
            if al >= bl { al.clone() } else { bl.clone() },
            if ah >= bh { ah.clone() } else { bh.clone() },
        )
    } else {
        (
            if al <= bl { al.clone() } else { bl.clone() },
            if ah <= bh { ah.clone() } else { bh.clone() },
        )
    };
    let bits = node_total_bits(&lo, &hi, f, target.signed || lo.is_negative());
    (lo, hi, f, bits)
}

fn node_total_bits(lo: &Rat, hi: &Rat, frac: u16, signed: bool) -> u16 {
    derive_required_int_bits(lo, hi, frac, signed)
        .map_or(MAX_FIXED_TOTAL_BITS + 1, |m| m.saturating_add(frac))
}

fn float_iv_to_bounds<F: CanonFloat>(iv: FloatInterval<F>) -> Option<(Rat, Rat)> {
    let (lo_f, hi_f) = iv.bounds()?;
    if iv.may_nan() || lo_f.is_infinite() || hi_f.is_infinite() {
        return None;
    }
    let lo = Rat::from_f64(lo_f.to_f64()).ok()?;
    let hi = Rat::from_f64(hi_f.to_f64()).ok()?;
    (lo <= hi).then_some((lo, hi))
}
