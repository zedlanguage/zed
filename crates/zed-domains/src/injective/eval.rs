//! Concrete witness value sampling, key-expression evaluation, opaque-invariance
//! checks, and collision counterexample self-verification.

use zed_num::{DEFAULT_POW_MAX_BITS, Int, Rat};

use crate::bound::Bound;
use crate::injective::{
    CatalogEntry, CheckMode, CollisionCounterexample, InjectivityOutcome, InjectivityRefusal,
    KeyDomain, KeyExpr, WitnessVal,
};
use crate::product::IntDomain;

/// Picks one canonical witness value from every coordinate domain.
pub(crate) fn default_witness_vec(domains: &[KeyDomain]) -> Vec<WitnessVal> {
    domains.iter().map(pick_default_val).collect()
}

/// Picks one canonical element from a single non-empty [`KeyDomain`].
pub(crate) fn pick_default_val(dom: &KeyDomain) -> WitnessVal {
    match dom {
        KeyDomain::Int(id) => WitnessVal::Int(pick_int_in_domain(id)),
        KeyDomain::Rat { singleton } => {
            WitnessVal::Rat(singleton.clone().unwrap_or_else(Rat::zero))
        }
        KeyDomain::Finite(_) | KeyDomain::Unbounded => WitnessVal::OpaqueIdx(0),
        KeyDomain::Tuple(elems) => WitnessVal::Tuple(elems.iter().map(pick_default_val).collect()),
    }
}

/// Picks one canonical integer belonging to reduced non-empty [`IntDomain`] `id`.
pub(crate) fn pick_int_in_domain(id: &IntDomain) -> Int {
    if let Some(set) = id.finite_set()
        && let Some(min) = set.min()
    {
        return min.clone();
    }
    let iv = id.interval();
    match (iv.lo(), iv.hi()) {
        (Some(Bound::Finite(lo)), _) => lo.clone(),
        (_, Some(Bound::Finite(hi))) => hi.clone(),
        _ => id.congruence().residue.clone(),
    }
}

/// Picks two integers `(a, b)` in `dom` satisfying `b - a == diff` (`diff != 0`).
pub(crate) fn pick_two_ints_with_diff(dom: &KeyDomain, diff: &Int) -> Option<(Int, Int)> {
    let KeyDomain::Int(id) = dom else {
        return None;
    };
    if let Some(set) = id.finite_set() {
        for x in set.iter() {
            let y = x.add(diff);
            if set.contains(&y) {
                return Some((x.clone(), y));
            }
        }
        return None;
    }
    let base = pick_int_in_domain(id);
    let cand_b = base.add(diff);
    if id.contains(&cand_b) {
        return Some((base, cand_b));
    }
    let cand_a = base.sub(diff);
    id.contains(&cand_a).then_some((cand_a, base))
}

/// Picks two distinct witness values from `dom`.
pub(crate) fn pick_two_distinct_vals(dom: &KeyDomain) -> Option<(WitnessVal, WitnessVal)> {
    match dom {
        KeyDomain::Int(id) => {
            if let Some(set) = id.finite_set() {
                let mut it = set.iter();
                if let (Some(a), Some(b)) = (it.next(), it.next()) {
                    return Some((WitnessVal::Int(a.clone()), WitnessVal::Int(b.clone())));
                }
                return None;
            }
            let (a, b) = pick_two_ints_with_diff(dom, &id.congruence().modulus)?;
            Some((WitnessVal::Int(a), WitnessVal::Int(b)))
        }
        KeyDomain::Rat { singleton: None } => {
            Some((WitnessVal::Rat(Rat::zero()), WitnessVal::Rat(Rat::one())))
        }
        KeyDomain::Rat { singleton: Some(_) } => None,
        KeyDomain::Finite(n) if *n >= 2 => {
            Some((WitnessVal::OpaqueIdx(0), WitnessVal::OpaqueIdx(1)))
        }
        KeyDomain::Finite(_) => None,
        KeyDomain::Unbounded => Some((WitnessVal::OpaqueIdx(0), WitnessVal::OpaqueIdx(1))),
        KeyDomain::Tuple(elems) => pick_two_distinct_tuple_vals(elems),
    }
}

fn pick_two_distinct_tuple_vals(elems: &[KeyDomain]) -> Option<(WitnessVal, WitnessVal)> {
    let mut v1 = Vec::with_capacity(elems.len());
    let mut v2 = Vec::with_capacity(elems.len());
    let mut varied = false;
    for e in elems {
        if !varied && let Some((a, b)) = pick_two_distinct_vals(e) {
            v1.push(a);
            v2.push(b);
            varied = true;
        } else {
            let d = pick_default_val(e);
            v1.push(d.clone());
            v2.push(d);
        }
    }
    varied.then_some((WitnessVal::Tuple(v1), WitnessVal::Tuple(v2)))
}

/// Collapses a 1-element coordinate vector into a scalar [`WitnessVal`] or wraps `>= 2` as a tuple.
pub(crate) fn build_tuple_witness_val(mut vals: Vec<WitnessVal>) -> WitnessVal {
    if vals.len() == 1 {
        vals.pop().unwrap_or(WitnessVal::OpaqueVal)
    } else {
        WitnessVal::Tuple(vals)
    }
}

/// Evaluates a pure algebraic [`KeyExpr`] at concrete coordinate values for
/// self-verifying every emitted [`CollisionCounterexample`].
pub(crate) fn eval_key_expr(expr: &KeyExpr, coords: &[WitnessVal]) -> Option<WitnessVal> {
    match expr {
        KeyExpr::Coord(c) => coords.get(*c as usize).cloned(),
        KeyExpr::ConstInt(n) => Some(WitnessVal::Int(n.clone())),
        KeyExpr::ConstRat(r) => Some(WitnessVal::Rat(r.clone())),
        KeyExpr::ConstTag(t) => Some(WitnessVal::Tag {
            tag_id: *t,
            payload: Box::new(WitnessVal::Tuple(Vec::new())),
        }),
        KeyExpr::Tag { tag_id, inner } => Some(WitnessVal::Tag {
            tag_id: *tag_id,
            payload: Box::new(eval_key_expr(inner, coords)?),
        }),
        KeyExpr::Tuple(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(eval_key_expr(e, coords)?);
            }
            Some(WitnessVal::Tuple(out))
        }
        KeyExpr::IntLinear { terms, offset } => eval_int_linear(terms, offset, coords),
        KeyExpr::RatLinear { terms, offset } => eval_rat_linear(terms, offset, coords),
        KeyExpr::IntPow { coord, exp } => {
            let v = coord_int(coords, *coord)?;
            let res = v
                .pow_checked(&Int::from(u64::from(*exp)), DEFAULT_POW_MAX_BITS)
                .ok()?;
            Some(WitnessVal::Int(res))
        }
        KeyExpr::Mod { inner, modulus } => {
            let v = eval_int(inner, coords)?;
            Some(WitnessVal::Int(v.rem_positive(modulus).ok()?))
        }
        KeyExpr::Div { inner, divisor } => {
            let v = eval_int(inner, coords)?;
            Some(WitnessVal::Int(v.div_euclid(divisor).ok()?))
        }
        KeyExpr::Piecewise { coord, branches } => {
            let v = coord_int(coords, *coord)?;
            let br = branches.iter().find(|b| b.domain.contains(v))?;
            eval_key_expr(&br.expr, coords)
        }
        KeyExpr::BitSwizzle {
            coord,
            width_bits,
            basis_masks,
            outer_affine,
        } => {
            let v = coord_int(coords, *coord)?;
            let out = super::bit_swizzle_check::eval_bit_swizzle_int(
                v,
                *width_bits,
                basis_masks,
                outer_affine.as_ref(),
            )?;
            Some(WitnessVal::Int(out))
        }
        KeyExpr::VerifiedCall { .. } | KeyExpr::UniqueField { .. } | KeyExpr::Opaque { .. } => {
            Some(WitnessVal::OpaqueVal)
        }
    }
}

fn coord_int(coords: &[WitnessVal], coord: u32) -> Option<&Int> {
    match coords.get(coord as usize) {
        Some(WitnessVal::Int(v)) => Some(v),
        _ => None,
    }
}

fn eval_int(expr: &KeyExpr, coords: &[WitnessVal]) -> Option<Int> {
    match eval_key_expr(expr, coords) {
        Some(WitnessVal::Int(v)) => Some(v),
        _ => None,
    }
}

fn eval_int_linear(
    terms: &[(u32, Int)],
    offset: &Int,
    coords: &[WitnessVal],
) -> Option<WitnessVal> {
    let mut acc = offset.clone();
    for (c, coeff) in terms {
        let v = coord_int(coords, *c)?;
        acc = acc.add(&coeff.mul(v));
    }
    Some(WitnessVal::Int(acc))
}

fn eval_rat_linear(
    terms: &[(u32, Rat)],
    offset: &Rat,
    coords: &[WitnessVal],
) -> Option<WitnessVal> {
    let mut acc = offset.clone();
    for (c, coeff) in terms {
        let r = match coords.get(*c as usize) {
            Some(WitnessVal::Rat(v)) => v.clone(),
            Some(WitnessVal::Int(v)) => Rat::from_int(v.clone()),
            _ => return None,
        };
        acc = acc.add(&coeff.mul(&r));
    }
    Some(WitnessVal::Rat(acc))
}

/// Checks whether every opaque/call/field subexpression in `expr` depends only
/// on coordinates where `k1` and `k2` agree.
pub(crate) fn opaque_is_invariant(expr: &KeyExpr, k1: &[WitnessVal], k2: &[WitnessVal]) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            KeyExpr::Opaque {
                depends_on_value,
                depends_on_coords,
            } => {
                if *depends_on_value
                    || depends_on_coords
                        .iter()
                        .any(|&c| k1.get(c as usize) != k2.get(c as usize))
                {
                    return false;
                }
            }
            KeyExpr::UniqueField { receiver_coord, .. } => {
                if k1.get(*receiver_coord as usize) != k2.get(*receiver_coord as usize) {
                    return false;
                }
            }
            KeyExpr::VerifiedCall { args, .. } => {
                for a in args {
                    match (eval_key_expr(a, k1), eval_key_expr(a, k2)) {
                        (Some(v1), Some(v2)) if v1 == v2 => {}
                        _ => return false,
                    }
                    stack.push(a);
                }
            }
            KeyExpr::Tuple(args) => {
                for a in args {
                    stack.push(a);
                }
            }
            KeyExpr::Tag { inner, .. }
            | KeyExpr::Mod { inner, .. }
            | KeyExpr::Div { inner, .. } => stack.push(inner),
            KeyExpr::Piecewise { branches, .. } => {
                for b in branches {
                    stack.push(&b.expr);
                }
            }
            KeyExpr::Coord(_)
            | KeyExpr::ConstInt(_)
            | KeyExpr::ConstRat(_)
            | KeyExpr::ConstTag(_)
            | KeyExpr::IntLinear { .. }
            | KeyExpr::RatLinear { .. }
            | KeyExpr::IntPow { .. }
            | KeyExpr::BitSwizzle { .. } => {}
        }
    }
    true
}

/// Self-verifies `k1 != k2`, opaque invariance, and `eval(k1) == eval(k2)`.
pub(crate) fn verify_collision_pair(
    expr: &KeyExpr,
    k1_vals: Vec<WitnessVal>,
    k2_vals: Vec<WitnessVal>,
    nearest_entry: CatalogEntry,
    reason: &str,
) -> Option<CollisionCounterexample> {
    if k1_vals == k2_vals || !opaque_is_invariant(expr, &k1_vals, &k2_vals) {
        return None;
    }
    let out1 = eval_key_expr(expr, &k1_vals)?;
    let out2 = eval_key_expr(expr, &k2_vals)?;
    if out1 != out2 {
        return None;
    }
    Some(CollisionCounterexample {
        first_key: build_tuple_witness_val(k1_vals),
        second_key: build_tuple_witness_val(k2_vals),
        shared_output: out1,
        nearest_entry,
        reason: reason.to_string(),
    })
}

/// Builds a concrete collision for a constant expression by varying only a
/// coordinate owned by `active` (never perturbing sibling coordinates).
pub(crate) fn constant_collision(
    expr: &KeyExpr,
    domains: &[KeyDomain],
    active: &[u32],
    nearest_entry: CatalogEntry,
    reason: &str,
    mode: CheckMode,
) -> InjectivityOutcome {
    if mode.wants_collision() {
        for &coord in active {
            let idx = coord as usize;
            if let Some(dom) = domains.get(idx)
                && let Some((v1, v2)) = pick_two_distinct_vals(dom)
            {
                let mut k1 = default_witness_vec(domains);
                let mut k2 = k1.clone();
                k1[idx] = v1;
                k2[idx] = v2;
                if let Some(col) = verify_collision_pair(expr, k1, k2, nearest_entry, reason) {
                    return InjectivityOutcome::Collision(col);
                }
            }
        }
    }
    InjectivityOutcome::Refused(InjectivityRefusal {
        nearest_entry,
        domain_refusal: None,
        reason: reason.to_string(),
        repair_hint: "widen with `.group(...)`, reduce with `><`, or preserve the source key",
    })
}

/// Builds a concrete witness when active coordinate `dropped` is ignored by `expr`.
pub(crate) fn dropped_coord_collision(
    expr: &KeyExpr,
    dropped: u32,
    domains: &[KeyDomain],
    nearest_entry: CatalogEntry,
) -> Option<CollisionCounterexample> {
    let (v1, v2) = pick_two_distinct_vals(&domains[dropped as usize])?;
    let mut k1 = default_witness_vec(domains);
    let mut k2 = k1.clone();
    k1[dropped as usize] = v1;
    k2[dropped as usize] = v2;
    verify_collision_pair(
        expr,
        k1,
        k2,
        nearest_entry,
        &format!(
            "output key map drops source coordinate {dropped}, causing distinct keys to collide"
        ),
    )
}
