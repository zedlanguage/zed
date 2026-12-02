//! Pure algebraic folding helpers for [`super::extract`]: linear/rational
//! combination, negation, exponentiation, modulo/division, and opaque coordinate
//! dependency propagation.

use std::collections::BTreeMap;

use zed_domains::KeyExpr;
use zed_num::{Int, Rat};
use zed_syntax::ast::BinOp;

/// Empty opaque placeholder (no value or coordinate dependence).
pub(crate) fn opaque_empty() -> KeyExpr {
    KeyExpr::Opaque {
        depends_on_value: false,
        depends_on_coords: Vec::new(),
    }
}

/// Negates an extracted [`KeyExpr`], preserving exact integer/rational linearity.
pub(crate) fn negate_key_expr(expr: KeyExpr) -> KeyExpr {
    match expr {
        KeyExpr::ConstInt(n) => KeyExpr::ConstInt(n.neg()),
        KeyExpr::ConstRat(r) => KeyExpr::ConstRat(r.neg()),
        KeyExpr::Coord(c) => KeyExpr::IntLinear {
            terms: vec![(c, Int::one().neg())],
            offset: Int::zero(),
        },
        KeyExpr::IntLinear { terms, offset } => KeyExpr::IntLinear {
            terms: terms.into_iter().map(|(c, v)| (c, v.neg())).collect(),
            offset: offset.neg(),
        },
        KeyExpr::RatLinear { terms, offset } => KeyExpr::RatLinear {
            terms: terms.into_iter().map(|(c, v)| (c, v.neg())).collect(),
            offset: offset.neg(),
        },
        other => merge_opaque(&[other], false),
    }
}

/// Combines two extracted [`KeyExpr`] operands under binary operator `op`.
pub(crate) fn combine_binary(op: BinOp, lhs: KeyExpr, rhs: KeyExpr) -> KeyExpr {
    match op {
        BinOp::Add => combine_add_sub(lhs, rhs, false),
        BinOp::Sub => combine_add_sub(lhs, rhs, true),
        BinOp::Mul => combine_mul(lhs, rhs),
        BinOp::IntDiv => match rhs {
            KeyExpr::ConstInt(d) if d.is_positive() => KeyExpr::Div {
                inner: Box::new(lhs),
                divisor: d,
            },
            other => merge_opaque(&[lhs, other], false),
        },
        BinOp::Mod => match rhs {
            KeyExpr::ConstInt(m) if m.is_positive() => KeyExpr::Mod {
                inner: Box::new(lhs),
                modulus: m,
            },
            other => merge_opaque(&[lhs, other], false),
        },
        BinOp::Pow => match (lhs, rhs) {
            (KeyExpr::Coord(coord), KeyExpr::ConstInt(e)) => {
                if let Some(small) = e.as_small()
                    && let Ok(exp) = u32::try_from(small)
                {
                    KeyExpr::IntPow { coord, exp }
                } else {
                    merge_opaque(&[KeyExpr::Coord(coord)], false)
                }
            }
            (l, r) => merge_opaque(&[l, r], false),
        },
        _ => merge_opaque(&[lhs, rhs], false),
    }
}

fn combine_add_sub(lhs: KeyExpr, rhs: KeyExpr, sub: bool) -> KeyExpr {
    let rhs = if sub { negate_key_expr(rhs) } else { rhs };
    if let (Some((lt, lo)), Some((rt, ro))) = (as_int_linear(&lhs), as_int_linear(&rhs)) {
        return normalize_int_linear(lt, rt, lo.add(&ro));
    }
    if let (Some((lt, lo)), Some((rt, ro))) = (as_rat_linear(&lhs), as_rat_linear(&rhs)) {
        return normalize_rat_linear(lt, rt, lo.add(&ro));
    }
    merge_opaque(&[lhs, rhs], false)
}

fn combine_mul(lhs: KeyExpr, rhs: KeyExpr) -> KeyExpr {
    if let KeyExpr::ConstInt(scale) = &lhs
        && let Some((terms, offset)) = as_int_linear(&rhs)
    {
        return scale_int_linear(terms, offset, scale);
    }
    if let KeyExpr::ConstInt(scale) = &rhs
        && let Some((terms, offset)) = as_int_linear(&lhs)
    {
        return scale_int_linear(terms, offset, scale);
    }
    if let KeyExpr::ConstRat(scale) = &lhs
        && let Some((terms, offset)) = as_rat_linear(&rhs)
    {
        return scale_rat_linear(terms, offset, scale);
    }
    if let KeyExpr::ConstRat(scale) = &rhs
        && let Some((terms, offset)) = as_rat_linear(&lhs)
    {
        return scale_rat_linear(terms, offset, scale);
    }
    merge_opaque(&[lhs, rhs], false)
}

fn as_int_linear(expr: &KeyExpr) -> Option<(Vec<(u32, Int)>, Int)> {
    match expr {
        KeyExpr::ConstInt(n) => Some((Vec::new(), n.clone())),
        KeyExpr::Coord(c) => Some((vec![(*c, Int::one())], Int::zero())),
        KeyExpr::IntLinear { terms, offset } => Some((terms.clone(), offset.clone())),
        _ => None,
    }
}

fn as_rat_linear(expr: &KeyExpr) -> Option<(Vec<(u32, Rat)>, Rat)> {
    match expr {
        KeyExpr::ConstRat(r) => Some((Vec::new(), r.clone())),
        KeyExpr::ConstInt(n) => Some((Vec::new(), Rat::from_int(n.clone()))),
        KeyExpr::Coord(c) => Some((vec![(*c, Rat::one())], Rat::zero())),
        KeyExpr::RatLinear { terms, offset } => Some((terms.clone(), offset.clone())),
        KeyExpr::IntLinear { terms, offset } => Some((
            terms
                .iter()
                .map(|(c, v)| (*c, Rat::from_int(v.clone())))
                .collect(),
            Rat::from_int(offset.clone()),
        )),
        _ => None,
    }
}

fn normalize_int_linear(lt: Vec<(u32, Int)>, rt: Vec<(u32, Int)>, offset: Int) -> KeyExpr {
    let mut map: BTreeMap<u32, Int> = BTreeMap::new();
    for (c, v) in lt.into_iter().chain(rt) {
        let entry = map.entry(c).or_insert_with(Int::zero);
        *entry = entry.add(&v);
    }
    let terms: Vec<(u32, Int)> = map.into_iter().filter(|(_, v)| !v.is_zero()).collect();
    if terms.is_empty() {
        KeyExpr::ConstInt(offset)
    } else if terms.len() == 1 && terms[0].1 == Int::one() && offset.is_zero() {
        KeyExpr::Coord(terms[0].0)
    } else {
        KeyExpr::IntLinear { terms, offset }
    }
}

fn normalize_rat_linear(lt: Vec<(u32, Rat)>, rt: Vec<(u32, Rat)>, offset: Rat) -> KeyExpr {
    let mut map: BTreeMap<u32, Rat> = BTreeMap::new();
    for (c, v) in lt.into_iter().chain(rt) {
        let entry = map.entry(c).or_insert_with(Rat::zero);
        *entry = entry.add(&v);
    }
    let terms: Vec<(u32, Rat)> = map.into_iter().filter(|(_, v)| !v.is_zero()).collect();
    if terms.is_empty() {
        KeyExpr::ConstRat(offset)
    } else {
        KeyExpr::RatLinear { terms, offset }
    }
}

fn scale_int_linear(terms: Vec<(u32, Int)>, offset: Int, scale: &Int) -> KeyExpr {
    if scale.is_zero() {
        return KeyExpr::ConstInt(Int::zero());
    }
    let scaled: Vec<(u32, Int)> = terms
        .into_iter()
        .map(|(c, v)| (c, v.mul(scale)))
        .filter(|(_, v)| !v.is_zero())
        .collect();
    let new_off = offset.mul(scale);
    if scaled.is_empty() {
        KeyExpr::ConstInt(new_off)
    } else {
        KeyExpr::IntLinear {
            terms: scaled,
            offset: new_off,
        }
    }
}

fn scale_rat_linear(terms: Vec<(u32, Rat)>, offset: Rat, scale: &Rat) -> KeyExpr {
    if scale.is_zero() {
        return KeyExpr::ConstRat(Rat::zero());
    }
    let scaled: Vec<(u32, Rat)> = terms
        .into_iter()
        .map(|(c, v)| (c, v.mul(scale)))
        .filter(|(_, v)| !v.is_zero())
        .collect();
    let new_off = offset.mul(scale);
    if scaled.is_empty() {
        KeyExpr::ConstRat(new_off)
    } else {
        KeyExpr::RatLinear {
            terms: scaled,
            offset: new_off,
        }
    }
}

/// Collapses arbitrary child [`KeyExpr`]s into a conservative [`KeyExpr::Opaque`]
/// preserving every referenced source coordinate and value-dependence flag.
pub(crate) fn merge_opaque(children: &[KeyExpr], extra_value_dep: bool) -> KeyExpr {
    let mut dep_val = extra_value_dep;
    let mut coords = Vec::new();
    let mut stack: Vec<&KeyExpr> = children.iter().collect();
    while let Some(cur) = stack.pop() {
        match cur {
            KeyExpr::Coord(c)
            | KeyExpr::IntPow { coord: c, .. }
            | KeyExpr::BitSwizzle { coord: c, .. }
            | KeyExpr::UniqueField {
                receiver_coord: c, ..
            } => coords.push(*c),
            KeyExpr::IntLinear { terms, .. } => coords.extend(terms.iter().map(|(c, _)| *c)),
            KeyExpr::RatLinear { terms, .. } => coords.extend(terms.iter().map(|(c, _)| *c)),
            KeyExpr::Tag { inner, .. }
            | KeyExpr::Mod { inner, .. }
            | KeyExpr::Div { inner, .. } => stack.push(inner),
            KeyExpr::Tuple(es) | KeyExpr::VerifiedCall { args: es, .. } => stack.extend(es.iter()),
            KeyExpr::Piecewise { coord, branches } => {
                coords.push(*coord);
                stack.extend(branches.iter().map(|b| &b.expr));
            }
            KeyExpr::Opaque {
                depends_on_value,
                depends_on_coords,
            } => {
                dep_val |= *depends_on_value;
                coords.extend(depends_on_coords.iter().copied());
            }
            KeyExpr::ConstInt(_) | KeyExpr::ConstRat(_) | KeyExpr::ConstTag(_) => {}
        }
    }
    coords.sort_unstable();
    coords.dedup();
    KeyExpr::Opaque {
        depends_on_value: dep_val,
        depends_on_coords: coords,
    }
}
