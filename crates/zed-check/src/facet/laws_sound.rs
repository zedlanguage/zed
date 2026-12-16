//! Concretization soundness verifiers (`topSound`, `transferSound1/2`,
//! `projectSound1/2`, `meetSound`, `sharesSound`) for `#evidence` facets
//! (`design/04-04 §2.2`).

#![forbid(unsafe_code)]

use std::fmt::Display;

use zed_types::{FacetOpBinary, FacetOpUnary};

use super::laws::{FacetLawKind, FiniteFacetSpec, HoldsFn, LawCounterexample};

pub(super) fn check_top_sound<V: Display>(
    spec: &FiniteFacetSpec<V>,
    holds: &HoldsFn<V>,
) -> Result<(), LawCounterexample> {
    let top = spec.def.lattice.top();
    for x in &spec.values {
        if !holds(top, x) {
            return Err(LawCounterexample {
                law: FacetLawKind::TopSound,
                op: None,
                elements: vec![top],
                values: vec![x.to_string()],
                detail: format!("holds(top={top}, {x}) is false"),
            });
        }
    }
    Ok(())
}

pub(super) fn check_holds_mono<V: Display>(
    spec: &FiniteFacetSpec<V>,
    holds: &HoldsFn<V>,
) -> Result<(), LawCounterexample> {
    let lat = &spec.def.lattice;
    let n = lat.len() as u16;
    for a in 0..n {
        for b in 0..n {
            if !lat.le(a, b) {
                continue;
            }
            for x in &spec.values {
                if holds(a, x) && !holds(b, x) {
                    return Err(LawCounterexample {
                        law: FacetLawKind::HoldsMono,
                        op: None,
                        elements: vec![a, b],
                        values: vec![x.to_string()],
                        detail: format!("le({a}, {b}) and holds({a}, {x}) but !holds({b}, {x})"),
                    });
                }
            }
        }
    }
    Ok(())
}

pub(super) fn check_transfer_sound<V: Display>(
    spec: &FiniteFacetSpec<V>,
    holds: &HoldsFn<V>,
) -> Result<(), LawCounterexample> {
    let n = spec.def.lattice.len() as u16;
    for op in FacetOpUnary::ALL {
        for a in 0..n {
            let out = (spec.transfer_unary)(op, a);
            for x in &spec.values {
                if holds(a, x) {
                    let rx = (spec.eval_unary)(op, x);
                    if !holds(out, &rx) {
                        return Err(LawCounterexample {
                            law: FacetLawKind::TransferSound1,
                            op: Some(op.as_str()),
                            elements: vec![a, out],
                            values: vec![x.to_string(), rx.to_string()],
                            detail: format!("holds({a}, {x}) but !holds({out}, {rx})"),
                        });
                    }
                }
            }
        }
    }
    check_transfer_sound2(spec, holds, n)
}

fn check_transfer_sound2<V: Display>(
    spec: &FiniteFacetSpec<V>,
    holds: &HoldsFn<V>,
    n: u16,
) -> Result<(), LawCounterexample> {
    for op in FacetOpBinary::ALL {
        for a in 0..n {
            for b in 0..n {
                let out = (spec.transfer_binary)(op, a, b);
                for x in &spec.values {
                    if !holds(a, x) {
                        continue;
                    }
                    for y in &spec.values {
                        if !holds(b, y) {
                            continue;
                        }
                        let rxy = (spec.eval_binary)(op, x, y);
                        if !holds(out, &rxy) {
                            return Err(LawCounterexample {
                                law: FacetLawKind::TransferSound2,
                                op: Some(op.as_str()),
                                elements: vec![a, b, out],
                                values: vec![x.to_string(), y.to_string(), rxy.to_string()],
                                detail: format!(
                                    "holds({a}, {x}) && holds({b}, {y}) but !holds({out}, {rxy})"
                                ),
                            });
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

pub(super) fn check_project_sound<V: Display>(
    spec: &FiniteFacetSpec<V>,
    holds: &HoldsFn<V>,
) -> Result<(), LawCounterexample> {
    let n = spec.def.lattice.len() as u16;
    for op in FacetOpUnary::ALL {
        for a in 0..n {
            for r in 0..n {
                let p0 = spec.eval_project1(op, a, r, 0);
                let p1 = spec.eval_project1(op, a, r, 1);
                for x in &spec.values {
                    if !holds(a, x) {
                        continue;
                    }
                    let rx = (spec.eval_unary)(op, x);
                    if holds(r, &rx) && (!holds(p0, x) || !holds(p1, &rx)) {
                        return Err(LawCounterexample {
                            law: FacetLawKind::ProjectSound1,
                            op: Some(op.as_str()),
                            elements: vec![a, r, p0, p1],
                            values: vec![x.to_string(), rx.to_string()],
                            detail: format!("project1 unsound at ({a}, {r}, x={x})"),
                        });
                    }
                }
            }
        }
    }
    check_project_sound2(spec, holds, n)
}

fn check_project_sound2<V: Display>(
    spec: &FiniteFacetSpec<V>,
    holds: &HoldsFn<V>,
    n: u16,
) -> Result<(), LawCounterexample> {
    for op in FacetOpBinary::ALL {
        for a in 0..n {
            for b in 0..n {
                for r in 0..n {
                    let p0 = spec.eval_project2(op, a, b, r, 0);
                    let p1 = spec.eval_project2(op, a, b, r, 1);
                    let p2 = spec.eval_project2(op, a, b, r, 2);
                    for x in &spec.values {
                        if !holds(a, x) {
                            continue;
                        }
                        for y in &spec.values {
                            if !holds(b, y) {
                                continue;
                            }
                            let rxy = (spec.eval_binary)(op, x, y);
                            if holds(r, &rxy)
                                && (!holds(p0, x) || !holds(p1, y) || !holds(p2, &rxy))
                            {
                                return Err(LawCounterexample {
                                    law: FacetLawKind::ProjectSound2,
                                    op: Some(op.as_str()),
                                    elements: vec![a, b, r, p0, p1, p2],
                                    values: vec![x.to_string(), y.to_string(), rxy.to_string()],
                                    detail: format!(
                                        "project2 unsound at ({a}, {b}, {r}, {x}, {y})"
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

pub(super) fn check_meet_and_shares_sound<V: PartialEq + Display>(
    spec: &FiniteFacetSpec<V>,
    holds: &HoldsFn<V>,
) -> Result<(), LawCounterexample> {
    let lat = &spec.def.lattice;
    let n = lat.len() as u16;
    if lat.has_meet() {
        for a in 0..n {
            for b in 0..n {
                let m = lat.meet(a, b).flatten();
                for x in &spec.values {
                    if holds(a, x) && holds(b, x) && !m.is_some_and(|c| holds(c, x)) {
                        return Err(LawCounterexample {
                            law: FacetLawKind::MeetSound,
                            op: None,
                            elements: vec![a, b],
                            values: vec![x.to_string()],
                            detail: format!(
                                "holds({a}, {x}) && holds({b}, {x}) but meet({a}, {b})={m:?} fails"
                            ),
                        });
                    }
                }
            }
        }
    }
    if let Some(ref shares) = spec.shares {
        for e in 0..n {
            if let Some(c) = shares(e) {
                for x in &spec.values {
                    if holds(e, x) && *x != c {
                        return Err(LawCounterexample {
                            law: FacetLawKind::SharesSound,
                            op: None,
                            elements: vec![e],
                            values: vec![x.to_string(), c.to_string()],
                            detail: format!("shares({e})={c} but holds({e}, {x}) with {x} != {c}"),
                        });
                    }
                }
            }
        }
    }
    Ok(())
}
