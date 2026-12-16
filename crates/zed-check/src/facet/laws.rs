//! Exhaustive finite-lattice monotonicity and soundness law verifier for
//! `Facet(E, V)` and `Reduction(E, R, V)` (`design/04-04 §2.2`).

#![forbid(unsafe_code)]

use std::fmt::Display;

use zed_diag::DiagDoc;
use zed_span::Span;
use zed_types::{
    FacetDef, FacetError, FacetKind, FacetOpBinary, FacetOpUnary, LatticeLawKind, ReductionDef,
};

use super::laws_sound::{
    check_holds_mono, check_meet_and_shares_sound, check_project_sound, check_top_sound,
    check_transfer_sound,
};
use super::{E_FACET_LAW_VIOLATION, ProofGrade};

/// Specific `Lattice`, `Facet`, or `Reduction` law verified by the facet checker (`design/04-04 §2.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FacetLawKind {
    /// Underlying `Lattice(E)` law.
    Lattice(LatticeLawKind),
    /// `le(a, c) => le(transfer(op, a), transfer(op, c))`.
    TransferMono1,
    /// `le(a, c) && le(b, d) => le(transfer(op, a, b), transfer(op, c, d))`.
    TransferMono2,
    /// `le(a, c) && le(r, s) => le(project1(op, a, r, i), project1(op, c, s, i))`.
    ProjectMono1,
    /// `le(a, c) && le(b, d) && le(r, s) => le(project2(op, a, b, r, i), project2(op, c, d, s, i))`.
    ProjectMono2,
    /// `holds(lattice.top, x)` for all `x: V`.
    TopSound,
    /// `le(a, b) && holds(a, x) => holds(b, x)` for all `a, b: E, x: V`.
    HoldsMono,
    /// `holds(a, x) => holds(transfer(op, a), evalUnary(op, x))`.
    TransferSound1,
    /// `holds(a, x) && holds(b, y) => holds(transfer(op, a, b), evalBinary(op, x, y))`.
    TransferSound2,
    /// Backward/forward soundness of `project1` on `#evidence` facets.
    ProjectSound1,
    /// Backward/forward soundness of `project2` on `#evidence` facets.
    ProjectSound2,
    /// `holds(a, x) && holds(b, x) => meet(a, b) = Some(c) && holds(c, x)`.
    MeetSound,
    /// `shares(e) == Some(c) && holds(e, x) => x == c`.
    SharesSound,
    /// `of.le(e, e2) && from.le(r, r2) => of.le(reduce(e, r), reduce(e2, r2))`.
    ReduceMono,
    /// `of.holds(e, x) && from.holds(r, x) => of.holds(reduce(e, r), x)`.
    ReduceSound,
}

/// Concrete counterexample witness surfaced when any facet or reduction law fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LawCounterexample {
    /// Violated normative law.
    pub law: FacetLawKind,
    /// Operator involved, when applicable (`#neg`, `#add`, etc.).
    pub op: Option<&'static str>,
    /// Violating lattice element indices.
    pub elements: Vec<u16>,
    /// Formatted violating concrete value witnesses, when applicable.
    pub values: Vec<String>,
    /// Plain-English counterexample explanation.
    pub detail: String,
}

impl LawCounterexample {
    /// Renders this counterexample as a structured [`DiagDoc`] (`E_FACET_LAW_VIOLATION`).
    #[must_use]
    pub fn to_diag(&self, decl_name: &str, span: Span) -> DiagDoc {
        DiagDoc::error(
            E_FACET_LAW_VIOLATION,
            span,
            format!(
                "facet/reduction `{decl_name}` violates law `{:?}`: {}",
                self.law, self.detail
            ),
        )
        .with_note(format!(
            "counterexample witness: op={:?}, elements={:?}, values={:?}",
            self.op, self.elements, self.values
        ))
    }
}

/// Unary transfer callback `(op, a) -> E`.
pub type UnaryTransferFn = Box<dyn Fn(FacetOpUnary, u16) -> u16>;
/// Binary transfer callback `(op, a, b) -> E`.
pub type BinaryTransferFn = Box<dyn Fn(FacetOpBinary, u16, u16) -> u16>;
/// Unary projection callback `(op, a, r, i) -> E`.
pub type Project1Fn = Box<dyn Fn(FacetOpUnary, u16, u16, u8) -> u16>;
/// Binary projection callback `(op, a, b, r, i) -> E`.
pub type Project2Fn = Box<dyn Fn(FacetOpBinary, u16, u16, u16, u8) -> u16>;
/// Concrete unary semantics `(op, x) -> V`.
pub type EvalUnaryFn<V> = Box<dyn Fn(FacetOpUnary, &V) -> V>;
/// Concrete binary semantics `(op, x, y) -> V`.
pub type EvalBinaryFn<V> = Box<dyn Fn(FacetOpBinary, &V, &V) -> V>;
/// Concretization predicate `holds: (e, x) -> bool`.
pub type HoldsFn<V> = Box<dyn Fn(u16, &V) -> bool>;
/// Constant-sharing witness `shares: e -> Option<V>`.
pub type SharesFn<V> = Box<dyn Fn(u16) -> Option<V>>;

/// Executable finite-domain specification of a `Facet(E, V)` for law checking (`design/04-04 §2.2`).
pub struct FiniteFacetSpec<V> {
    /// Validated facet descriptor and finite lattice.
    pub def: FacetDef,
    /// Concrete value witnesses covering the checked domain `V`.
    pub values: Vec<V>,
    /// `true` iff `values` enumerates the ENTIRE concrete domain `V` (`design/06 §44`).
    ///
    /// When `false` on an `#evidence` facet, law checks still detect counterexamples on
    /// sampled values, but [`verify_facet_laws`] and [`verify_reduction_laws`] return
    /// [`ProofGrade::Unproved`] so partial sampling never licenses rewrites.
    pub domain_complete: bool,
    /// Required iff `def.kind == FacetKind::Evidence`.
    pub holds: Option<HoldsFn<V>>,
    /// Concrete unary operator semantics.
    pub eval_unary: EvalUnaryFn<V>,
    /// Concrete binary operator semantics.
    pub eval_binary: EvalBinaryFn<V>,
    /// Abstract unary transfer rule.
    pub transfer_unary: UnaryTransferFn,
    /// Abstract binary transfer rule.
    pub transfer_binary: BinaryTransferFn,
    /// Optional custom unary projection (defaults per §2.2 when `None`).
    pub project1: Option<Project1Fn>,
    /// Optional custom binary projection (defaults per §2.2 when `None`).
    pub project2: Option<Project2Fn>,
    /// Optional constant-sharing rule (defaults to `#none` when `None`).
    pub shares: Option<SharesFn<V>>,
}

impl<V> FiniteFacetSpec<V> {
    pub(super) fn eval_project1(&self, op: FacetOpUnary, a: u16, r: u16, i: u8) -> u16 {
        if let Some(ref p1) = self.project1 {
            p1(op, a, r, i)
        } else if i == 1 {
            (self.transfer_unary)(op, a)
        } else {
            self.def.lattice.top()
        }
    }

    pub(super) fn eval_project2(&self, op: FacetOpBinary, a: u16, b: u16, r: u16, i: u8) -> u16 {
        if let Some(ref p2) = self.project2 {
            p2(op, a, b, r, i)
        } else if i == 2 {
            (self.transfer_binary)(op, a, b)
        } else {
            self.def.lattice.top()
        }
    }
}

/// Exhaustively verifies all `Lattice`, transfer/projection monotonicity, and
/// (for `#evidence`) concretization soundness laws on `spec` (`design/04-04 §2.2`).
pub fn verify_facet_laws<V: PartialEq + Display>(
    spec: &FiniteFacetSpec<V>,
) -> Result<ProofGrade, LawCounterexample> {
    if let Err(err) = spec.def.lattice.verify_laws() {
        return Err(lattice_err_to_ce(err));
    }
    let expect_holds = spec.def.kind == FacetKind::Evidence;
    if spec.holds.is_some() != expect_holds {
        return Err(LawCounterexample {
            law: FacetLawKind::TopSound,
            op: None,
            elements: Vec::new(),
            values: Vec::new(),
            detail: format!(
                "`holds` presence ({}) disagrees with facet kind {}",
                spec.holds.is_some(),
                spec.def.kind.as_str()
            ),
        });
    }
    check_transfer_mono(spec)?;
    check_project_mono(spec)?;
    if let Some(ref holds) = spec.holds {
        if spec.values.is_empty() {
            return Err(LawCounterexample {
                law: FacetLawKind::TopSound,
                op: None,
                elements: vec![spec.def.lattice.top()],
                values: Vec::new(),
                detail: "evidence facet soundness requires a non-empty witness value domain"
                    .to_owned(),
            });
        }
        check_top_sound(spec, holds)?;
        check_holds_mono(spec, holds)?;
        check_transfer_sound(spec, holds)?;
        check_project_sound(spec, holds)?;
        check_meet_and_shares_sound(spec, holds)?;
        if !spec.domain_complete {
            return Ok(ProofGrade::Unproved);
        }
    }
    Ok(ProofGrade::CheckedExhaustive)
}

/// Exhaustively verifies `reduceMono` and (when both facets are `#evidence`)
/// `reduceSound` on a `Reduction(E, R, V)` (`design/04-04 §2.2`).
pub fn verify_reduction_laws<V: PartialEq + Display>(
    red: &ReductionDef,
    of: &FiniteFacetSpec<V>,
    from: &FiniteFacetSpec<V>,
) -> Result<ProofGrade, LawCounterexample> {
    let e_n = of.def.lattice.len() as u16;
    let r_n = from.def.lattice.len() as u16;
    if red.of != of.def.id || red.from != from.def.id || red.of_len != e_n || red.from_len != r_n {
        return Err(LawCounterexample {
            law: FacetLawKind::ReduceMono,
            op: None,
            elements: vec![red.of_len, red.from_len],
            values: Vec::new(),
            detail: "reduction target/source facet ids or lattice sizes do not match".to_owned(),
        });
    }
    check_reduce_mono(red, of, from, e_n, r_n)?;
    if let (Some(h), Some(g)) = (&of.holds, &from.holds) {
        if of.values.is_empty() && from.values.is_empty() {
            return Err(LawCounterexample {
                law: FacetLawKind::ReduceSound,
                op: None,
                elements: Vec::new(),
                values: Vec::new(),
                detail: "evidence reduction soundness requires a non-empty witness value domain"
                    .to_owned(),
            });
        }
        for e in 0..e_n {
            for r in 0..r_n {
                let out = eval_reduce_checked(red, e, r, FacetLawKind::ReduceSound)?;
                for x in of.values.iter().chain(from.values.iter()) {
                    if h(e, x) && g(r, x) && !h(out, x) {
                        return Err(LawCounterexample {
                            law: FacetLawKind::ReduceSound,
                            op: None,
                            elements: vec![e, r, out],
                            values: vec![x.to_string()],
                            detail: format!(
                                "holds({e}, {x}) && from.holds({r}, {x}) but !holds({out}, {x})"
                            ),
                        });
                    }
                }
            }
        }
        if !(of.domain_complete && from.domain_complete) {
            return Ok(ProofGrade::Unproved);
        }
    }
    Ok(ProofGrade::CheckedExhaustive)
}

fn eval_reduce_checked(
    red: &ReductionDef,
    e: u16,
    r: u16,
    law: FacetLawKind,
) -> Result<u16, LawCounterexample> {
    let Some(out) = red.apply(e, r) else {
        return Err(LawCounterexample {
            law,
            op: None,
            elements: vec![e, r],
            values: Vec::new(),
            detail: format!("reduction `{}` table missing entry ({e}, {r})", red.name),
        });
    };
    if out >= red.of_len {
        return Err(LawCounterexample {
            law,
            op: None,
            elements: vec![e, r, out],
            values: Vec::new(),
            detail: format!(
                "reduction `{}` output {out} out of range 0..{}",
                red.name, red.of_len
            ),
        });
    }
    Ok(out)
}

fn check_reduce_mono<V>(
    red: &ReductionDef,
    of: &FiniteFacetSpec<V>,
    from: &FiniteFacetSpec<V>,
    e_n: u16,
    r_n: u16,
) -> Result<(), LawCounterexample> {
    for e in 0..e_n {
        for e2 in 0..e_n {
            if !of.def.lattice.le(e, e2) {
                continue;
            }
            for r in 0..r_n {
                for r2 in 0..r_n {
                    if !from.def.lattice.le(r, r2) {
                        continue;
                    }
                    let o1 = eval_reduce_checked(red, e, r, FacetLawKind::ReduceMono)?;
                    let o2 = eval_reduce_checked(red, e2, r2, FacetLawKind::ReduceMono)?;
                    if !of.def.lattice.le(o1, o2) {
                        return Err(LawCounterexample {
                            law: FacetLawKind::ReduceMono,
                            op: None,
                            elements: vec![e, e2, r, r2],
                            values: Vec::new(),
                            detail: format!("reduce({e}, {r})={o1} not <= reduce({e2}, {r2})={o2}"),
                        });
                    }
                }
            }
        }
    }
    Ok(())
}

fn check_transfer_mono<V>(spec: &FiniteFacetSpec<V>) -> Result<(), LawCounterexample> {
    let lat = &spec.def.lattice;
    let n = lat.len() as u16;
    for op in FacetOpUnary::ALL {
        for a in 0..n {
            for c in 0..n {
                if lat.le(a, c) {
                    let ta = (spec.transfer_unary)(op, a);
                    let tc = (spec.transfer_unary)(op, c);
                    if !lat.le(ta, tc) {
                        return Err(LawCounterexample {
                            law: FacetLawKind::TransferMono1,
                            op: Some(op.as_str()),
                            elements: vec![a, c],
                            values: Vec::new(),
                            detail: format!("transfer({a})={ta} not <= transfer({c})={tc}"),
                        });
                    }
                }
            }
        }
    }
    for op in FacetOpBinary::ALL {
        for a in 0..n {
            for c in 0..n {
                if !lat.le(a, c) {
                    continue;
                }
                for b in 0..n {
                    for d in 0..n {
                        if !lat.le(b, d) {
                            continue;
                        }
                        let t1 = (spec.transfer_binary)(op, a, b);
                        let t2 = (spec.transfer_binary)(op, c, d);
                        if !lat.le(t1, t2) {
                            return Err(LawCounterexample {
                                law: FacetLawKind::TransferMono2,
                                op: Some(op.as_str()),
                                elements: vec![a, b, c, d],
                                values: Vec::new(),
                                detail: format!(
                                    "transfer({a}, {b})={t1} not <= transfer({c}, {d})={t2}"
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

fn check_project_mono<V>(spec: &FiniteFacetSpec<V>) -> Result<(), LawCounterexample> {
    let lat = &spec.def.lattice;
    let n = lat.len() as u16;
    if spec.project1.is_some() {
        for op in FacetOpUnary::ALL {
            for a in 0..n {
                for c in 0..n {
                    if !lat.le(a, c) {
                        continue;
                    }
                    for r in 0..n {
                        for s in 0..n {
                            if !lat.le(r, s) {
                                continue;
                            }
                            for i in 0..=1u8 {
                                let p1 = spec.eval_project1(op, a, r, i);
                                let p2 = spec.eval_project1(op, c, s, i);
                                if !lat.le(p1, p2) {
                                    return Err(LawCounterexample {
                                        law: FacetLawKind::ProjectMono1,
                                        op: Some(op.as_str()),
                                        elements: vec![a, r, c, s, u16::from(i)],
                                        values: Vec::new(),
                                        detail: format!(
                                            "project1({a},{r},{i})={p1} not <= project1({c},{s},{i})={p2}"
                                        ),
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if spec.project2.is_some() {
        check_project2_mono(spec, n)?;
    }
    Ok(())
}

fn check_project2_mono<V>(spec: &FiniteFacetSpec<V>, n: u16) -> Result<(), LawCounterexample> {
    let lat = &spec.def.lattice;
    let pairs: Vec<(u16, u16)> = (0..n)
        .flat_map(|x| (0..n).filter(move |&y| lat.le(x, y)).map(move |y| (x, y)))
        .collect();
    for op in FacetOpBinary::ALL {
        for &(a, c) in &pairs {
            for &(b, d) in &pairs {
                for &(r, s) in &pairs {
                    for i in 0..=2u8 {
                        let p1 = spec.eval_project2(op, a, b, r, i);
                        let p2 = spec.eval_project2(op, c, d, s, i);
                        if !lat.le(p1, p2) {
                            return Err(LawCounterexample {
                                law: FacetLawKind::ProjectMono2,
                                op: Some(op.as_str()),
                                elements: vec![a, b, r, c, d, s, u16::from(i)],
                                values: Vec::new(),
                                detail: format!(
                                    "project2({a},{b},{r},{i})={p1} not <= project2({c},{d},{s},{i})={p2}"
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

fn lattice_err_to_ce(err: FacetError) -> LawCounterexample {
    match err {
        FacetError::LatticeLawViolation {
            law,
            witness,
            detail,
        } => LawCounterexample {
            law: FacetLawKind::Lattice(law),
            op: None,
            elements: witness,
            values: Vec::new(),
            detail,
        },
        other => LawCounterexample {
            law: FacetLawKind::Lattice(LatticeLawKind::Reflexive),
            op: None,
            elements: Vec::new(),
            values: Vec::new(),
            detail: other.to_string(),
        },
    }
}
