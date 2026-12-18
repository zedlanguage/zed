//! Factored compound-carrier DNF (`Tuple`, `Fn`, `Array`, `Set`, `Map`) keeping
//! `(U_1 | ... | U_N) & !V_1 & ... & !V_M` in `O(N + M)` space and refusing
//! multi-way unfactorable compound CNF-to-DNF cross-products structurally.

use crate::arena::TypeId;
use crate::carrier::Carrier;
use crate::error::TypeRefusal;

/// Factored DNF representation for one compound carrier (`Tuple`, `Fn`, `Array`,
/// `Set`, or `Map`).
#[derive(Clone, Debug)]
pub enum CompoundDnf {
    /// Empty subset of this carrier.
    Empty,
    /// Entire carrier minus a union of negative literals: `c \ (⋃ neg)`.
    UniverseMinus(Vec<TypeId>),
    /// Disjunction of factored clauses.
    Clauses(Vec<CompoundClause>),
}

/// A single factored compound clause `(⋂ pos_conj) & (⋃ pos_disj) & (⋂ !neg)`.
///
/// Invariant: at most one of `pos_conj` and `pos_disj` is non-empty. When both
/// are empty, the clause represents `carrier \ (⋃ neg)`.
#[derive(Clone, Debug)]
pub struct CompoundClause {
    /// Positive literals intersected together.
    pub pos_conj: Vec<TypeId>,
    /// Positive literals unioned together (sharing `neg` in `O(N + M)`).
    pub pos_disj: Vec<TypeId>,
    /// Negative literals subtracted from the positives.
    pub neg: Vec<TypeId>,
}

impl CompoundDnf {
    /// Single positive literal `{id}`.
    #[must_use]
    pub fn single(id: TypeId) -> Self {
        Self::Clauses(vec![CompoundClause {
            pos_conj: vec![id],
            pos_disj: Vec::new(),
            neg: Vec::new(),
        }])
    }

    /// Returns `true` when syntactically empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    /// Exact union `self | other` in `O(N + M)`.
    #[must_use]
    pub fn union(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, x) | (x, Self::Empty) => x,
            (Self::UniverseMinus(neg), _) | (_, Self::UniverseMinus(neg)) if neg.is_empty() => {
                Self::UniverseMinus(Vec::new())
            }
            (Self::Clauses(mut a), Self::Clauses(mut b)) => {
                if a.len() == 1
                    && b.len() == 1
                    && a[0].neg.is_empty()
                    && b[0].neg.is_empty()
                    && merge_positive_disj_in_place(&mut a[0], &mut b[0])
                {
                    return Self::Clauses(a);
                }
                a.append(&mut b);
                Self::Clauses(a)
            }
            (Self::UniverseMinus(neg), Self::Clauses(mut clauses))
            | (Self::Clauses(mut clauses), Self::UniverseMinus(neg)) => {
                clauses.push(CompoundClause {
                    pos_conj: Vec::new(),
                    pos_disj: Vec::new(),
                    neg,
                });
                Self::Clauses(clauses)
            }
            (Self::UniverseMinus(neg_a), Self::UniverseMinus(neg_b)) => Self::Clauses(vec![
                CompoundClause {
                    pos_conj: Vec::new(),
                    pos_disj: Vec::new(),
                    neg: neg_a,
                },
                CompoundClause {
                    pos_conj: Vec::new(),
                    pos_disj: Vec::new(),
                    neg: neg_b,
                },
            ]),
        }
    }

    /// Exact complement `c \ self`.
    pub fn neg(self, carrier: Carrier) -> Result<Self, TypeRefusal> {
        match self {
            Self::Empty => Ok(Self::UniverseMinus(Vec::new())),
            Self::UniverseMinus(neg) => {
                if neg.is_empty() {
                    Ok(Self::Empty)
                } else {
                    Ok(Self::Clauses(vec![CompoundClause {
                        pos_conj: Vec::new(),
                        pos_disj: neg,
                        neg: Vec::new(),
                    }]))
                }
            }
            Self::Clauses(clauses) => negate_clauses(clauses, carrier),
        }
    }

    /// Exact intersection `self & other`, returning [`TypeRefusal`] on multi-way
    /// compound cross-products.
    pub fn inter(self, other: Self, carrier: Carrier) -> Result<Self, TypeRefusal> {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Ok(Self::Empty),
            (Self::UniverseMinus(mut a), Self::UniverseMinus(b)) => {
                a.extend(b);
                a.sort_unstable();
                a.dedup();
                Ok(Self::UniverseMinus(a))
            }
            (Self::Clauses(mut cs), Self::UniverseMinus(neg))
            | (Self::UniverseMinus(neg), Self::Clauses(mut cs)) => {
                if !neg.is_empty() {
                    for c in &mut cs {
                        c.neg.extend(neg.iter().copied());
                    }
                }
                Ok(Self::Clauses(cs))
            }
            (Self::Clauses(a), Self::Clauses(b)) => intersect_compound_clauses(a, b, carrier),
        }
    }
}

fn negate_clauses(
    clauses: Vec<CompoundClause>,
    carrier: Carrier,
) -> Result<CompoundDnf, TypeRefusal> {
    if clauses.len() == 1 && clauses[0].neg.is_empty() {
        let Some(c) = clauses.into_iter().next() else {
            return Ok(CompoundDnf::Empty);
        };
        if c.pos_conj.is_empty() && c.pos_disj.is_empty() {
            return Ok(CompoundDnf::Empty);
        }
        if c.pos_conj.is_empty() {
            return Ok(CompoundDnf::UniverseMinus(c.pos_disj));
        }
        if c.pos_disj.is_empty() && c.pos_conj.len() == 1 {
            return Ok(CompoundDnf::UniverseMinus(c.pos_conj));
        }
        if c.pos_disj.is_empty() {
            let out = c
                .pos_conj
                .into_iter()
                .map(|p| CompoundClause {
                    pos_conj: Vec::new(),
                    pos_disj: Vec::new(),
                    neg: vec![p],
                })
                .collect();
            return Ok(CompoundDnf::Clauses(out));
        }
        return Ok(negate_single_clause(c));
    }
    let mut acc = CompoundDnf::UniverseMinus(Vec::new());
    for c in clauses {
        let branch = negate_single_clause(c);
        acc = acc.inter(branch, carrier)?;
    }
    Ok(acc)
}

fn merge_positive_disj_in_place(a: &mut CompoundClause, b: &mut CompoundClause) -> bool {
    let a_ok = a.pos_conj.is_empty() || (a.pos_disj.is_empty() && a.pos_conj.len() == 1);
    let b_ok = b.pos_conj.is_empty() || (b.pos_disj.is_empty() && b.pos_conj.len() == 1);
    if !a_ok || !b_ok {
        return false;
    }
    if let Some(p) = a.pos_conj.pop() {
        a.pos_disj.push(p);
    }
    if let Some(p) = b.pos_conj.pop() {
        a.pos_disj.push(p);
    }
    a.pos_disj.append(&mut b.pos_disj);
    true
}

fn negate_single_clause(c: CompoundClause) -> CompoundDnf {
    let mut acc = CompoundDnf::Empty;
    if c.pos_conj.is_empty() && !c.pos_disj.is_empty() {
        acc = acc.union(CompoundDnf::UniverseMinus(c.pos_disj));
    } else {
        for p in c.pos_conj {
            acc = acc.union(CompoundDnf::UniverseMinus(vec![p]));
        }
    }
    if !c.neg.is_empty() {
        acc = acc.union(CompoundDnf::Clauses(vec![CompoundClause {
            pos_conj: Vec::new(),
            pos_disj: c.neg,
            neg: Vec::new(),
        }]));
    }
    acc
}

fn intersect_compound_clauses(
    a: Vec<CompoundClause>,
    b: Vec<CompoundClause>,
    carrier: Carrier,
) -> Result<CompoundDnf, TypeRefusal> {
    let a_branch = a.len() > 1 || a.iter().any(|c| c.pos_disj.len() > 1);
    let b_branch = b.len() > 1 || b.iter().any(|c| c.pos_disj.len() > 1);
    if a_branch && b_branch {
        return Err(TypeRefusal::compound_dnf_cross_product(format!(
            "intersecting two multi-way `{carrier}` disjunctions would expand quadratically"
        )));
    }
    let mut out = Vec::new();
    for ca in &a {
        for cb in &b {
            out.extend(intersect_clause_pair(ca, cb));
        }
    }
    Ok(CompoundDnf::Clauses(out))
}

fn intersect_clause_pair(a: &CompoundClause, b: &CompoundClause) -> Vec<CompoundClause> {
    let mut neg = a.neg.clone();
    neg.extend(b.neg.iter().copied());
    if a.pos_disj.len() <= 1 && b.pos_disj.len() <= 1 {
        let mut pos_conj = a.pos_conj.clone();
        pos_conj.extend(a.pos_disj.iter().copied());
        pos_conj.extend(b.pos_conj.iter().copied());
        pos_conj.extend(b.pos_disj.iter().copied());
        vec![CompoundClause {
            pos_conj,
            pos_disj: Vec::new(),
            neg,
        }]
    } else if b.pos_disj.len() <= 1 {
        let mut conj = b.pos_conj.clone();
        conj.extend(b.pos_disj.iter().copied());
        distribute_conj_over_disj(&a.pos_disj, &conj, neg)
    } else {
        let mut conj = a.pos_conj.clone();
        conj.extend(a.pos_disj.iter().copied());
        distribute_conj_over_disj(&b.pos_disj, &conj, neg)
    }
}

fn distribute_conj_over_disj(
    disj: &[TypeId],
    conj: &[TypeId],
    neg: Vec<TypeId>,
) -> Vec<CompoundClause> {
    if conj.is_empty() {
        return vec![CompoundClause {
            pos_conj: Vec::new(),
            pos_disj: disj.to_vec(),
            neg,
        }];
    }
    disj.iter()
        .map(|&p| {
            let mut pos_conj = Vec::with_capacity(1 + conj.len());
            pos_conj.push(p);
            pos_conj.extend(conj.iter().copied());
            CompoundClause {
                pos_conj,
                pos_disj: Vec::new(),
                neg: neg.clone(),
            }
        })
        .collect()
}
