//! On-demand `::constraints` cell extraction, prelude shorthands (`::min`,
//! `::max`, `::range`, `::residue`, `::minLen`, `::maxLen`), algebraic
//! `.meet`/`.entails`, stage checks, and acyclicity validation
//! (`design/04-02 §5.2`, `design/04-06 §8.1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::{Bound, Congruence, FiniteSet, IntDomain, Interval};
use zed_hash::{Digest, FastHashSet};
use zed_num::Int;
use zed_span::Span;
use zed_types::{FloatDomain, TypeArena, TypeId, TypeNode};

use super::{E_INTROSPECT_CYCLIC_CELL, E_INTROSPECT_STAGE_VIOLATION};

/// Evaluation stage at which an introspection read occurs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EvalStage {
    /// Compile-time evaluation / specialization (`mix`).
    CompileTime,
    /// Runtime semantic expression stage.
    Runtime,
}

/// Three-valued entailment verdict for `ConstraintsCell::entails` (`design/04-02 §5.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntailmentVerdict {
    /// Target constraint cell is statically entailed.
    Entailed,
    /// Target constraint cell is statically refuted (disjoint).
    Refuted,
    /// Neither statically entailed nor refuted.
    Unknown,
}

/// Introspected constraint-store cell `Constraints(V)` (`design/04-02 §5.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstraintsCell {
    /// Subject canonical type.
    pub subject: TypeId,
    /// Integer interval component (when subject carries integer bounds).
    pub interval: Option<Interval>,
    /// Integer congruence component (`x ≡ rem (mod m)`).
    pub congruence: Option<Congruence>,
    /// Canonical natural-order finite integer values when enumerated.
    pub values: Option<Vec<Int>>,
    /// Length / cardinality interval component (`s::len`, `m::card`).
    pub length: Option<Interval>,
    /// IEEE 754 float interval component (`x::constraints.floats`).
    pub floats: Option<FloatDomain>,
    /// Relational constraints in canonical ZIR digest order.
    pub relations: Vec<Digest>,
    /// Written predicates in declaration source order.
    pub written: Vec<Digest>,
    /// `true` iff this cell carries an author-defined domain (compile-time stage only).
    pub is_user_domain: bool,
}

impl ConstraintsCell {
    /// Creates an empty constraint cell for `subject`.
    #[must_use]
    pub const fn empty_for(subject: TypeId) -> Self {
        Self {
            subject,
            interval: None,
            congruence: None,
            values: None,
            length: None,
            floats: None,
            relations: Vec::new(),
            written: Vec::new(),
            is_user_domain: false,
        }
    }

    /// Shorthand `::min` — returns the inclusive finite integer minimum if bounded below.
    #[must_use]
    pub fn min(&self) -> Option<&Int> {
        match self.interval.as_ref()?.lo()? {
            Bound::Finite(v) => Some(v),
            Bound::NegInf | Bound::PosInf => None,
        }
    }

    /// Shorthand `::max` — returns the inclusive finite integer maximum if bounded above.
    #[must_use]
    pub fn max(&self) -> Option<&Int> {
        match self.interval.as_ref()?.hi()? {
            Bound::Finite(v) => Some(v),
            Bound::NegInf | Bound::PosInf => None,
        }
    }

    /// Shorthand `::range` — returns `(min, max)` iff both finite endpoints exist.
    #[must_use]
    pub fn range(&self) -> Option<(&Int, &Int)> {
        Some((self.min()?, self.max()?))
    }

    /// Shorthand `::residue` — returns `(rem, modulus)` when a non-trivial congruence is known.
    #[must_use]
    pub fn residue(&self) -> Option<(&Int, &Int)> {
        let c = self.congruence.as_ref()?;
        if c.modulus == Int::one() {
            None
        } else {
            Some((&c.residue, &c.modulus))
        }
    }

    /// Shorthand `::minLen` — returns the inclusive finite minimum length if bounded below.
    #[must_use]
    pub fn min_len(&self) -> Option<&Int> {
        match self.length.as_ref()?.lo()? {
            Bound::Finite(v) => Some(v),
            Bound::NegInf | Bound::PosInf => None,
        }
    }

    /// Shorthand `::maxLen` — returns the inclusive finite maximum length if bounded above.
    #[must_use]
    pub fn max_len(&self) -> Option<&Int> {
        match self.length.as_ref()?.hi()? {
            Bound::Finite(v) => Some(v),
            Bound::NegInf | Bound::PosInf => None,
        }
    }

    /// Algebraic meet `self.meet(other)` returning `None` when the intersection is empty.
    #[must_use]
    pub fn meet(&self, other: &Self) -> Option<Self> {
        let raw_iv = meet_opt_interval(&self.interval, &other.interval)?;
        let raw_cong = meet_opt_congruence(&self.congruence, &other.congruence)?;
        let length = meet_opt_interval(&self.length, &other.length)?;
        let floats = meet_opt_float(self.floats, other.floats)?;
        let raw_vals = meet_opt_values(&self.values, &other.values)?;
        let (interval, congruence, values) = reduce_int_components(raw_iv, raw_cong, raw_vals)?;
        let mut relations = self.relations.clone();
        for &r in &other.relations {
            if !relations.contains(&r) {
                relations.push(r);
            }
        }
        relations.sort();
        let mut written = self.written.clone();
        for &w in &other.written {
            if !written.contains(&w) {
                written.push(w);
            }
        }
        Some(Self {
            subject: self.subject,
            interval,
            congruence,
            values,
            length,
            floats,
            relations,
            written,
            is_user_domain: self.is_user_domain || other.is_user_domain,
        })
    }

    /// Three-valued entailment `self.entails(target)` (`#entailed | #refuted | #unknown`).
    #[must_use]
    pub fn entails(&self, target: &Self) -> EntailmentVerdict {
        if self.meet(target).is_none() {
            return EntailmentVerdict::Refuted;
        }
        let self_dom = cell_int_domain(self);
        let iv_ok = match (&self.interval, &target.interval) {
            (_, None) => true,
            (Some(a), Some(b)) => a.is_subset_of(b),
            (None, Some(b)) => self_dom
                .as_ref()
                .is_some_and(|d| d.interval().is_subset_of(b)),
        };
        let cong_ok = match (&self.congruence, &target.congruence) {
            (_, None) => true,
            (Some(a), Some(b)) => a.is_subset_of(b),
            (None, Some(b)) => {
                b.modulus == Int::one()
                    || self_dom
                        .as_ref()
                        .is_some_and(|d| d.congruence().is_subset_of(b))
            }
        };
        let vals_ok = match &target.values {
            None => true,
            Some(ts) => int_domain_subset_of_values(self_dom.as_ref(), ts),
        };
        let len_ok = match (&self.length, &target.length) {
            (_, None) => true,
            (Some(a), Some(b)) => a.is_subset_of(b),
            (None, Some(_)) => false,
        };
        let flt_ok = match (self.floats, target.floats) {
            (_, None) => true,
            (Some(a), Some(b)) => a.is_subset_of(b),
            (None, Some(_)) => false,
        };
        let rels_ok = target.relations.iter().all(|r| self.relations.contains(r));
        let written_ok = target.written.iter().all(|w| self.written.contains(w));
        if iv_ok && cong_ok && vals_ok && len_ok && flt_ok && rels_ok && written_ok {
            EntailmentVerdict::Entailed
        } else {
            EntailmentVerdict::Unknown
        }
    }
}

type ReducedIntParts = (Option<Interval>, Option<Congruence>, Option<Vec<Int>>);

fn reduce_int_components(
    interval: Option<Interval>,
    congruence: Option<Congruence>,
    values: Option<Vec<Int>>,
) -> Option<ReducedIntParts> {
    if interval.is_none() && congruence.is_none() && values.is_none() {
        return Some((None, None, None));
    }
    let has_iv = interval.is_some();
    let has_cong = congruence.is_some();
    let iv = interval.unwrap_or_else(Interval::top);
    let cong = congruence.unwrap_or_else(Congruence::top);
    let fs = values.map(FiniteSet::from_elements);
    let dom = IntDomain::reduce(iv, cong, fs)?;
    let out_iv = if has_iv || dom.interval() != &Interval::top() {
        Some(dom.interval().clone())
    } else {
        None
    };
    let out_cong = if has_cong || dom.congruence().modulus > Int::one() {
        Some(dom.congruence().clone())
    } else {
        None
    };
    let out_vals = dom.finite_set().map(|s| s.iter().cloned().collect());
    Some((out_iv, out_cong, out_vals))
}

fn cell_int_domain(cell: &ConstraintsCell) -> Option<IntDomain> {
    if cell.interval.is_none() && cell.congruence.is_none() && cell.values.is_none() {
        return None;
    }
    let iv = cell.interval.clone().unwrap_or_else(Interval::top);
    let cong = cell.congruence.clone().unwrap_or_else(Congruence::top);
    let fs = cell
        .values
        .as_ref()
        .map(|vs| FiniteSet::from_elements(vs.iter().cloned()));
    IntDomain::reduce(iv, cong, fs)
}

fn int_domain_subset_of_values(dom: Option<&IntDomain>, target_vals: &[Int]) -> bool {
    let Some(dom) = dom else {
        return false;
    };
    let tset: FastHashSet<&Int> = target_vals.iter().collect();
    if let Some(fs) = dom.finite_set() {
        return fs.iter().all(|v| tset.contains(v));
    }
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) =
        (dom.interval().lo(), dom.interval().hi())
    else {
        return false;
    };
    let step = if dom.congruence().modulus > Int::one() {
        dom.congruence().modulus.clone()
    } else {
        Int::one()
    };
    let mut cur = lo.clone();
    let mut count = 0usize;
    while cur <= *hi {
        if count >= target_vals.len() || !tset.contains(&cur) {
            return false;
        }
        cur = cur.add(&step);
        count += 1;
    }
    true
}

/// On-demand extraction of a [`ConstraintsCell`] from a canonical [`TypeId`]
/// and optional length domain (`design/04-02 §5.2`, `design/04-06 §8.1`).
#[must_use]
pub fn extract_constraints_cell(
    arena: &TypeArena,
    ty: TypeId,
    len_domain: Option<&IntDomain>,
) -> ConstraintsCell {
    let mut cell = ConstraintsCell::empty_for(ty);
    if let Some(ld) = len_domain {
        cell.length = Some(ld.interval().clone());
    }
    match arena.get(ty) {
        Some(TypeNode::Int(dom)) => {
            cell.interval = Some(dom.interval().clone());
            cell.congruence = Some(dom.congruence().clone());
            if let Some(fs) = dom.finite_set() {
                cell.values = Some(fs.iter().cloned().collect());
            }
        }
        Some(TypeNode::Float(fd)) => {
            cell.floats = Some(*fd);
        }
        Some(TypeNode::Array { len, .. }) => {
            cell.length = Some(
                len.as_ref()
                    .map_or_else(|| Interval::at_least(Int::zero()), |d| d.interval().clone()),
            );
        }
        Some(TypeNode::Utf8String | TypeNode::Bytes) if cell.length.is_none() => {
            cell.length = Some(Interval::at_least(Int::zero()));
        }
        _ => {}
    }
    cell
}

/// Enforces both acyclicity (`design/04-02 §5.2`) and stage discipline
/// (`design/04-06 §8.1`: semantic on prelude domains, compile-time stage only
/// on user domains) before exposing a [`ConstraintsCell`].
pub fn read_constraints_checked<'a>(
    cell: &'a ConstraintsCell,
    cell_id: u32,
    active_cells: &FastHashSet<u32>,
    stage: EvalStage,
    span: Span,
) -> Result<&'a ConstraintsCell, Box<DiagDoc>> {
    if active_cells.contains(&cell_id) {
        return Err(Box::new(
            DiagDoc::error(
                E_INTROSPECT_CYCLIC_CELL,
                span,
                format!("cyclic `::constraints` read back into constraint cell #{cell_id}"),
            )
            .with_note("a dependency path from `x::constraints` back into `x`'s own cell is a compile error"),
        ));
    }
    if cell.is_user_domain && stage == EvalStage::Runtime {
        return Err(Box::new(
            DiagDoc::error(
                E_INTROSPECT_STAGE_VIOLATION,
                span,
                "`::constraints` on a user-defined domain is restricted to compile-time stage",
            )
            .with_note("only prelude domains are semantic; author-defined domain cells are compile-time only"),
        ));
    }
    Ok(cell)
}

fn meet_opt_interval(a: &Option<Interval>, b: &Option<Interval>) -> Option<Option<Interval>> {
    match (a, b) {
        (Some(x), Some(y)) => {
            let m = x.meet(y);
            if m.is_empty() { None } else { Some(Some(m)) }
        }
        (Some(x), None) | (None, Some(x)) => Some(Some(x.clone())),
        (None, None) => Some(None),
    }
}

fn meet_opt_congruence(
    a: &Option<Congruence>,
    b: &Option<Congruence>,
) -> Option<Option<Congruence>> {
    match (a, b) {
        (Some(x), Some(y)) => match x.meet(y, zed_num::DEFAULT_CRT_MAX_BITS) {
            Ok(Some(m)) => Some(Some(m)),
            Ok(None) => None,
            Err(_) => Some(Some(x.clone())),
        },
        (Some(x), None) | (None, Some(x)) => Some(Some(x.clone())),
        (None, None) => Some(None),
    }
}

fn meet_opt_float(a: Option<FloatDomain>, b: Option<FloatDomain>) -> Option<Option<FloatDomain>> {
    match (a, b) {
        (Some(x), Some(y)) => x.meet(y).map(Some),
        (Some(x), None) | (None, Some(x)) => Some(Some(x)),
        (None, None) => Some(None),
    }
}

fn meet_opt_values(a: &Option<Vec<Int>>, b: &Option<Vec<Int>>) -> Option<Option<Vec<Int>>> {
    match (a, b) {
        (Some(xs), Some(ys)) => {
            let set_y: FastHashSet<&Int> = ys.iter().collect();
            let inter: Vec<Int> = xs.iter().filter(|x| set_y.contains(x)).cloned().collect();
            if inter.is_empty() {
                None
            } else {
                Some(Some(inter))
            }
        }
        (Some(xs), None) | (None, Some(xs)) => Some(Some(xs.clone())),
        (None, None) => Some(None),
    }
}
