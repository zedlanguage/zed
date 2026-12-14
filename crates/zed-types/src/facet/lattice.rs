//! Finite lattice representation and exhaustive 9-law verifier (`design/04-04 §2.2`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use super::error::{FacetError, check_unique_lattice_names};

/// The nine normative algebraic laws of `Lattice(E)` (`design/04-04 §2.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LatticeLawKind {
    /// `le(a, a)`.
    Reflexive,
    /// `(le(a, b) && le(b, a)) => a == b`.
    Antisymmetric,
    /// `(le(a, b) && le(b, c)) => le(a, c)`.
    Transitive,
    /// `le(a, top)`.
    TopAbove,
    /// `le(a, join(a, b)) && le(b, join(a, b))`.
    JoinAbove,
    /// `(le(a, c) && le(b, c)) => le(join(a, b), c)`.
    JoinLeast,
    /// Greatest lower bound / `#empty` exclusivity when `meet` is supplied.
    MeetGreatest,
    /// `le(a, widen(a, b)) && le(b, widen(a, b))`.
    WidenAbove,
    /// `le(b, a) => (le(b, narrow(a, b)) && le(narrow(a, b), a))`.
    NarrowBetween,
}

/// Dense-indexed finite lattice `Lattice(E)` with `O(1)` table lookups and
/// exact verification of all nine normative laws (`design/04-04 §2.2`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FiniteLattice {
    elem_names: Vec<String>,
    top: u16,
    le: Vec<bool>,
    join: Vec<u16>,
    meet: Option<Vec<Option<u16>>>,
    widen: Vec<u16>,
    narrow: Vec<u16>,
}

impl FiniteLattice {
    /// Constructs a finite lattice from explicit tables, validating dimensions and bounds.
    ///
    /// Defaults `widen` to `join` and `narrow` to `(a, b) -> b` per `design/04-04 §2.2`
    /// when `None` is passed.
    pub fn new(
        elem_names: Vec<String>,
        top: u16,
        le: Vec<bool>,
        join: Vec<u16>,
        meet: Option<Vec<Option<u16>>>,
        widen: Option<Vec<u16>>,
        narrow: Option<Vec<u16>>,
    ) -> Result<Self, FacetError> {
        let n = elem_names.len();
        if n == 0 {
            return Err(FacetError::EmptyLattice);
        }
        if n > usize::from(u16::MAX) {
            return Err(bad_table(format!(
                "finite lattice with {n} elements exceeds u16::MAX elements"
            )));
        }
        check_unique_lattice_names(&elem_names)?;
        let n_sq = n.saturating_mul(n);
        if usize::from(top) >= n {
            return Err(bad_table(format!("top index {top} out of range 0..{n}")));
        }
        if le.len() != n_sq || join.len() != n_sq {
            return Err(bad_table(format!(
                "expected {n_sq} entries for le/join, got {}/{}",
                le.len(),
                join.len()
            )));
        }
        check_elem_table("join", &join, n)?;
        if let Some(ref m) = meet {
            validate_meet_table(m, n, n_sq)?;
        }
        let widen = validate_optional_table("widen", widen, n, n_sq, || join.clone())?;
        let narrow = validate_optional_table("narrow", narrow, n, n_sq, || default_narrow(n))?;
        Ok(Self {
            elem_names,
            top,
            le,
            join,
            meet,
            widen,
            narrow,
        })
    }

    /// Builds a 1-element trivial lattice `{ top_name }`.
    #[must_use]
    pub fn trivial(top_name: impl Into<String>) -> Self {
        Self {
            elem_names: vec![top_name.into()],
            top: 0,
            le: vec![true],
            join: vec![0],
            meet: Some(vec![Some(0)]),
            widen: vec![0],
            narrow: vec![0],
        }
    }

    /// Builds a flat lattice `flat(atoms, top)` where distinct atoms are incomparable
    /// and every element lies below `top` (`design/04-04 §2.2`).
    pub fn flat(atoms: Vec<String>, top_name: impl Into<String>) -> Result<Self, FacetError> {
        if atoms.len() >= usize::from(u16::MAX) {
            return Err(bad_table(format!(
                "flat lattice with {} atoms plus top exceeds u16::MAX elements",
                atoms.len()
            )));
        }
        let top = atoms.len() as u16;
        let mut names = atoms;
        names.push(top_name.into());
        check_unique_lattice_names(&names)?;
        Ok(Self::flat_tables(names, top))
    }

    pub(crate) fn flat_infallible(atoms: &[&str], top_name: &str) -> Self {
        let top = atoms.len() as u16;
        let mut names: Vec<String> = atoms.iter().map(|&s| s.to_owned()).collect();
        names.push(top_name.to_owned());
        Self::flat_tables(names, top)
    }

    fn flat_tables(names: Vec<String>, top: u16) -> Self {
        let n = names.len();
        let (mut le, mut join, mut meet) =
            (vec![false; n * n], vec![top; n * n], vec![None; n * n]);
        for a in 0..n {
            for b in 0..n {
                let (idx, a_u, b_u) = (a * n + b, a as u16, b as u16);
                le[idx] = a == b || b_u == top;
                join[idx] = if a == b { a_u } else { top };
                meet[idx] = if a == b || b_u == top {
                    Some(a_u)
                } else if a_u == top {
                    Some(b_u)
                } else {
                    None
                };
            }
        }
        Self {
            elem_names: names,
            top,
            le,
            widen: join.clone(),
            join,
            meet: Some(meet),
            narrow: default_narrow(n),
        }
    }

    /// Builds a totally ordered ascending chain `e_0 < e_1 < ... < e_{n-1} = top`.
    pub fn chain(ascending_names: Vec<String>) -> Result<Self, FacetError> {
        if ascending_names.is_empty() {
            return Err(FacetError::EmptyLattice);
        }
        if ascending_names.len() > usize::from(u16::MAX) {
            return Err(bad_table(format!(
                "chain lattice with {} elements exceeds u16::MAX elements",
                ascending_names.len()
            )));
        }
        check_unique_lattice_names(&ascending_names)?;
        Ok(Self::chain_tables(ascending_names))
    }

    pub(crate) fn chain_infallible(ascending_names: &[&str]) -> Self {
        Self::chain_tables(ascending_names.iter().map(|&s| s.to_owned()).collect())
    }

    fn chain_tables(ascending_names: Vec<String>) -> Self {
        let n = ascending_names.len();
        let top = (n - 1) as u16;
        let (mut le, mut join, mut meet) =
            (vec![false; n * n], vec![0u16; n * n], vec![None; n * n]);
        for a in 0..n {
            for b in 0..n {
                let idx = a * n + b;
                le[idx] = a <= b;
                join[idx] = a.max(b) as u16;
                meet[idx] = Some(a.min(b) as u16);
            }
        }
        Self {
            elem_names: ascending_names,
            top,
            le,
            widen: join.clone(),
            join,
            meet: Some(meet),
            narrow: default_narrow(n),
        }
    }

    /// Number of elements in this finite lattice.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.elem_names.len()
    }

    /// Always `false` for validated lattices.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.elem_names.is_empty()
    }

    /// Returns the index of `top`.
    #[must_use]
    pub const fn top(&self) -> u16 {
        self.top
    }

    /// Returns the human-readable name of element `e`.
    #[must_use]
    pub fn elem_name(&self, e: u16) -> Option<&str> {
        self.elem_names.get(usize::from(e)).map(String::as_str)
    }

    /// Finds an element index by exact name.
    #[must_use]
    pub fn elem_index(&self, name: &str) -> Option<u16> {
        self.elem_names
            .iter()
            .position(|n| n == name)
            .and_then(|i| u16::try_from(i).ok())
    }

    /// Returns `true` iff this lattice defines a `meet` operation.
    #[must_use]
    pub const fn has_meet(&self) -> bool {
        self.meet.is_some()
    }

    fn table_get<T: Copy>(&self, tbl: &[T], a: u16, b: u16) -> Option<T> {
        let n = self.elem_names.len();
        let (ai, bi) = (usize::from(a), usize::from(b));
        (ai < n && bi < n).then(|| tbl.get(ai * n + bi).copied())?
    }

    /// Evaluates `le(a, b)` in `O(1)`.
    #[must_use]
    pub fn le(&self, a: u16, b: u16) -> bool {
        self.table_get(&self.le, a, b).unwrap_or(false)
    }

    /// Evaluates `join(a, b)` in `O(1)`.
    #[must_use]
    pub fn join(&self, a: u16, b: u16) -> u16 {
        self.table_get(&self.join, a, b).unwrap_or(self.top)
    }

    /// Evaluates `meet(a, b)` in `O(1)`: `None` if `meet` is absent (`#none`),
    /// `Some(None)` if empty (`#empty`), or `Some(Some(d))` for a lower bound `d`.
    #[must_use]
    pub fn meet(&self, a: u16, b: u16) -> Option<Option<u16>> {
        let m = self.meet.as_ref()?;
        Some(self.table_get(m, a, b).flatten())
    }

    /// Evaluates `widen(a, b)` in `O(1)`.
    #[must_use]
    pub fn widen(&self, a: u16, b: u16) -> u16 {
        self.table_get(&self.widen, a, b).unwrap_or(self.top)
    }

    /// Evaluates `narrow(a, b)` in `O(1)`.
    #[must_use]
    pub fn narrow(&self, a: u16, b: u16) -> u16 {
        self.table_get(&self.narrow, a, b).unwrap_or(b)
    }

    /// Exhaustively verifies all nine normative `Lattice(E)` laws (`design/04-04 §2.2`).
    pub fn verify_laws(&self) -> Result<(), FacetError> {
        let n = self.elem_names.len() as u16;
        self.verify_order_laws(n)?;
        self.verify_join_and_widen_laws(n)?;
        self.verify_meet_and_narrow_laws(n)
    }

    fn verify_order_laws(&self, n: u16) -> Result<(), FacetError> {
        for a in 0..n {
            if !self.le(a, a) {
                return Err(law_err(
                    LatticeLawKind::Reflexive,
                    vec![a],
                    format!("le({a}, {a}) is false"),
                ));
            }
            if !self.le(a, self.top) {
                return Err(law_err(
                    LatticeLawKind::TopAbove,
                    vec![a],
                    format!("le({a}, top={}) is false", self.top),
                ));
            }
            for b in 0..n {
                if self.le(a, b) && self.le(b, a) && a != b {
                    return Err(law_err(
                        LatticeLawKind::Antisymmetric,
                        vec![a, b],
                        format!("le({a}, {b}) && le({b}, {a}) with {a} != {b}"),
                    ));
                }
                if !self.le(a, b) {
                    continue;
                }
                for c in 0..n {
                    if self.le(b, c) && !self.le(a, c) {
                        return Err(law_err(
                            LatticeLawKind::Transitive,
                            vec![a, b, c],
                            format!("le({a}, {b}) && le({b}, {c}) but !le({a}, {c})"),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn verify_join_and_widen_laws(&self, n: u16) -> Result<(), FacetError> {
        for a in 0..n {
            for b in 0..n {
                let j = self.join(a, b);
                if !self.le(a, j) || !self.le(b, j) {
                    return Err(law_err(
                        LatticeLawKind::JoinAbove,
                        vec![a, b],
                        format!("join({a}, {b})={j} is not above both operands"),
                    ));
                }
                for c in 0..n {
                    if self.le(a, c) && self.le(b, c) && !self.le(j, c) {
                        return Err(law_err(
                            LatticeLawKind::JoinLeast,
                            vec![a, b, c],
                            format!("join({a}, {b})={j} is not <= upper bound {c}"),
                        ));
                    }
                }
                let w = self.widen(a, b);
                if !self.le(a, w) || !self.le(b, w) {
                    return Err(law_err(
                        LatticeLawKind::WidenAbove,
                        vec![a, b],
                        format!("widen({a}, {b})={w} is not above both operands"),
                    ));
                }
            }
        }
        Ok(())
    }

    fn verify_meet_and_narrow_laws(&self, n: u16) -> Result<(), FacetError> {
        for a in 0..n {
            for b in 0..n {
                if self.le(b, a) {
                    let nr = self.narrow(a, b);
                    if !self.le(b, nr) || !self.le(nr, a) {
                        return Err(law_err(
                            LatticeLawKind::NarrowBetween,
                            vec![a, b],
                            format!("narrow({a}, {b})={nr} is not between {b} and {a}"),
                        ));
                    }
                }
                let Some(m_res) = self.meet(a, b) else {
                    continue;
                };
                match m_res {
                    None => {
                        for c in 0..n {
                            if self.le(c, a) && self.le(c, b) {
                                return Err(law_err(
                                    LatticeLawKind::MeetGreatest,
                                    vec![a, b, c],
                                    format!("meet({a}, {b})=#empty but {c} <= both"),
                                ));
                            }
                        }
                    }
                    Some(d) => {
                        if !self.le(d, a) || !self.le(d, b) {
                            return Err(law_err(
                                LatticeLawKind::MeetGreatest,
                                vec![a, b, d],
                                format!("meet({a}, {b})={d} is not <= both operands"),
                            ));
                        }
                        for c in 0..n {
                            if self.le(c, a) && self.le(c, b) && !self.le(c, d) {
                                return Err(law_err(
                                    LatticeLawKind::MeetGreatest,
                                    vec![a, b, c],
                                    format!("lower bound {c} is not <= meet({a}, {b})={d}"),
                                ));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Writes the full lattice structure into a length-framed [`Hasher`].
    pub(crate) fn write_canonical_hash(&self, h: &mut Hasher) {
        h.write_slice(&self.elem_names, |hh, name| hh.write_str(name));
        h.write_u32(u32::from(self.top));
        h.write_slice(&self.le, |hh, &b| hh.write_bool(b));
        h.write_slice(&self.join, |hh, &v| hh.write_u32(u32::from(v)));
        h.write_bool(self.meet.is_some());
        if let Some(ref m) = self.meet {
            h.write_slice(m, |hh, &opt| match opt {
                Some(v) => {
                    hh.write_bool(true);
                    hh.write_u32(u32::from(v));
                }
                None => hh.write_bool(false),
            });
        }
        h.write_slice(&self.widen, |hh, &v| hh.write_u32(u32::from(v)));
        h.write_slice(&self.narrow, |hh, &v| hh.write_u32(u32::from(v)));
    }
}

fn check_elem_table(label: &'static str, table: &[u16], n: usize) -> Result<(), FacetError> {
    for &v in table {
        if usize::from(v) >= n {
            return Err(bad_table(format!("{label} entry {v} out of range 0..{n}")));
        }
    }
    Ok(())
}

fn validate_meet_table(m: &[Option<u16>], n: usize, n_sq: usize) -> Result<(), FacetError> {
    if m.len() != n_sq {
        return Err(bad_table(format!(
            "expected {n_sq} entries for meet, got {}",
            m.len()
        )));
    }
    for &entry in m {
        if let Some(v) = entry
            && usize::from(v) >= n
        {
            return Err(bad_table(format!("meet entry {v} out of range 0..{n}")));
        }
    }
    Ok(())
}

fn validate_optional_table(
    label: &'static str,
    opt: Option<Vec<u16>>,
    n: usize,
    n_sq: usize,
    default: impl FnOnce() -> Vec<u16>,
) -> Result<Vec<u16>, FacetError> {
    match opt {
        Some(t) => {
            if t.len() != n_sq {
                return Err(bad_table(format!(
                    "expected {n_sq} entries for {label}, got {}",
                    t.len()
                )));
            }
            check_elem_table(label, &t, n)?;
            Ok(t)
        }
        None => Ok(default()),
    }
}

const fn bad_table(detail: String) -> FacetError {
    FacetError::MalformedLatticeTable { detail }
}

fn default_narrow(n: usize) -> Vec<u16> {
    (0..n).flat_map(|_| (0..n).map(|b| b as u16)).collect()
}

const fn law_err(law: LatticeLawKind, witness: Vec<u16>, detail: String) -> FacetError {
    FacetError::LatticeLawViolation {
        law,
        witness,
        detail,
    }
}
