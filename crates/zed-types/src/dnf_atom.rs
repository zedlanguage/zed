//! Closed `O(N + M)` Boolean algebra over `Carrier::Atom` (`#_`, bare `#tag`,
//! and payload-carrying `#tag(payload)`).
//!
//! Because `Carrier::Atom` contains infinitely many distinct bare tags, any
//! cofinite atom set (`#_ \ finite`) is guaranteed inhabited in `O(1)`. Finite
//! atom sets track bare tags in a lookup hash set and payload tags by `SymId`,
//! avoiding quadratic cross-products across large atom unions.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId};

/// Compact Boolean formula over a single atom tag's payload type, stored
/// without mutating [`TypeArena`].
///
/// Uses iterative [`Drop`], [`Clone`], and [`PartialEq`] implementations so
/// deeply nested payload formulas never recurse on the native stack.
#[derive(Debug, Eq)]
pub enum PayloadExpr {
    /// No payloads (`never`).
    Empty,
    /// All payloads (`any`, i.e. `#tag(..)`).
    Any,
    /// A single positive payload type `T`.
    Pos(TypeId),
    /// Complement `!expr` of a payload formula.
    Not(Box<Self>),
    /// Disjunction of payload formulas.
    Or(Vec<Self>),
    /// Conjunction of payload formulas.
    And(Vec<Self>),
}

impl Drop for PayloadExpr {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        match self {
            Self::Not(inner) => stack.push(std::mem::replace(inner.as_mut(), Self::Empty)),
            Self::Or(items) | Self::And(items) => stack.append(items),
            Self::Empty | Self::Any | Self::Pos(_) => return,
        }
        while let Some(mut node) = stack.pop() {
            match &mut node {
                Self::Not(inner) => stack.push(std::mem::replace(inner.as_mut(), Self::Empty)),
                Self::Or(items) | Self::And(items) => stack.append(items),
                Self::Empty | Self::Any | Self::Pos(_) => {}
            }
        }
    }
}

impl PartialEq for PayloadExpr {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Empty, Self::Empty) | (Self::Any, Self::Any) => return true,
            (Self::Pos(x), Self::Pos(y)) => return x == y,
            (Self::Empty | Self::Any | Self::Pos(_), _)
            | (_, Self::Empty | Self::Any | Self::Pos(_)) => return false,
            _ => {}
        }
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (Self::Empty, Self::Empty) | (Self::Any, Self::Any) => {}
                (Self::Pos(x), Self::Pos(y)) if x == y => {}
                (Self::Not(x), Self::Not(y)) => stack.push((x, y)),
                (Self::Or(xs), Self::Or(ys)) | (Self::And(xs), Self::And(ys))
                    if xs.len() == ys.len() =>
                {
                    stack.extend(xs.iter().zip(ys.iter()));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Clone for PayloadExpr {
    fn clone(&self) -> Self {
        match self {
            Self::Empty => return Self::Empty,
            Self::Any => return Self::Any,
            Self::Pos(id) => return Self::Pos(*id),
            _ => {}
        }
        enum Step<'a> {
            Enter(&'a PayloadExpr),
            FinishNot,
            FinishOr(usize),
            FinishAnd(usize),
        }
        let mut work = vec![Step::Enter(self)];
        let mut out: Vec<Self> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                Step::Enter(Self::Empty) => out.push(Self::Empty),
                Step::Enter(Self::Any) => out.push(Self::Any),
                Step::Enter(Self::Pos(id)) => out.push(Self::Pos(*id)),
                Step::Enter(Self::Not(inner)) => {
                    work.push(Step::FinishNot);
                    work.push(Step::Enter(inner));
                }
                Step::Enter(Self::Or(items)) => {
                    work.push(Step::FinishOr(items.len()));
                    for item in items.iter().rev() {
                        work.push(Step::Enter(item));
                    }
                }
                Step::Enter(Self::And(items)) => {
                    work.push(Step::FinishAnd(items.len()));
                    for item in items.iter().rev() {
                        work.push(Step::Enter(item));
                    }
                }
                Step::FinishNot => {
                    let inner = out.pop().unwrap_or(Self::Empty);
                    out.push(Self::Not(Box::new(inner)));
                }
                Step::FinishOr(n) => {
                    let start = out.len().saturating_sub(n);
                    let items: Vec<Self> = out.drain(start..).collect();
                    out.push(Self::Or(items));
                }
                Step::FinishAnd(n) => {
                    let start = out.len().saturating_sub(n);
                    let items: Vec<Self> = out.drain(start..).collect();
                    out.push(Self::And(items));
                }
            }
        }
        out.pop().unwrap_or(Self::Empty)
    }
}

impl PayloadExpr {
    /// Algebraic complement `!self` (eliminating double negation).
    #[must_use]
    pub fn complement(mut self) -> Self {
        match &mut self {
            Self::Empty => Self::Any,
            Self::Any => Self::Empty,
            Self::Not(inner) => std::mem::replace(inner.as_mut(), Self::Empty),
            _ => Self::Not(Box::new(self)),
        }
    }

    /// Algebraic disjunction `self | other`.
    #[must_use]
    pub fn union(mut self, mut other: Self) -> Self {
        match (&mut self, &mut other) {
            (Self::Any, _) | (_, Self::Any) => Self::Any,
            (Self::Empty, _) => other,
            (_, Self::Empty) => self,
            (Self::Pos(a), Self::Pos(b)) if a == b => self,
            (Self::Or(a), Self::Or(b)) => {
                a.append(b);
                self
            }
            (Self::Or(a), _) => {
                a.push(other);
                self
            }
            (_, Self::Or(b)) => {
                b.push(self);
                other
            }
            _ => Self::Or(vec![self, other]),
        }
    }

    /// Algebraic conjunction `self & other`.
    #[must_use]
    pub fn inter(mut self, mut other: Self) -> Self {
        match (&mut self, &mut other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Any, _) => other,
            (_, Self::Any) => self,
            (Self::Pos(a), Self::Pos(b)) if a == b => self,
            (Self::And(a), Self::And(b)) => {
                a.append(b);
                self
            }
            (Self::And(a), _) => {
                a.push(other);
                self
            }
            (_, Self::And(b)) => {
                b.push(self);
                other
            }
            _ => Self::And(vec![self, other]),
        }
    }

    /// Algebraic difference `self \ other` (`self & !other`).
    #[must_use]
    pub fn diff(self, other: Self) -> Self {
        self.inter(other.complement())
    }

    /// Returns `true` when this formula is syntactically `Empty`.
    #[must_use]
    pub const fn is_empty_lit(&self) -> bool {
        matches!(self, Self::Empty)
    }
}

/// Exact closed Boolean representation of a subset of `Carrier::Atom`.
///
/// - When `cofinite == false`: contains bare tags in `bare` plus `#tag(p)` for
///   each `(tag, p)` in `payloads`.
/// - When `cofinite == true`: contains ALL atoms `#_` EXCEPT bare tags in
///   `bare` and `#tag(p)` for each `(tag, p)` in `payloads` (so tag `t` retains
///   `#t(!p)`).
#[derive(Clone, Debug, Default)]
pub struct AtomSet {
    /// Whether this set represents `#_ \ (excluded)` instead of `(included)`.
    pub cofinite: bool,
    /// Bare atom tags included (`!cofinite`) or excluded (`cofinite`).
    pub bare: FastHashSet<SymId>,
    /// Payload formulas per tag included (`!cofinite`) or excluded (`cofinite`).
    pub payloads: FastHashMap<SymId, PayloadExpr>,
}

impl AtomSet {
    /// Empty atom set `∅`.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// Full atom carrier `#_`.
    #[must_use]
    pub fn all() -> Self {
        Self {
            cofinite: true,
            bare: FastHashSet::default(),
            payloads: FastHashMap::default(),
        }
    }

    /// Singleton bare atom `{#tag}`.
    #[must_use]
    pub fn bare_tag(tag: SymId) -> Self {
        let mut bare = FastHashSet::default();
        bare.insert(tag);
        Self {
            cofinite: false,
            bare,
            payloads: FastHashMap::default(),
        }
    }

    /// Payload atom `#tag(payload)`.
    #[must_use]
    pub fn payload_tag(arena: &TypeArena, tag: SymId, payload: TypeId) -> Self {
        if payload == arena.never {
            return Self::empty();
        }
        let expr = if payload == arena.any {
            PayloadExpr::Any
        } else {
            PayloadExpr::Pos(payload)
        };
        let mut payloads = FastHashMap::default();
        payloads.insert(tag, expr);
        Self {
            cofinite: false,
            bare: FastHashSet::default(),
            payloads,
        }
    }

    /// Returns `true` when this atom set is syntactically empty (`!cofinite`,
    /// no bare tags, and no payload entries).
    #[must_use]
    pub fn is_syntactically_empty(&self) -> bool {
        !self.cofinite && self.bare.is_empty() && self.payloads.is_empty()
    }

    /// Exact complement `#_ \ self` in `O(1)` time.
    #[must_use]
    pub fn complement(mut self) -> Self {
        self.cofinite = !self.cofinite;
        self
    }

    /// Exact union `self | other` in `O(|self| + |other|)`.
    #[must_use]
    pub fn union(self, other: Self) -> Self {
        match (self.cofinite, other.cofinite) {
            (false, false) => Self {
                cofinite: false,
                bare: set_union(self.bare, other.bare),
                payloads: payload_map_or(self.payloads, other.payloads),
            },
            (true, true) => Self {
                cofinite: true,
                bare: set_inter(self.bare, other.bare),
                payloads: payload_map_and(self.payloads, other.payloads),
            },
            (true, false) => Self {
                cofinite: true,
                bare: set_diff(self.bare, &other.bare),
                payloads: payload_map_diff(self.payloads, other.payloads),
            },
            (false, true) => Self {
                cofinite: true,
                bare: set_diff(other.bare, &self.bare),
                payloads: payload_map_diff(other.payloads, self.payloads),
            },
        }
    }

    /// Exact intersection `self & other` in `O(|self| + |other|)` via De Morgan.
    #[must_use]
    pub fn inter(self, other: Self) -> Self {
        self.complement().union(other.complement()).complement()
    }

    /// Returns deterministic sorted `(tag, PayloadExpr)` entries when finite.
    #[must_use]
    pub fn sorted_payloads(&self) -> Vec<(SymId, PayloadExpr)> {
        let mut out: Vec<(SymId, PayloadExpr)> = self
            .payloads
            .iter()
            .map(|(&tag, expr)| (tag, expr.clone()))
            .collect();
        out.sort_unstable_by_key(|(tag, _)| *tag);
        out
    }
}

fn set_union(mut a: FastHashSet<SymId>, b: FastHashSet<SymId>) -> FastHashSet<SymId> {
    if b.len() > a.len() {
        let mut out = b;
        out.extend(a);
        return out;
    }
    a.extend(b);
    a
}

fn set_inter(a: FastHashSet<SymId>, b: FastHashSet<SymId>) -> FastHashSet<SymId> {
    let (small, large) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    let mut out = FastHashSet::default();
    for x in small {
        if large.contains(&x) {
            out.insert(x);
        }
    }
    out
}

fn set_diff(mut a: FastHashSet<SymId>, b: &FastHashSet<SymId>) -> FastHashSet<SymId> {
    a.retain(|x| !b.contains(x));
    a
}

fn payload_map_or(
    mut a: FastHashMap<SymId, PayloadExpr>,
    b: FastHashMap<SymId, PayloadExpr>,
) -> FastHashMap<SymId, PayloadExpr> {
    let (mut dst, src) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    a = FastHashMap::default();
    let _ = a;
    for (tag, expr) in src {
        if let Some(prev) = dst.remove(&tag) {
            let merged = prev.union(expr);
            if !merged.is_empty_lit() {
                dst.insert(tag, merged);
            }
        } else if !expr.is_empty_lit() {
            dst.insert(tag, expr);
        }
    }
    dst
}

fn payload_map_and(
    a: FastHashMap<SymId, PayloadExpr>,
    mut b: FastHashMap<SymId, PayloadExpr>,
) -> FastHashMap<SymId, PayloadExpr> {
    let (small, mut large) = if a.len() <= b.len() {
        (a, b)
    } else {
        let tmp = b;
        b = FastHashMap::default();
        let _ = b;
        (tmp, a)
    };
    let mut out = FastHashMap::default();
    for (tag, ea) in small {
        if let Some(eb) = large.remove(&tag) {
            let merged = ea.inter(eb);
            if !merged.is_empty_lit() {
                out.insert(tag, merged);
            }
        }
    }
    out
}

fn payload_map_diff(
    mut a: FastHashMap<SymId, PayloadExpr>,
    mut b: FastHashMap<SymId, PayloadExpr>,
) -> FastHashMap<SymId, PayloadExpr> {
    let mut out = FastHashMap::default();
    for (tag, ea) in a.drain() {
        let next = match b.remove(&tag) {
            Some(eb) => ea.diff(eb),
            None => ea,
        };
        if !next.is_empty_lit() {
            out.insert(tag, next);
        }
    }
    out
}
