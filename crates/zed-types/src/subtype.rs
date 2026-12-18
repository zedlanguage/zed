//! Semantic subtyping (`sub <: sup ⇔ is_empty(sub \ sup)`), equivalence, and
//! disjointness session APIs built on [`EmptyEngine`].

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::CarrierMask;
use crate::empty::EmptyEngine;
use crate::empty_fast::{quick_empty_check, quick_subtype_pair};
use crate::error::TypeRefusal;

/// Reusable memoized semantic subtyping checker borrowing a [`TypeArena`].
///
/// Guarantees soundness, reflexivity (`is_subtype(t, t) == Ok(true)`),
/// antisymmetric equivalence (`is_equiv(a, b)`), and order-independence across
/// the tractable fragment (`design/04-01 §2.3.2`): exact for scalar, atom,
/// tuple, record, and arrow fragments, conservatively testing single-negative
/// (and length-partitioned array) collection covers, and returning
/// deterministic [`TypeRefusal`] diagnostics when superlinear blowup occurs.
#[derive(Debug)]
pub struct SubtypeChecker<'a> {
    engine: EmptyEngine<'a>,
}

impl<'a> SubtypeChecker<'a> {
    /// Creates a new memoized subtyping checker for `arena`.
    #[must_use]
    pub fn new(arena: &'a TypeArena) -> Self {
        Self {
            engine: EmptyEngine::new(arena),
        }
    }

    /// Returns the borrowed [`TypeArena`].
    #[must_use]
    pub const fn arena(&self) -> &'a TypeArena {
        self.engine.arena()
    }

    /// Decides whether `ty` is semantically empty (`ty ≡ never`).
    pub fn is_empty(&mut self, ty: TypeId) -> Result<bool, TypeRefusal> {
        self.engine.is_empty(ty)
    }

    /// Decides whether `ty` has at least one inhabitant (`!is_empty(ty)`).
    pub fn is_inhabited(&mut self, ty: TypeId) -> Result<bool, TypeRefusal> {
        self.engine.is_empty(ty).map(|e| !e)
    }

    /// Decides semantic subtyping `sub <: sup` (`sub \ sup == ∅`).
    pub fn is_subtype(&mut self, sub: TypeId, sup: TypeId) -> Result<bool, TypeRefusal> {
        self.engine.is_subtype(sub, sup)
    }

    /// Decides semantic equivalence `a ≡ b` (`a <: b && b <: a`).
    pub fn is_equiv(&mut self, a: TypeId, b: TypeId) -> Result<bool, TypeRefusal> {
        let arena = self.engine.arena();
        arena.check_capacity()?;
        if a == b && !arena.has_invalid_mu(a) {
            return Ok(true);
        }
        if !self.engine.is_subtype(a, b)? {
            return Ok(false);
        }
        self.engine.is_subtype(b, a)
    }

    /// Decides whether `a` and `b` share no common value (`a & b == ∅`).
    pub fn is_disjoint(&mut self, a: TypeId, b: TypeId) -> Result<bool, TypeRefusal> {
        let arena = self.engine.arena();
        arena.check_capacity()?;
        if !arena.has_invalid_mu(a) && !arena.has_invalid_mu(b) {
            if a == arena.never || b == arena.never {
                return Ok(true);
            }
            if !arena.carriers(a).intersects(arena.carriers(b)) {
                return Ok(true);
            }
            if let Some(fast) = try_zero_alloc_disjoint(arena, a, b) {
                return Ok(fast);
            }
        }
        self.engine.is_conj_diff_empty(vec![a, b], Vec::new())
    }
}

/// One-shot semantic subtyping `sub <: sup`.
pub fn is_subtype(arena: &TypeArena, sub: TypeId, sup: TypeId) -> Result<bool, TypeRefusal> {
    SubtypeChecker::new(arena).is_subtype(sub, sup)
}

/// One-shot semantic equivalence `a ≡ b`.
pub fn is_equiv(arena: &TypeArena, a: TypeId, b: TypeId) -> Result<bool, TypeRefusal> {
    SubtypeChecker::new(arena).is_equiv(a, b)
}

/// One-shot semantic disjointness `a & b == ∅`.
pub fn is_disjoint(arena: &TypeArena, a: TypeId, b: TypeId) -> Result<bool, TypeRefusal> {
    SubtypeChecker::new(arena).is_disjoint(a, b)
}

impl TypeArena {
    /// Decides semantic subtyping `sub <: sup` under Zed's sound polynomial
    /// emptiness engine (`design/04-01 §2.3.2`), returning [`TypeRefusal`] if
    /// the query hits a superlinear structural boundary.
    pub fn try_is_subtype(&self, sub: TypeId, sup: TypeId) -> Result<bool, TypeRefusal> {
        is_subtype(self, sub, sup)
    }

    /// Decides semantic emptiness `ty ≡ never`, returning [`TypeRefusal`] if
    /// outside the tractable fragment.
    pub fn try_is_empty(&self, ty: TypeId) -> Result<bool, TypeRefusal> {
        crate::empty::is_empty(self, ty)
    }

    /// Decides semantic equivalence `a ≡ b`.
    pub fn try_is_equiv(&self, a: TypeId, b: TypeId) -> Result<bool, TypeRefusal> {
        is_equiv(self, a, b)
    }

    /// Decides semantic disjointness `a & b == ∅`.
    pub fn try_is_disjoint(&self, a: TypeId, b: TypeId) -> Result<bool, TypeRefusal> {
        is_disjoint(self, a, b)
    }

    /// Sound boolean convenience wrapper for [`Self::try_is_subtype`].
    ///
    /// Returns `false` conservatively if a query is structurally refused;
    /// callers that emit diagnostics should prefer [`Self::try_is_subtype`] or
    /// [`SubtypeChecker::is_subtype`].
    #[must_use]
    pub fn is_subtype(&self, sub: TypeId, sup: TypeId) -> bool {
        self.try_is_subtype(sub, sup).unwrap_or(false)
    }
}

fn try_zero_alloc_disjoint(arena: &TypeArena, a: TypeId, b: TypeId) -> Option<bool> {
    match (arena.get(a)?, arena.get(b)?) {
        (TypeNode::Int(da), TypeNode::Int(db)) => {
            if da.interval().meet(db.interval()).is_empty() {
                return Some(true);
            }
            if let (Some(fa), Some(fb)) = (da.finite_set(), db.finite_set())
                && fa.intersect(fb).is_empty()
            {
                return Some(true);
            }
            None
        }
        (TypeNode::Float(fa), TypeNode::Float(fb)) => {
            Some(fa.meet(*fb).is_none_or(|d| d.is_empty()))
        }
        (TypeNode::BoolLit(ba), TypeNode::BoolLit(bb)) => Some(ba != bb),
        (TypeNode::Atom(ta), TypeNode::Atom(tb)) => Some(ta != tb),
        (TypeNode::Atom(_), TypeNode::AtomPayload { .. })
        | (TypeNode::AtomPayload { .. }, TypeNode::Atom(_)) => Some(true),
        (TypeNode::AtomPayload { tag: ta, .. }, TypeNode::AtomPayload { tag: tb, .. })
            if ta != tb =>
        {
            Some(true)
        }
        _ => None,
    }
}

pub(crate) fn try_zero_alloc_empty(arena: &TypeArena, ty: TypeId) -> Option<bool> {
    if arena.has_invalid_mu(ty) {
        return None;
    }
    quick_empty_check(arena, ty)
}

pub(crate) fn try_zero_alloc_subtype(arena: &TypeArena, sub: TypeId, sup: TypeId) -> Option<bool> {
    if arena.has_invalid_mu(sub) || arena.has_invalid_mu(sup) {
        return None;
    }
    if sub == sup || sub == arena.never || sup == arena.any {
        return Some(true);
    }
    if arena.get(sub).is_none() || arena.get(sup).is_none() {
        return Some(false);
    }
    if arena.carriers(sub).diff(arena.full_carriers(sup)) == CarrierMask::EMPTY {
        return Some(true);
    }
    if !arena.carriers(sub).intersects(arena.carriers(sup))
        && quick_empty_check(arena, sub) == Some(false)
    {
        return Some(false);
    }
    if let Some(TypeNode::Union(members)) = arena.get(sup)
        && members.binary_search(&sub).is_ok()
    {
        return Some(true);
    }
    if let Some(TypeNode::Inter(members)) = arena.get(sub)
        && members.binary_search(&sup).is_ok()
    {
        return Some(true);
    }
    quick_subtype_pair(arena, sub, sup)
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;

    use crate::arena::{TypeArena, TypeId};
    use crate::empty_mu::{CoindKey, CoindLookup, CoindState};

    fn make_four_mus(interner: &mut Interner, arena: &mut TypeArena) -> [TypeId; 4] {
        let x0 = arena.mu_var(0);
        let nil = arena.atom(interner.intern("nil"));
        let mut out = [arena.never; 4];
        for (i, slot) in out.iter_mut().enumerate() {
            let tag = interner.intern(&format!("m{i}"));
            let step = arena.atom_payload(tag, x0);
            let body = arena.union([nil, step]);
            let mu = arena.mu(None, body).ok();
            assert!(mu.is_some());
            if let Some(m) = mu {
                *slot = m;
            }
        }
        out
    }

    #[test]
    fn subtype_subsumption_works_above_previous_16_pair_cutoff() {
        let mut interner = Interner::new();
        let mut arena = TypeArena::new();
        let [s, t, _, _] = make_four_mus(&mut interner, &mut arena);

        let mut p_extra = Vec::new();
        let mut n_extra = Vec::new();
        for i in 0..4 {
            p_extra.push(arena.atom(interner.intern(&format!("p{i}"))));
        }
        for i in 0..3 {
            n_extra.push(arena.atom(interner.intern(&format!("n{i}"))));
        }
        let mut pos = vec![s];
        pos.extend_from_slice(&p_extra);
        pos.sort_unstable();
        let mut neg = vec![t];
        neg.extend_from_slice(&n_extra);
        neg.sort_unstable();
        assert_eq!(pos.len() * neg.len(), 20);

        let mut st = CoindState::new();
        assert!(matches!(
            st.enter(&arena, CoindKey::Subtype(s, t), 0),
            Ok(CoindLookup::Pushed)
        ));
        st.guard_depth = 1;
        assert!(matches!(
            st.enter(
                &arena,
                CoindKey::ConjDiff {
                    pos: pos.into_boxed_slice(),
                    neg: neg.into_boxed_slice(),
                },
                0,
            ),
            Ok(CoindLookup::Resolved(true))
        ));

        let mut pos4 = vec![s, p_extra[0], p_extra[1], p_extra[2]];
        pos4.sort_unstable();
        let mut neg4 = vec![t, n_extra[0], n_extra[1], n_extra[2]];
        neg4.sort_unstable();
        let mut st2 = CoindState::new();
        assert!(matches!(
            st2.enter(&arena, CoindKey::Subtype(s, t), 0),
            Ok(CoindLookup::Pushed)
        ));
        st2.guard_depth = 1;
        assert!(matches!(
            st2.enter(
                &arena,
                CoindKey::ConjDiff {
                    pos: pos4.into_boxed_slice(),
                    neg: neg4.into_boxed_slice(),
                },
                0,
            ),
            Ok(CoindLookup::Resolved(true))
        ));
    }

    fn conj_key(pos: &[TypeId], neg: &[TypeId]) -> CoindKey {
        CoindKey::ConjDiff {
            pos: pos.to_vec().into_boxed_slice(),
            neg: neg.to_vec().into_boxed_slice(),
        }
    }

    #[test]
    fn hyp_index_push_pop_and_poly_refusals() {
        let mut interner = Interner::new();
        let mut arena = TypeArena::new();
        let [m0, m1, m2, m3] = make_four_mus(&mut interner, &mut arena);
        let mut st = CoindState::new();
        assert!(!st.has_active_hyps());
        for key in [
            CoindKey::Empty(m0),
            CoindKey::Empty(m1),
            CoindKey::Subtype(m0, m1),
            CoindKey::Subtype(m0, m2),
            CoindKey::Subtype(m1, m2),
            conj_key(&[], &[m0, m1]),
            conj_key(&[m0], &[m1, m2]),
            conj_key(&[m0, m1], &[m2]),
            conj_key(&[m0, m1], &[m3]),
            conj_key(&[m1, m2], &[m0, m3]),
        ] {
            assert!(matches!(st.enter(&arena, key, 0), Ok(CoindLookup::Pushed)));
        }
        assert!(st.has_active_hyps());
        assert!(!format!("{st:?}").is_empty());
        for bad in [
            conj_key(&[m0, m1, m2], &[]),
            conj_key(&[], &[m0, m1, m2]),
            conj_key(&[m1, m3], &[m0, m2]),
        ] {
            assert!(st.enter(&arena, bad, 0).is_err());
        }
        st.guard_depth = 1;
        assert!(matches!(
            st.enter(&arena, conj_key(&[m0, m1], &[m1, m2]), 0),
            Ok(CoindLookup::Resolved(true))
        ));
        assert!(matches!(
            st.enter(&arena, conj_key(&[m1, m2, m3], &[m0, m3]), 0),
            Ok(CoindLookup::Resolved(true))
        ));
        for _ in 0..10 {
            st.pop(false, true);
        }
        assert!(!st.has_active_hyps());
        st.pop(false, false);
        st.reset_query();
    }
}
