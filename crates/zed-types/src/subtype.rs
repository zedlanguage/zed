//! Semantic subtyping (`sub <: sup ⇔ is_empty(sub \ sup)`), equivalence, and
//! disjointness session APIs built on [`EmptyEngine`].

use crate::arena::{TypeArena, TypeId};
use crate::empty::EmptyEngine;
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

    /// Creates a new memoized subtyping checker with an explicit coinductive
    /// recursive step budget.
    #[must_use]
    pub fn with_coind_budget(arena: &'a TypeArena, max_steps: usize) -> Self {
        Self {
            engine: EmptyEngine::with_coind_budget(arena, max_steps),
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
        self.engine.arena().check_capacity()?;
        if a == b {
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
        if a == arena.never || b == arena.never {
            return Ok(true);
        }
        if !arena.carriers(a).intersects(arena.carriers(b)) {
            return Ok(true);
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
