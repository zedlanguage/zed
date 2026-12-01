//! Incremental `O(n log n)` `match` coverage, narrowing, and unreachable-arm
//! tracking (`MatchTracker`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Rat;

use crate::Carrier;
use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::empty::EmptyEngine;
use crate::error::TypeRefusal;
use crate::union::{PatArena, PatIdx, PatNode, intersect_branch_structural, narrow_union_type};
use crate::union_tracker_fast::{
    TrackerMode, check_fast_atoms, check_fast_float, check_fast_int, check_fast_records,
    classify_scrutinee_mode, materialize_mode, mode_is_empty, subtract_flat_union,
};
use crate::union_tracker_spans::{
    PureLitOr, collect_pure_lit_or, collect_top_or_lits, or_alt_shadowed_by_prev_lits,
};
use crate::union_witness::{TypeWitness, WitnessHints, find_witnesses_with_hints};

/// Outcome returned by [`MatchTracker::check_arm`] for one `match` arm.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArmCheckOutcome {
    /// Narrowed type of the scrutinee inside this arm (`never` when unreachable).
    pub matched_ty: TypeId,
    /// `true` when at least one value from the current residue can reach this arm.
    pub reachable: bool,
    /// Zero-based indices of earlier unguarded arms that contributed to covering
    /// this arm (populated only when `reachable == false`).
    pub covering_arms: Vec<usize>,
}

/// Snapshot of the tracker residue taken before checking an arm, used for
/// Maranget per-alternative reachability checks inside `|` or-patterns.
#[derive(Clone, Debug)]
pub struct ArmResidueSnapshot {
    remaining_ty: TypeId,
    single_product_no_neg: bool,
}

impl ArmResidueSnapshot {
    /// Returns the canonical residual [`TypeId`] captured before the arm.
    #[must_use]
    pub const fn remaining_type(&self) -> TypeId {
        self.remaining_ty
    }
}

/// Incremental per-`match` residue tracker supporting `O(1)` / `O(log n)`
/// checking for large atom, integer, float, string, and discriminated-record
/// matches with exact [`EmptyEngine`] fallback for arbitrary nested unions.
pub struct MatchTracker {
    scrutinee: TypeId,
    mode: TrackerMode,
    covered_strs: FastHashSet<SymId>,
    covered_rats: Vec<Rat>,
    unguarded_covers: Vec<(usize, TypeId)>,
    unguarded_str_arms: FastHashMap<SymId, usize>,
    unguarded_rat_arms: FastHashMap<Rat, usize>,
    had_subtraction: bool,
}

impl MatchTracker {
    /// Creates a trivially exhausted tracker over `never`.
    #[must_use]
    pub fn empty(arena: &TypeArena) -> Self {
        Self {
            scrutinee: arena.never,
            mode: TrackerMode::General {
                remaining_ty: arena.never,
            },
            covered_strs: FastHashSet::default(),
            covered_rats: Vec::new(),
            unguarded_covers: Vec::new(),
            unguarded_str_arms: FastHashMap::default(),
            unguarded_rat_arms: FastHashMap::default(),
            had_subtraction: false,
        }
    }

    /// Initializes a tracker for a `match` over `scrutinee`.
    pub fn new(arena: &mut TypeArena, scrutinee: TypeId) -> Result<Self, TypeRefusal> {
        arena.check_capacity()?;
        let mode = classify_scrutinee_mode(arena, scrutinee)?;
        Ok(Self {
            scrutinee,
            mode,
            covered_strs: FastHashSet::default(),
            covered_rats: Vec::new(),
            unguarded_covers: Vec::new(),
            unguarded_str_arms: FastHashMap::default(),
            unguarded_rat_arms: FastHashMap::default(),
            had_subtraction: false,
        })
    }

    /// Captures a lightweight snapshot of the current residue before advancing
    /// past an arm (for Maranget single-or-expansion checks).
    #[must_use]
    pub fn snapshot(&self, arena: &mut TypeArena) -> ArmResidueSnapshot {
        let rem = self.remaining_type(arena);
        let single_product_no_neg = !self.had_subtraction
            && matches!(
                arena.get(rem),
                Some(TypeNode::Tuple(_) | TypeNode::Record(_) | TypeNode::AtomPayload { .. })
            );
        ArmResidueSnapshot {
            remaining_ty: rem,
            single_product_no_neg,
        }
    }

    /// Checks reachability and narrowing for arm `arm_idx` with pattern `pat`,
    /// subtracting its coverage from the residue when `!guarded`.
    pub fn check_arm(
        &mut self,
        arena: &mut TypeArena,
        pats: &PatArena,
        arm_idx: usize,
        pat: PatIdx,
        guarded: bool,
    ) -> Result<ArmCheckOutcome, TypeRefusal> {
        if let Some(outcome) = self.try_check_lit_pat(arena, pats, arm_idx, pat, guarded)? {
            return Ok(outcome);
        }
        let (accept_ty, cover_ty) = pats.pat_types(arena, pat);
        let matched_ty = self.apply_arm_mode(arena, accept_ty, cover_ty, guarded)?;
        let reachable = matched_ty != arena.never;
        if reachable && !guarded {
            self.record_or_lits(arena, pats, arm_idx, pat, matched_ty);
        }
        let covering_arms = if reachable {
            Vec::new()
        } else {
            self.find_covering_arms(arena, accept_ty)
        };
        if !guarded && cover_ty != arena.never {
            self.unguarded_covers.push((arm_idx, cover_ty));
            self.had_subtraction = true;
        }
        Ok(ArmCheckOutcome {
            matched_ty,
            reachable,
            covering_arms,
        })
    }

    /// Checks whether alternative `alt_idx` of `or_pat` inside `arm_pat` is
    /// reachable against `snap` without being shadowed by `alts[0..alt_idx]`.
    pub fn check_or_alt_reachable(
        arena: &mut TypeArena,
        pats: &PatArena,
        snap: &ArmResidueSnapshot,
        arm_pat: PatIdx,
        or_pat: PatIdx,
        alt_idx: usize,
        local_ctx_ty: TypeId,
    ) -> Result<bool, TypeRefusal> {
        let Some(PatNode::Or(alts)) = pats.get(or_pat) else {
            return Ok(true);
        };
        let Some(&alt_id) = alts.get(alt_idx) else {
            return Ok(false);
        };
        if or_alt_shadowed_by_prev_lits(pats, &alts[..alt_idx], alt_id) {
            return Ok(false);
        }
        let (alt_accept, _) = pats.pat_types(arena, alt_id);
        let mut prev_covers = Vec::with_capacity(alt_idx);
        for &prev in &alts[..alt_idx] {
            let (_, pc) = pats.pat_types(arena, prev);
            if pc != arena.never {
                prev_covers.push(pc);
            }
        }
        let prev_union = arena.union(prev_covers);
        let local_hit = arena.inter([local_ctx_ty, alt_accept]);
        let local_uncovered = arena.diff(local_hit, prev_union);
        let mut engine = EmptyEngine::new(arena);
        if engine.is_empty(local_uncovered)? {
            return Ok(false);
        }
        if snap.single_product_no_neg && or_pat != arm_pat {
            return Ok(true);
        }
        if or_pat == arm_pat {
            let full_hit = arena.inter([snap.remaining_ty, alt_accept]);
            let full = arena.diff(full_hit, prev_union);
            let mut e2 = EmptyEngine::new(arena);
            return Ok(!e2.is_empty(full)?);
        }
        let alt_full = pats.pat_accept_with_override(arena, arm_pat, or_pat, alt_accept);
        let prev_full = if prev_union == arena.never {
            arena.never
        } else {
            pats.pat_accept_with_override(arena, arm_pat, or_pat, prev_union)
        };
        let full_hit = arena.inter([snap.remaining_ty, alt_full]);
        let query = arena.diff(full_hit, prev_full);
        let mut e2 = EmptyEngine::new(arena);
        Ok(!e2.is_empty(query)?)
    }

    /// Returns `true` when the remaining uncovered set is semantically empty.
    pub fn is_exhaustive(&self, arena: &mut TypeArena) -> Result<bool, TypeRefusal> {
        mode_is_empty(&self.mode, arena)
    }

    /// Materializes the current uncovered residue as a canonical [`TypeId`].
    #[must_use]
    pub fn remaining_type(&self, arena: &mut TypeArena) -> TypeId {
        materialize_mode(&self.mode, arena)
    }

    /// Returns the fast-mode discriminant `(field, variants)` when this tracker
    /// is operating in `O(1)` discriminated-record mode.
    #[must_use]
    pub fn fast_record_variants(&self) -> Option<(SymId, &FastHashMap<SymId, TypeId>)> {
        match &self.mode {
            TrackerMode::FastDiscrimRecords { disc_field, by_tag } => Some((*disc_field, by_tag)),
            _ => None,
        }
    }

    /// Returns the active homogeneous carrier when this tracker is operating in
    /// `FastAtoms`, `FastInt`, or `FastFloat` fast mode.
    #[must_use]
    pub fn fast_scalar_carrier(&self) -> Option<Carrier> {
        match &self.mode {
            TrackerMode::FastAtoms { .. } => Some(Carrier::Atom),
            TrackerMode::FastInt { .. } => Some(Carrier::Int),
            TrackerMode::FastFloat { kind, .. } => Some(kind.carrier()),
            TrackerMode::FastDiscrimRecords { .. } | TrackerMode::General { .. } => None,
        }
    }

    /// Synthesizes up to `max` concrete missing-case witnesses from the current
    /// uncovered residue.
    pub fn missing_witnesses(
        &self,
        arena: &mut TypeArena,
        interner: &Interner,
        max: usize,
    ) -> Result<Vec<TypeWitness>, TypeRefusal> {
        let rem = self.remaining_type(arena);
        let hints = WitnessHints {
            excluded_strs: &self.covered_strs,
            excluded_rats: &self.covered_rats,
        };
        find_witnesses_with_hints(arena, interner, rem, &hints, max)
    }

    fn apply_arm_mode(
        &mut self,
        arena: &mut TypeArena,
        accept_ty: TypeId,
        cover_ty: TypeId,
        guarded: bool,
    ) -> Result<TypeId, TypeRefusal> {
        let fast = match &mut self.mode {
            TrackerMode::FastAtoms {
                live_bare,
                live_payloads,
            } => check_fast_atoms(
                arena,
                live_bare,
                live_payloads,
                accept_ty,
                cover_ty,
                guarded,
            )?,
            TrackerMode::FastInt { spans, holes } => {
                check_fast_int(arena, spans, holes, accept_ty, cover_ty, guarded)?
            }
            TrackerMode::FastFloat {
                kind,
                ranges,
                may_nan,
            } => check_fast_float(arena, *kind, ranges, may_nan, accept_ty, cover_ty, guarded)?,
            TrackerMode::FastDiscrimRecords { disc_field, by_tag } => {
                check_fast_records(arena, *disc_field, by_tag, accept_ty, cover_ty, guarded)?
            }
            TrackerMode::General { .. } => None,
        };
        if let Some(matched) = fast {
            return Ok(matched);
        }
        if !matches!(self.mode, TrackerMode::General { .. }) {
            let rem = materialize_mode(&self.mode, arena);
            self.mode = TrackerMode::General { remaining_ty: rem };
        }
        let TrackerMode::General { remaining_ty } = &mut self.mode else {
            return Ok(arena.never);
        };
        let rem = *remaining_ty;
        let matched = narrow_union_type(arena, rem, accept_ty)?;
        if matched != arena.never && !guarded && cover_ty != arena.never {
            *remaining_ty = subtract_flat_union(arena, rem, cover_ty)?;
        }
        Ok(matched)
    }

    fn try_check_lit_pat(
        &mut self,
        arena: &mut TypeArena,
        pats: &PatArena,
        arm_idx: usize,
        pat: PatIdx,
        guarded: bool,
    ) -> Result<Option<ArmCheckOutcome>, TypeRefusal> {
        match collect_pure_lit_or(pats, pat) {
            Some(PureLitOr::Strs(syms)) => {
                Ok(Some(self.check_str_lit_or(arena, arm_idx, syms, guarded)?))
            }
            Some(PureLitOr::Rats(rats)) => {
                Ok(Some(self.check_rat_lit_or(arena, arm_idx, rats, guarded)?))
            }
            None => Ok(None),
        }
    }

    fn check_str_lit_or(
        &mut self,
        arena: &mut TypeArena,
        arm_idx: usize,
        syms: Vec<SymId>,
        guarded: bool,
    ) -> Result<ArmCheckOutcome, TypeRefusal> {
        let mut prev_arms: Vec<usize> = Vec::new();
        let mut any_fresh = false;
        for &sym in &syms {
            if let Some(&prev) = self.unguarded_str_arms.get(&sym) {
                prev_arms.push(prev);
            } else {
                any_fresh = true;
            }
        }
        if !any_fresh {
            prev_arms.sort_unstable();
            prev_arms.dedup();
            return Ok(ArmCheckOutcome {
                matched_ty: arena.never,
                reachable: false,
                covering_arms: prev_arms,
            });
        }
        let rem = self.remaining_type(arena);
        let matched = narrow_union_type(arena, rem, arena.str_ty)?;
        let reachable = matched != arena.never;
        if reachable && !guarded {
            for sym in syms {
                self.covered_strs.insert(sym);
                self.unguarded_str_arms.entry(sym).or_insert(arm_idx);
            }
        }
        let covering_arms = if reachable {
            Vec::new()
        } else {
            self.find_covering_arms(arena, arena.str_ty)
        };
        Ok(ArmCheckOutcome {
            matched_ty: matched,
            reachable,
            covering_arms,
        })
    }

    fn check_rat_lit_or(
        &mut self,
        arena: &mut TypeArena,
        arm_idx: usize,
        rats: Vec<Rat>,
        guarded: bool,
    ) -> Result<ArmCheckOutcome, TypeRefusal> {
        let mut prev_arms: Vec<usize> = Vec::new();
        let mut any_fresh = false;
        for r in &rats {
            if let Some(&prev) = self.unguarded_rat_arms.get(r) {
                prev_arms.push(prev);
            } else {
                any_fresh = true;
            }
        }
        if !any_fresh {
            prev_arms.sort_unstable();
            prev_arms.dedup();
            return Ok(ArmCheckOutcome {
                matched_ty: arena.never,
                reachable: false,
                covering_arms: prev_arms,
            });
        }
        let rem = self.remaining_type(arena);
        let matched = narrow_union_type(arena, rem, arena.rat_ty)?;
        let reachable = matched != arena.never;
        if reachable && !guarded {
            for r in rats {
                if !self.unguarded_rat_arms.contains_key(&r) {
                    self.covered_rats.push(r.clone());
                    self.unguarded_rat_arms.insert(r, arm_idx);
                }
            }
        }
        let covering_arms = if reachable {
            Vec::new()
        } else {
            self.find_covering_arms(arena, arena.rat_ty)
        };
        Ok(ArmCheckOutcome {
            matched_ty: matched,
            reachable,
            covering_arms,
        })
    }

    fn record_or_lits(
        &mut self,
        arena: &TypeArena,
        pats: &PatArena,
        arm_idx: usize,
        pat: PatIdx,
        matched_ty: TypeId,
    ) {
        let carriers = arena.carriers(matched_ty);
        let (strs, rats) = collect_top_or_lits(pats, pat);
        if carriers.contains(Carrier::Utf8String) {
            for sym in strs {
                self.covered_strs.insert(sym);
                self.unguarded_str_arms.entry(sym).or_insert(arm_idx);
            }
        }
        if carriers.contains(Carrier::Rat) {
            for r in rats {
                if !self.unguarded_rat_arms.contains_key(&r) {
                    self.covered_rats.push(r.clone());
                    self.unguarded_rat_arms.insert(r, arm_idx);
                }
            }
        }
    }

    fn find_covering_arms(&self, arena: &mut TypeArena, accept_ty: TypeId) -> Vec<usize> {
        let mut out = Vec::new();
        let base_hit = intersect_branch_structural(arena, self.scrutinee, accept_ty);
        if base_hit == arena.never {
            return out;
        }
        for &(idx, cov) in &self.unguarded_covers {
            let hit = intersect_branch_structural(arena, base_hit, cov);
            if hit != arena.never && !EmptyEngine::new(arena).is_empty(hit).unwrap_or(true) {
                out.push(idx);
            }
        }
        out
    }
}
