//! Coinductive assumption stack, sound Tarjan-SCC provisional memoization, and
//! deterministic work budget for recursive `mu`-type emptiness and subtyping
//! inside [`crate::empty::EmptyEngine`].

use zed_hash::FastHashMap;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::CarrierMask;
use crate::dnf::{normalize_conj_diff_dnf, normalize_diff_dnf, normalize_dnf};
use crate::empty::{EmptyGoal, MemoKey};
use crate::empty_fast::{quick_empty_check, quick_subtype_pair};
use crate::error::TypeRefusal;

/// Default polynomial step budget for recursive coinductive unfolding/hypotheses
/// per root query on [`crate::empty::EmptyEngine`].
pub const DEFAULT_COIND_STEP_BUDGET: usize = 65_536;

/// Canonical coinductive goal key unifying `Empty(ty)`, `Subtype(sub, sup)`,
/// and normalized `ConjDiff(pos, neg)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CoindKey {
    Empty(TypeId),
    Subtype(TypeId, TypeId),
    ConjDiff {
        pos: Box<[TypeId]>,
        neg: Box<[TypeId]>,
    },
}

/// Outcome of inspecting a [`CoindKey`] against the memo tables and active
/// coinductive hypothesis stack.
pub(crate) enum CoindLookup {
    /// Already decided (either unconditionally memoized or coinductively discharged).
    Resolved(bool),
    /// Pushed onto the active hypothesis stack; caller must schedule `PopCoind`.
    Pushed,
    /// Not recursive (`!contains_mu`); proceed without pushing a coinductive frame.
    NonRecursive,
}

#[derive(Debug)]
struct ActiveHyp {
    key: CoindKey,
    guard_depth: usize,
    fn_depth: usize,
    neg_depth: usize,
    /// Outermost active stack index (`< my_idx`) relied on via coinduction.
    min_dep_idx: usize,
    /// Inner keys proved `true` conditioned only on this frame or frames inside it.
    provisional_true: Vec<CoindKey>,
}

type ConjDiffKey = (Box<[TypeId]>, Box<[TypeId]>);

/// Per-engine coinductive state and memo tables for `Mu`-bearing queries.
#[derive(Debug)]
pub(crate) struct CoindState {
    pub empty_memo: FastHashMap<TypeId, bool>,
    pub sub_memo: FastHashMap<(TypeId, TypeId), bool>,
    pub conj_memo: FastHashMap<ConjDiffKey, bool>,
    active_stack: Vec<ActiveHyp>,
    active_index: FastHashMap<CoindKey, usize>,
    pub guard_depth: usize,
    pub fn_depth: usize,
    max_steps: usize,
    remaining_steps: usize,
}

impl CoindState {
    pub(crate) fn new(max_steps: usize) -> Self {
        Self {
            empty_memo: FastHashMap::default(),
            sub_memo: FastHashMap::default(),
            conj_memo: FastHashMap::default(),
            active_stack: Vec::new(),
            active_index: FastHashMap::default(),
            guard_depth: 0,
            fn_depth: 0,
            max_steps,
            remaining_steps: max_steps,
        }
    }

    pub(crate) fn reset_query(&mut self) {
        self.active_stack.clear();
        self.active_index.clear();
        self.guard_depth = 0;
        self.fn_depth = 0;
        self.remaining_steps = self.max_steps;
    }

    pub(crate) fn has_active_hyps(&self) -> bool {
        !self.active_stack.is_empty()
    }

    /// Looks up `key` in memo tables and the active coinductive hypothesis stack.
    ///
    /// If `key` is already active strictly beneath a constructor guard at the
    /// same negation polarity (`neg_depth`), discharges it coinductively as
    /// `Ok(CoindLookup::Resolved(true))` and records the dependency index so
    /// provisional results never poison global memo tables.
    pub(crate) fn enter(
        &mut self,
        arena: &TypeArena,
        key: CoindKey,
        neg_depth: usize,
    ) -> Result<CoindLookup, TypeRefusal> {
        if let Some(cached) = self.get_memo(&key) {
            return Ok(CoindLookup::Resolved(cached));
        }
        if !key_contains_mu(arena, &key) {
            return Ok(CoindLookup::NonRecursive);
        }
        if let Some(&hit_idx) = self.active_index.get(&key) {
            let hyp = &self.active_stack[hit_idx];
            if self.guard_depth > hyp.guard_depth && neg_depth == hyp.neg_depth {
                let pure_empty = match &key {
                    CoindKey::Empty(_) => true,
                    CoindKey::ConjDiff { neg, .. } => neg.is_empty(),
                    CoindKey::Subtype(_, _) => false,
                };
                let verdict = !(pure_empty && self.fn_depth > hyp.fn_depth);
                if let Some(top) = self.active_stack.last_mut() {
                    top.min_dep_idx = top.min_dep_idx.min(hit_idx);
                }
                return Ok(CoindLookup::Resolved(verdict));
            }
            return Err(TypeRefusal::recursive_budget_exceeded(
                "unguarded or non-monotone coinductive cycle",
            ));
        }
        if self.remaining_steps == 0 {
            return Err(TypeRefusal::recursive_budget_exceeded(format!(
                "recursive emptiness/subtyping exceeded {} coinductive steps",
                self.max_steps
            )));
        }
        self.remaining_steps -= 1;
        let idx = self.active_stack.len();
        self.active_index.insert(key.clone(), idx);
        self.active_stack.push(ActiveHyp {
            key,
            guard_depth: self.guard_depth,
            fn_depth: self.fn_depth,
            neg_depth,
            min_dep_idx: usize::MAX,
            provisional_true: Vec::new(),
        });
        Ok(CoindLookup::Pushed)
    }

    /// Pops the topmost active coinductive hypothesis after its subgoal produces
    /// `val`, soundly committing closed SCC verdicts to memo tables while
    /// discarding any provisional hypotheses when a parent fails.
    pub(crate) fn pop(&mut self, val: bool, saw_conservative: bool) {
        let Some(frame) = self.active_stack.pop() else {
            return;
        };
        let my_idx = self.active_stack.len();
        self.active_index.remove(&frame.key);

        if val {
            if frame.min_dep_idx >= my_idx {
                self.insert_memo(frame.key, true);
                for prov in frame.provisional_true {
                    self.insert_memo(prov, true);
                }
            } else if let Some(parent) = self.active_stack.last_mut() {
                parent.min_dep_idx = parent.min_dep_idx.min(frame.min_dep_idx);
                parent.provisional_true.push(frame.key);
                parent.provisional_true.extend(frame.provisional_true);
            }
        } else {
            // Discard `frame.provisional_true`: inner branches that only
            // succeeded assuming `frame` are invalidated when `frame` is false.
            // If `frame` itself depended on an ancestor `< my_idx` (e.g. via a
            // closure-cycle `false` verdict or negated provisional hit), do NOT
            // commit `false` globally and propagate `min_dep_idx` up to `parent`.
            if frame.min_dep_idx < my_idx {
                if let Some(parent) = self.active_stack.last_mut() {
                    parent.min_dep_idx = parent.min_dep_idx.min(frame.min_dep_idx);
                }
            } else if !saw_conservative {
                self.insert_memo(frame.key, false);
            }
        }
    }

    pub(crate) fn record_non_coind(&mut self, key: CoindKey, val: bool, saw_conservative: bool) {
        if !val && saw_conservative {
            return;
        }
        // Only commit non-coinductive memo entries when no outer coinductive
        // frame could have tainted them via a descendant hit.
        if self.active_stack.is_empty() {
            self.insert_memo(key, val);
        }
    }

    fn get_memo(&self, key: &CoindKey) -> Option<bool> {
        match key {
            CoindKey::Empty(ty) => self.empty_memo.get(ty).copied(),
            CoindKey::Subtype(sub, sup) => self.sub_memo.get(&(*sub, *sup)).copied(),
            CoindKey::ConjDiff { pos, neg } => {
                self.conj_memo.get(&(pos.clone(), neg.clone())).copied()
            }
        }
    }

    fn insert_memo(&mut self, key: CoindKey, val: bool) {
        match key {
            CoindKey::Empty(ty) => {
                self.empty_memo.insert(ty, val);
            }
            CoindKey::Subtype(sub, sup) => {
                self.sub_memo.insert((sub, sup), val);
            }
            CoindKey::ConjDiff { pos, neg } => {
                self.conj_memo.insert((pos, neg), val);
            }
        }
    }
}

/// Canonicalizes `(⋂ pos) \ (⋃ neg)` into an immediate boolean (if trivially
/// empty) or a canonical [`CoindKey`] (`Empty`, `Subtype`, or sorted `ConjDiff`).
pub(crate) enum CanonConjDiff {
    TriviallyEmpty,
    Key(CoindKey),
}

pub(crate) fn canonicalize_conj_diff(
    arena: &TypeArena,
    mut pos: Vec<TypeId>,
    mut neg: Vec<TypeId>,
) -> CanonConjDiff {
    if pos.contains(&arena.never) || neg.contains(&arena.any) {
        return CanonConjDiff::TriviallyEmpty;
    }
    pos.retain(|&p| p != arena.any);
    neg.retain(|&n| n != arena.never);
    pos.sort_unstable();
    pos.dedup();
    neg.sort_unstable();
    neg.dedup();
    for &p in &pos {
        if neg.binary_search(&p).is_ok() {
            return CanonConjDiff::TriviallyEmpty;
        }
    }
    if pos.len() == 1 && neg.is_empty() {
        return CanonConjDiff::Key(CoindKey::Empty(pos[0]));
    }
    if pos.len() == 1 && neg.len() == 1 {
        return CanonConjDiff::Key(CoindKey::Subtype(pos[0], neg[0]));
    }
    CanonConjDiff::Key(CoindKey::ConjDiff {
        pos: pos.into_boxed_slice(),
        neg: neg.into_boxed_slice(),
    })
}

fn key_contains_mu(arena: &TypeArena, key: &CoindKey) -> bool {
    match key {
        CoindKey::Empty(ty) => arena.contains_mu(*ty),
        CoindKey::Subtype(sub, sup) => arena.contains_mu(*sub) || arena.contains_mu(*sup),
        CoindKey::ConjDiff { pos, neg } => {
            pos.iter().any(|&id| arena.contains_mu(id))
                || neg.iter().any(|&id| arena.contains_mu(id))
        }
    }
}

pub(crate) fn step_empty_type_goal(
    arena: &TypeArena,
    coind: &mut CoindState,
    neg_depth: usize,
    ty: TypeId,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if ty == arena.never {
        vals.push(true);
        return Ok(());
    }
    if ty == arena.any {
        vals.push(false);
        return Ok(());
    }
    if let Some(&cached) = coind.empty_memo.get(&ty) {
        vals.push(cached);
        return Ok(());
    }
    if let Some(quick) = quick_empty_check(arena, ty) {
        if !coind.has_active_hyps() {
            coind.empty_memo.insert(ty, quick);
        }
        vals.push(quick);
        return Ok(());
    }
    let pushed = match coind.enter(arena, CoindKey::Empty(ty), neg_depth)? {
        CoindLookup::Resolved(b) => {
            vals.push(b);
            return Ok(());
        }
        CoindLookup::Pushed => true,
        CoindLookup::NonRecursive => false,
    };
    let dnf = normalize_dnf(arena, ty)?;
    stack.push(if pushed {
        EmptyGoal::PopCoind
    } else {
        EmptyGoal::RecordMemo(MemoKey::Empty(ty))
    });
    stack.push(EmptyGoal::Dnf(Box::new(dnf)));
    Ok(())
}

pub(crate) fn step_subtype_goal(
    arena: &TypeArena,
    coind: &mut CoindState,
    neg_depth: usize,
    sub: TypeId,
    sup: TypeId,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if let Some(fast) = try_fast_subtype(arena, coind, sub, sup) {
        vals.push(fast);
        return Ok(());
    }
    let pushed = match coind.enter(arena, CoindKey::Subtype(sub, sup), neg_depth)? {
        CoindLookup::Resolved(b) => {
            vals.push(b);
            return Ok(());
        }
        CoindLookup::Pushed => true,
        CoindLookup::NonRecursive => false,
    };
    if !arena.carriers(sub).intersects(arena.carriers(sup)) {
        stack.push(if pushed {
            EmptyGoal::PopCoind
        } else {
            EmptyGoal::RecordMemo(MemoKey::Subtype(sub, sup))
        });
        stack.push(EmptyGoal::EmptyType(sub));
        return Ok(());
    }
    if let Some(TypeNode::Inter(members)) = arena.get(sup) {
        let pending: Vec<EmptyGoal> = members
            .iter()
            .rev()
            .map(|&m| EmptyGoal::Subtype(sub, m))
            .collect();
        if pushed {
            stack.push(EmptyGoal::PopCoind);
        }
        if pending.is_empty() {
            vals.push(true);
        } else {
            stack.push(EmptyGoal::All {
                pending,
                memo: (!pushed).then_some(MemoKey::Subtype(sub, sup)),
            });
        }
        return Ok(());
    }
    let dnf = normalize_diff_dnf(arena, sub, sup)?;
    stack.push(if pushed {
        EmptyGoal::PopCoind
    } else {
        EmptyGoal::RecordMemo(MemoKey::Subtype(sub, sup))
    });
    stack.push(EmptyGoal::Dnf(Box::new(dnf)));
    Ok(())
}

fn try_fast_subtype(
    arena: &TypeArena,
    coind: &mut CoindState,
    sub: TypeId,
    sup: TypeId,
) -> Option<bool> {
    if sub == sup || sub == arena.never || sup == arena.any {
        return Some(true);
    }
    if let Some(&cached) = coind.sub_memo.get(&(sub, sup)) {
        return Some(cached);
    }
    if arena.get(sub).is_none() || arena.get(sup).is_none() {
        return Some(false);
    }
    if arena.carriers(sub).diff(arena.full_carriers(sup)) == CarrierMask::EMPTY {
        if !coind.has_active_hyps() {
            coind.sub_memo.insert((sub, sup), true);
        }
        return Some(true);
    }
    if let Some(quick) = quick_subtype_pair(arena, sub, sup) {
        if !coind.has_active_hyps() {
            coind.sub_memo.insert((sub, sup), quick);
        }
        return Some(quick);
    }
    None
}

pub(crate) fn step_conj_diff_goal(
    arena: &TypeArena,
    coind: &mut CoindState,
    neg_depth: usize,
    pos: Vec<TypeId>,
    neg: Vec<TypeId>,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    let (pos_s, neg_s) = match canonicalize_conj_diff(arena, pos, neg) {
        CanonConjDiff::TriviallyEmpty => {
            vals.push(true);
            return Ok(());
        }
        CanonConjDiff::Key(CoindKey::Empty(ty)) => {
            stack.push(EmptyGoal::EmptyType(ty));
            return Ok(());
        }
        CanonConjDiff::Key(CoindKey::Subtype(sub, sup)) => {
            stack.push(EmptyGoal::Subtype(sub, sup));
            return Ok(());
        }
        CanonConjDiff::Key(CoindKey::ConjDiff { pos, neg }) => (pos, neg),
    };
    let key = CoindKey::ConjDiff {
        pos: pos_s.clone(),
        neg: neg_s.clone(),
    };
    let pushed = match coind.enter(arena, key, neg_depth)? {
        CoindLookup::Resolved(b) => {
            vals.push(b);
            return Ok(());
        }
        CoindLookup::Pushed => true,
        CoindLookup::NonRecursive => false,
    };
    let dnf = normalize_conj_diff_dnf(arena, &pos_s, &neg_s)?;
    if pushed {
        stack.push(EmptyGoal::PopCoind);
    }
    stack.push(EmptyGoal::Dnf(Box::new(dnf)));
    Ok(())
}
