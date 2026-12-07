//! Coinductive `EmptyType`, `Subtype`, and `ConjDiff` worklist goal steppers
//! over [`crate::empty_mu::CoindState`].

use zed_hash::FastHashMap;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::CarrierMask;
use crate::dnf::{normalize_conj_diff_dnf, normalize_diff_dnf, normalize_dnf};
use crate::empty::{EmptyGoal, MemoKey};
use crate::empty_fast::{quick_empty_check, quick_subtype_pair};
use crate::empty_mu::{ActiveHyp, CoindKey, CoindLookup, CoindState, is_sorted_subset};
use crate::error::TypeRefusal;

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

fn invalid_mu_refusal() -> TypeRefusal {
    TypeRefusal::recursive_budget_exceeded("open or non-contractive recursive type")
}

pub(crate) fn step_empty_type_goal(
    arena: &TypeArena,
    coind: &mut CoindState,
    neg_depth: usize,
    ty: TypeId,
    stack: &mut Vec<EmptyGoal>,
    vals: &mut Vec<bool>,
) -> Result<(), TypeRefusal> {
    if arena.has_invalid_mu(ty) {
        return Err(invalid_mu_refusal());
    }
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
    if arena.has_invalid_mu(sub) || arena.has_invalid_mu(sup) {
        return Err(invalid_mu_refusal());
    }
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
    if pos.iter().any(|&p| arena.has_invalid_mu(p)) || neg.iter().any(|&n| arena.has_invalid_mu(n))
    {
        return Err(invalid_mu_refusal());
    }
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

/// Indexed coinductive hypothesis lookup and `O(1)` polynomial-boundary counters
/// for [`CoindState`].
#[derive(Debug, Default)]
pub(crate) struct HypIndex {
    conj_none: Vec<usize>,
    conj_one: FastHashMap<TypeId, Vec<usize>>,
    conj_pair: FastHashMap<(TypeId, TypeId), Vec<usize>>,
    sub_by_lhs: FastHashMap<TypeId, Vec<(TypeId, usize)>>,
    pos_multi: usize,
    neg_multi: usize,
    both_multi: usize,
    pos_multi_by_key: FastHashMap<Box<[TypeId]>, usize>,
    neg_multi_by_key: FastHashMap<Box<[TypeId]>, usize>,
}

impl HypIndex {
    pub(crate) fn clear(&mut self) {
        self.conj_none.clear();
        self.conj_one.clear();
        self.conj_pair.clear();
        self.sub_by_lhs.clear();
        self.pos_multi = 0;
        self.neg_multi = 0;
        self.both_multi = 0;
        self.pos_multi_by_key.clear();
        self.neg_multi_by_key.clear();
    }

    pub(crate) fn push(&mut self, key: &CoindKey, idx: usize, pos_mu_ge2: bool, neg_mu_ge2: bool) {
        match key {
            CoindKey::Empty(_) => {}
            CoindKey::Subtype(sub, sup) => {
                self.sub_by_lhs.entry(*sub).or_default().push((*sup, idx));
            }
            CoindKey::ConjDiff { pos, neg } => {
                match pos.as_ref() {
                    [] => self.conj_none.push(idx),
                    [a] => self.conj_one.entry(*a).or_default().push(idx),
                    [a, b, ..] => self.conj_pair.entry((*a, *b)).or_default().push(idx),
                }
                if pos_mu_ge2 {
                    self.pos_multi += 1;
                    *self.pos_multi_by_key.entry(pos.clone()).or_insert(0) += 1;
                }
                if neg_mu_ge2 {
                    self.neg_multi += 1;
                    *self.neg_multi_by_key.entry(neg.clone()).or_insert(0) += 1;
                }
                if pos_mu_ge2 && neg_mu_ge2 {
                    self.both_multi += 1;
                }
            }
        }
    }

    pub(crate) fn pop(
        &mut self,
        key: &CoindKey,
        my_idx: usize,
        pos_mu_ge2: bool,
        neg_mu_ge2: bool,
    ) {
        match key {
            CoindKey::Empty(_) => {}
            CoindKey::Subtype(sub, _) => {
                if let Some(bucket) = self.sub_by_lhs.get_mut(sub) {
                    if bucket.last().is_some_and(|&(_, i)| i == my_idx) {
                        bucket.pop();
                    }
                    if bucket.is_empty() {
                        self.sub_by_lhs.remove(sub);
                    }
                }
            }
            CoindKey::ConjDiff { pos, neg } => {
                match pos.as_ref() {
                    [] => {
                        if self.conj_none.last() == Some(&my_idx) {
                            self.conj_none.pop();
                        }
                    }
                    [a] => pop_bucket(&mut self.conj_one, a, my_idx),
                    [a, b, ..] => pop_bucket(&mut self.conj_pair, &(*a, *b), my_idx),
                }
                if pos_mu_ge2 {
                    self.pos_multi = self.pos_multi.saturating_sub(1);
                    dec_counter(&mut self.pos_multi_by_key, pos);
                }
                if neg_mu_ge2 {
                    self.neg_multi = self.neg_multi.saturating_sub(1);
                    dec_counter(&mut self.neg_multi_by_key, neg);
                }
                if pos_mu_ge2 && neg_mu_ge2 {
                    self.both_multi = self.both_multi.saturating_sub(1);
                }
            }
        }
    }

    pub(crate) fn check_poly(
        &self,
        pos_mu: usize,
        neg_mu: usize,
        pos: &[TypeId],
        neg: &[TypeId],
    ) -> Result<(), TypeRefusal> {
        let neg_grows =
            neg_mu >= 3 && self.neg_multi > self.neg_multi_by_key.get(neg).copied().unwrap_or(0);
        let pos_grows =
            pos_mu >= 3 && self.pos_multi > self.pos_multi_by_key.get(pos).copied().unwrap_or(0);
        let both = pos_mu >= 2 && neg_mu >= 2 && self.both_multi > 0;
        if neg_grows || pos_grows || both {
            return Err(TypeRefusal::compound_dnf_cross_product(
                "multi-way recursive Boolean product exceeds polynomial core",
            ));
        }
        Ok(())
    }

    /// Finds the smallest active hypothesis index subsuming `ConjDiff(pos, neg)`
    /// across `Subtype` and `ConjDiff` frames in `O(|pos|^2 + |hits|)` time.
    pub(crate) fn find_subsuming(
        &self,
        active_stack: &[ActiveHyp],
        guard_depth: usize,
        fn_depth: usize,
        pos: &[TypeId],
        neg: &[TypeId],
        neg_depth: usize,
    ) -> Option<usize> {
        let mut best: Option<usize> = None;
        for &p in pos {
            if let Some(subs) = self.sub_by_lhs.get(&p) {
                for &(sup, idx) in subs {
                    if best.is_some_and(|b| idx >= b) {
                        break;
                    }
                    let hyp = &active_stack[idx];
                    if guard_depth > hyp.guard_depth
                        && neg_depth == hyp.neg_depth
                        && neg.binary_search(&sup).is_ok()
                    {
                        best = Some(idx);
                        break;
                    }
                }
            }
        }
        let cur_pure = neg.is_empty();
        let mut check_bucket = |bucket: &[usize]| {
            for &idx in bucket {
                if best.is_some_and(|b| idx >= b) {
                    break;
                }
                let hyp = &active_stack[idx];
                if guard_depth > hyp.guard_depth
                    && neg_depth == hyp.neg_depth
                    && let CoindKey::ConjDiff {
                        pos: hpos,
                        neg: hneg,
                    } = &hyp.key
                    && !((cur_pure || hneg.is_empty()) && fn_depth > hyp.fn_depth)
                    && is_sorted_subset(hpos, pos)
                    && is_sorted_subset(hneg, neg)
                {
                    best = Some(idx);
                    break;
                }
            }
        };
        check_bucket(&self.conj_none);
        for (i, &a) in pos.iter().enumerate() {
            if let Some(bucket) = self.conj_one.get(&a) {
                check_bucket(bucket);
            }
            for &b in &pos[i + 1..] {
                if let Some(bucket) = self.conj_pair.get(&(a, b)) {
                    check_bucket(bucket);
                }
            }
        }
        best
    }
}

fn pop_bucket<K: Eq + std::hash::Hash>(map: &mut FastHashMap<K, Vec<usize>>, k: &K, my_idx: usize) {
    if let Some(bucket) = map.get_mut(k) {
        if bucket.last() == Some(&my_idx) {
            bucket.pop();
        }
        if bucket.is_empty() {
            map.remove(k);
        }
    }
}

fn dec_counter(map: &mut FastHashMap<Box<[TypeId]>, usize>, key: &[TypeId]) {
    let remove = match map.get_mut(key) {
        Some(cnt) if *cnt > 1 => {
            *cnt -= 1;
            false
        }
        Some(_) => true,
        None => false,
    };
    if remove {
        map.remove(key);
    }
}
