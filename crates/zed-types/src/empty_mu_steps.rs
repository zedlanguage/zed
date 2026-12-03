//! Coinductive `EmptyType`, `Subtype`, and `ConjDiff` worklist goal steppers
//! over [`crate::empty_mu::CoindState`].

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::CarrierMask;
use crate::dnf::{normalize_conj_diff_dnf, normalize_diff_dnf, normalize_dnf};
use crate::empty::{EmptyGoal, MemoKey};
use crate::empty_fast::{quick_empty_check, quick_subtype_pair};
use crate::empty_mu::{CoindKey, CoindLookup, CoindState};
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
