//! Coinductive assumption stack, sound Tarjan-SCC provisional memoization,
//! active subsumption, and structural polynomial boundary enforcement for
//! recursive `mu`-type emptiness and subtyping inside [`crate::empty::EmptyEngine`].

use zed_hash::FastHashMap;

use crate::arena::{TypeArena, TypeId, TypeNode};
pub(crate) use crate::empty_mu_steps::{
    step_conj_diff_goal, step_empty_type_goal, step_subtype_goal,
};
use crate::error::TypeRefusal;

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
    /// Outermost active stack index (`< my_idx`) relied on via a `true` coinductive hit.
    min_dep_idx: usize,
    /// Outermost active stack index (`< my_idx`) relied on via a closure-cycle `false` hit.
    min_false_dep_idx: usize,
    /// Start offset in `CoindState::provisional_true` for keys conditioned on this frame.
    provisional_base: usize,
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
    active_conj_indices: Vec<usize>,
    provisional_true: Vec<CoindKey>,
    pub guard_depth: usize,
    pub fn_depth: usize,
}

impl CoindState {
    pub(crate) fn new() -> Self {
        Self {
            empty_memo: FastHashMap::default(),
            sub_memo: FastHashMap::default(),
            conj_memo: FastHashMap::default(),
            active_stack: Vec::new(),
            active_index: FastHashMap::default(),
            active_conj_indices: Vec::new(),
            provisional_true: Vec::new(),
            guard_depth: 0,
            fn_depth: 0,
        }
    }

    pub(crate) fn reset_query(&mut self) {
        self.active_stack.clear();
        self.active_index.clear();
        self.active_conj_indices.clear();
        self.provisional_true.clear();
        self.guard_depth = 0;
        self.fn_depth = 0;
    }

    pub(crate) fn has_active_hyps(&self) -> bool {
        !self.active_stack.is_empty()
    }

    /// Looks up `key` in memo tables and the active coinductive hypothesis stack.
    ///
    /// Exact `Empty` (`O(|V|)`) and `Subtype` (`O(|V|^2)`) queries run without
    /// arbitrary step counters. Multi-way `ConjDiff` keys use active coinductive
    /// subsumption and structurally refuse moving/expanding `>= 3`-way recursive
    /// Boolean products (`design/04-01 §2.3 item 2`).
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
            return self.discharge_exact_hit(&key, hit_idx, neg_depth);
        }
        if let CoindKey::ConjDiff { ref pos, ref neg } = key {
            if let Some(hit_idx) = self.find_subsuming_hyp(pos, neg, neg_depth) {
                if let Some(top) = self.active_stack.last_mut() {
                    top.min_dep_idx = top.min_dep_idx.min(hit_idx);
                }
                return Ok(CoindLookup::Resolved(true));
            }
            check_poly_conj_diff(
                arena,
                pos,
                neg,
                &self.active_stack,
                &self.active_conj_indices,
            )?;
        }
        let idx = self.active_stack.len();
        if matches!(key, CoindKey::ConjDiff { .. }) {
            self.active_conj_indices.push(idx);
        }
        self.active_index.insert(key.clone(), idx);
        self.active_stack.push(ActiveHyp {
            key,
            guard_depth: self.guard_depth,
            fn_depth: self.fn_depth,
            neg_depth,
            min_dep_idx: usize::MAX,
            min_false_dep_idx: usize::MAX,
            provisional_base: self.provisional_true.len(),
        });
        Ok(CoindLookup::Pushed)
    }

    fn discharge_exact_hit(
        &mut self,
        key: &CoindKey,
        hit_idx: usize,
        neg_depth: usize,
    ) -> Result<CoindLookup, TypeRefusal> {
        let hyp = &self.active_stack[hit_idx];
        if self.guard_depth > hyp.guard_depth && neg_depth == hyp.neg_depth {
            let verdict = !(key_is_pure_empty(key) && self.fn_depth > hyp.fn_depth);
            if let Some(top) = self.active_stack.last_mut() {
                if verdict {
                    top.min_dep_idx = top.min_dep_idx.min(hit_idx);
                } else {
                    top.min_false_dep_idx = top.min_false_dep_idx.min(hit_idx);
                }
            }
            return Ok(CoindLookup::Resolved(verdict));
        }
        Err(TypeRefusal::recursive_budget_exceeded(
            "unguarded or non-monotone coinductive cycle",
        ))
    }

    fn find_subsuming_hyp(
        &self,
        pos: &[TypeId],
        neg: &[TypeId],
        neg_depth: usize,
    ) -> Option<usize> {
        let cur_pure = neg.is_empty();
        for &p in pos {
            if let Some(&idx) = self.active_index.get(&CoindKey::Empty(p)) {
                let hyp = &self.active_stack[idx];
                if self.guard_depth > hyp.guard_depth
                    && neg_depth == hyp.neg_depth
                    && self.fn_depth == hyp.fn_depth
                {
                    return Some(idx);
                }
            }
        }
        if pos.len().saturating_mul(neg.len()) <= 16 {
            for &p in pos {
                for &n in neg {
                    if let Some(&idx) = self.active_index.get(&CoindKey::Subtype(p, n)) {
                        let hyp = &self.active_stack[idx];
                        if self.guard_depth > hyp.guard_depth && neg_depth == hyp.neg_depth {
                            return Some(idx);
                        }
                    }
                }
            }
        }
        for &idx in &self.active_conj_indices {
            let hyp = &self.active_stack[idx];
            if self.guard_depth > hyp.guard_depth
                && neg_depth == hyp.neg_depth
                && let CoindKey::ConjDiff {
                    pos: hpos,
                    neg: hneg,
                } = &hyp.key
                && !((cur_pure || hneg.is_empty()) && self.fn_depth > hyp.fn_depth)
                && is_sorted_subset(hpos, pos)
                && is_sorted_subset(hneg, neg)
            {
                return Some(idx);
            }
        }
        None
    }

    /// Pops the topmost active coinductive hypothesis after its subgoal produces
    /// `val`, soundly committing closed SCC verdicts to memo tables while
    /// discarding provisional hypotheses whenever a frame fails or depends on
    /// an outer closure-cycle assumption.
    pub(crate) fn pop(&mut self, val: bool, saw_conservative: bool) {
        let Some(frame) = self.active_stack.pop() else {
            return;
        };
        let my_idx = self.active_stack.len();
        if self.active_conj_indices.last() == Some(&my_idx) {
            self.active_conj_indices.pop();
        }
        self.active_index.remove(&frame.key);

        let outer_false_dep = frame.min_false_dep_idx < my_idx;
        let outer_true_dep = frame.min_dep_idx < my_idx;
        if val {
            if !outer_true_dep && !outer_false_dep {
                self.insert_memo(frame.key, true);
                while self.provisional_true.len() > frame.provisional_base {
                    if let Some(prov) = self.provisional_true.pop() {
                        self.insert_memo(prov, true);
                    }
                }
            } else {
                if outer_false_dep {
                    self.provisional_true.truncate(frame.provisional_base);
                } else {
                    self.provisional_true.push(frame.key);
                }
                if let Some(parent) = self.active_stack.last_mut() {
                    if outer_true_dep {
                        parent.min_dep_idx = parent.min_dep_idx.min(frame.min_dep_idx);
                    }
                    if outer_false_dep {
                        parent.min_false_dep_idx =
                            parent.min_false_dep_idx.min(frame.min_false_dep_idx);
                    }
                }
            }
        } else {
            self.provisional_true.truncate(frame.provisional_base);
            if outer_true_dep || outer_false_dep {
                if let Some(parent) = self.active_stack.last_mut() {
                    if outer_true_dep {
                        parent.min_dep_idx = parent.min_dep_idx.min(frame.min_dep_idx);
                    }
                    if outer_false_dep {
                        parent.min_false_dep_idx =
                            parent.min_false_dep_idx.min(frame.min_false_dep_idx);
                    }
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

const fn key_is_pure_empty(key: &CoindKey) -> bool {
    match key {
        CoindKey::Empty(_) => true,
        CoindKey::ConjDiff { neg, .. } => neg.is_empty(),
        CoindKey::Subtype(_, _) => false,
    }
}

fn is_sorted_subset(sub: &[TypeId], sup: &[TypeId]) -> bool {
    if sub.len() > sup.len() {
        return false;
    }
    let mut j = 0usize;
    for &x in sub {
        while j < sup.len() && sup[j] < x {
            j += 1;
        }
        if j >= sup.len() || sup[j] != x {
            return false;
        }
        j += 1;
    }
    true
}

fn count_mu_heads(arena: &TypeArena, ids: &[TypeId]) -> usize {
    ids.iter()
        .filter(|&&id| matches!(arena.get(id), Some(TypeNode::Mu { .. })))
        .count()
}

fn check_poly_conj_diff(
    arena: &TypeArena,
    pos: &[TypeId],
    neg: &[TypeId],
    active_stack: &[ActiveHyp],
    active_conj_indices: &[usize],
) -> Result<(), TypeRefusal> {
    let pos_mu = count_mu_heads(arena, pos);
    let neg_mu = count_mu_heads(arena, neg);
    if pos_mu < 3 && neg_mu < 3 && (pos_mu < 2 || neg_mu < 2) {
        return Ok(());
    }
    for &idx in active_conj_indices {
        if let CoindKey::ConjDiff {
            pos: hpos,
            neg: hneg,
        } = &active_stack[idx].key
        {
            let anc_pos_mu = count_mu_heads(arena, hpos);
            let anc_neg_mu = count_mu_heads(arena, hneg);
            let neg_grows = neg_mu >= 3 && anc_neg_mu >= 2 && hneg.as_ref() != neg;
            let pos_grows = pos_mu >= 3 && anc_pos_mu >= 2 && hpos.as_ref() != pos;
            let both_multi = pos_mu >= 2 && neg_mu >= 2 && anc_pos_mu >= 2 && anc_neg_mu >= 2;
            if neg_grows || pos_grows || both_multi {
                return Err(TypeRefusal::compound_dnf_cross_product(
                    "multi-way recursive Boolean product exceeds polynomial core",
                ));
            }
        }
    }
    Ok(())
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
