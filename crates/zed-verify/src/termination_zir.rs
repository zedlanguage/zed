//! Independent ZIR-bound verification entry point for [`TerminationCert`]
//! (`design/05-02 §4.1–§4.4`) and `O(V log V)` Euler-tour guard timelines.

use std::collections::BTreeMap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::ZirModule;

use crate::linear::{LinearIneq, LinearTerm};
use crate::termination::{TerminationCert, TerminationVerifyError, VerifiedTerminationReport};
use crate::termination_zir_arith::{ForbiddenIntervals, ForbiddenUndo};

/// Independently verifies `cert` AND binds every member, call edge, allocation
/// flag, loop/combinator claim, structural subterm claim, and Farkas premise
/// directly against `module`.
///
/// # Errors
/// Returns [`TerminationVerifyError`] on any invalid certificate obligation or
/// any discrepancy between `cert` and `module`.
pub fn verify_termination_cert_against_zir(
    cert: &TerminationCert,
    module: &ZirModule,
    interner: &Interner,
) -> Result<VerifiedTerminationReport, TerminationVerifyError> {
    crate::termination_zir_ctx::verify_termination_cert_against_zir(cert, module, interner)
}

/// Single branch condition attached to a node in [`GuardTree`].
pub(crate) enum GuardStep {
    Root,
    Ineq(LinearIneq),
    Neq(u32, Int),
}

/// `O(V)` parent-to-child guard context tree avoiding per-branch guard cloning.
pub(crate) struct GuardTree {
    pub(crate) steps: Vec<GuardStep>,
    pub(crate) children: Vec<Vec<u32>>,
}

impl Default for GuardTree {
    fn default() -> Self {
        Self {
            steps: vec![GuardStep::Root],
            children: vec![Vec::new()],
        }
    }
}

impl GuardTree {
    pub(crate) fn push_branch(
        &mut self,
        parent: u32,
        ineq: Option<LinearIneq>,
        neq: Option<(u32, Int)>,
    ) -> u32 {
        let mut cur = parent;
        if let Some(g) = ineq {
            cur = self.push_step(cur, GuardStep::Ineq(g));
        }
        if let Some((v, t)) = neq {
            cur = self.push_step(cur, GuardStep::Neq(v, t));
        }
        cur
    }

    fn push_step(&mut self, parent: u32, step: GuardStep) -> u32 {
        let id = self.steps.len() as u32;
        self.steps.push(step);
        self.children.push(Vec::new());
        if let Some(ch) = self.children.get_mut(parent as usize) {
            ch.push(id);
        }
        id
    }
}

/// `O(V log V)` Euler-tour timeline for querying tightened `(lb, ub)` at any `guard_ctx`.
pub(crate) struct BoundTimeline {
    enter_time: Vec<u32>,
    base_lo: BTreeMap<u32, Int>,
    base_hi: BTreeMap<u32, Int>,
    lb_events: FastHashMap<u32, Vec<(u32, Option<Int>)>>,
    ub_events: FastHashMap<u32, Vec<(u32, Option<Int>)>>,
}

enum RawUndo {
    None,
    Lb(u32, Option<Int>),
    Ub(u32, Option<Int>),
    Neq(u32, Option<ForbiddenUndo>),
}

enum BoundDfsTask {
    Enter(u32),
    Exit {
        raw: RawUndo,
        lb_prev: Option<(u32, Option<Int>)>,
        ub_prev: Option<(u32, Option<Int>)>,
    },
}

#[derive(Default)]
struct BoundDfsState {
    raw_lb: FastHashMap<u32, Int>,
    raw_ub: FastHashMap<u32, Int>,
    forbidden: FastHashMap<u32, ForbiddenIntervals>,
}

impl BoundDfsState {
    fn eff_lb(&self, var: u32, base_lo: &BTreeMap<u32, Int>) -> Option<Int> {
        let raw = self.raw_lb.get(&var).or_else(|| base_lo.get(&var))?;
        Some(
            self.forbidden
                .get(&var)
                .map_or_else(|| raw.clone(), |f| f.tightest_lb(raw)),
        )
    }

    fn eff_ub(&self, var: u32, base_hi: &BTreeMap<u32, Int>) -> Option<Int> {
        let raw = self.raw_ub.get(&var).or_else(|| base_hi.get(&var))?;
        Some(
            self.forbidden
                .get(&var)
                .map_or_else(|| raw.clone(), |f| f.tightest_ub(raw)),
        )
    }

    fn apply_step(
        &mut self,
        step: &GuardStep,
        base_lo: &BTreeMap<u32, Int>,
        base_hi: &BTreeMap<u32, Int>,
    ) -> (Option<u32>, RawUndo) {
        match step {
            GuardStep::Ineq(g) => match g.terms.as_slice() {
                [t] if t.coeff == Int::from(-1) => {
                    let (v, cand) = (t.var, g.bound.neg());
                    let old = self.raw_lb.get(&v).cloned();
                    if old
                        .as_ref()
                        .or_else(|| base_lo.get(&v))
                        .is_none_or(|c| cand > *c)
                    {
                        self.raw_lb.insert(v, cand);
                    }
                    (Some(v), RawUndo::Lb(v, old))
                }
                [t] if t.coeff == Int::one() => {
                    let (v, cand) = (t.var, g.bound.clone());
                    let old = self.raw_ub.get(&v).cloned();
                    if old
                        .as_ref()
                        .or_else(|| base_hi.get(&v))
                        .is_none_or(|c| cand < *c)
                    {
                        self.raw_ub.insert(v, cand);
                    }
                    (Some(v), RawUndo::Ub(v, old))
                }
                _ => (None, RawUndo::None),
            },
            GuardStep::Neq(v, target) => {
                let fu = self.forbidden.entry(*v).or_default().insert(target.clone());
                (Some(*v), RawUndo::Neq(*v, fu))
            }
            GuardStep::Root => (None, RawUndo::None),
        }
    }

    fn undo_step(&mut self, raw: RawUndo) {
        match raw {
            RawUndo::Lb(v, Some(old)) => {
                self.raw_lb.insert(v, old);
            }
            RawUndo::Lb(v, None) => {
                self.raw_lb.remove(&v);
            }
            RawUndo::Ub(v, Some(old)) => {
                self.raw_ub.insert(v, old);
            }
            RawUndo::Ub(v, None) => {
                self.raw_ub.remove(&v);
            }
            RawUndo::Neq(v, Some(fu)) => {
                if let Some(f) = self.forbidden.get_mut(&v) {
                    f.undo(fu);
                }
            }
            RawUndo::None | RawUndo::Neq(_, None) => {}
        }
    }
}

impl BoundTimeline {
    pub(crate) fn build(
        tree: &GuardTree,
        member_lo: &BTreeMap<u32, Int>,
        member_hi: &BTreeMap<u32, Int>,
    ) -> Self {
        let mut enter_time = vec![0u32; tree.steps.len()];
        let mut lb_events: FastHashMap<u32, Vec<(u32, Option<Int>)>> = FastHashMap::default();
        let mut ub_events: FastHashMap<u32, Vec<(u32, Option<Int>)>> = FastHashMap::default();
        let mut dfs = BoundDfsState::default();
        let (mut clock, mut stack) = (0u32, vec![BoundDfsTask::Enter(0)]);
        while let Some(task) = stack.pop() {
            clock += 1;
            match task {
                BoundDfsTask::Enter(u) => {
                    let ui = u as usize;
                    enter_time[ui] = clock;
                    let pre_var = match &tree.steps[ui] {
                        GuardStep::Ineq(g) => g.terms.first().map(|t| t.var),
                        GuardStep::Neq(v, _) => Some(*v),
                        GuardStep::Root => None,
                    };
                    let prev_b =
                        pre_var.map(|v| (dfs.eff_lb(v, member_lo), dfs.eff_ub(v, member_hi)));
                    let (touched, raw) = dfs.apply_step(&tree.steps[ui], member_lo, member_hi);
                    let (mut lb_prev, mut ub_prev) = (None, None);
                    if let (Some(v), Some((plb, pub_b))) = (touched, prev_b) {
                        let (nlb, nub) = (dfs.eff_lb(v, member_lo), dfs.eff_ub(v, member_hi));
                        if nlb != plb {
                            lb_events.entry(v).or_default().push((clock, nlb));
                            lb_prev = Some((v, plb));
                        }
                        if nub != pub_b {
                            ub_events.entry(v).or_default().push((clock, nub));
                            ub_prev = Some((v, pub_b));
                        }
                    }
                    stack.push(BoundDfsTask::Exit {
                        raw,
                        lb_prev,
                        ub_prev,
                    });
                    stack.extend(
                        tree.children[ui]
                            .iter()
                            .rev()
                            .copied()
                            .map(BoundDfsTask::Enter),
                    );
                }
                BoundDfsTask::Exit {
                    raw,
                    lb_prev,
                    ub_prev,
                } => {
                    dfs.undo_step(raw);
                    if let Some((v, plb)) = lb_prev {
                        lb_events.entry(v).or_default().push((clock, plb));
                    }
                    if let Some((v, pub_b)) = ub_prev {
                        ub_events.entry(v).or_default().push((clock, pub_b));
                    }
                }
            }
        }
        Self {
            enter_time,
            base_lo: member_lo.clone(),
            base_hi: member_hi.clone(),
            lb_events,
            ub_events,
        }
    }

    pub(crate) fn lb(&self, ctx: u32, var: u32) -> Option<&Int> {
        let t = *self.enter_time.get(ctx as usize)?;
        if let Some(evs) = self.lb_events.get(&var)
            && let Some(i) = evs.partition_point(|(ev_t, _)| *ev_t <= t).checked_sub(1)
        {
            return evs[i].1.as_ref();
        }
        self.base_lo.get(&var)
    }

    pub(crate) fn ub(&self, ctx: u32, var: u32) -> Option<&Int> {
        let t = *self.enter_time.get(ctx as usize)?;
        if let Some(evs) = self.ub_events.get(&var)
            && let Some(i) = evs.partition_point(|(ev_t, _)| *ev_t <= t).checked_sub(1)
        {
            return evs[i].1.as_ref();
        }
        self.base_hi.get(&var)
    }
}

/// `O(V)` Euler-tour timeline for querying explicit and implicit guard entailment at any `guard_ctx`.
pub(crate) struct GuardTimeline {
    enter_time: Vec<u32>,
    explicit_best: FastHashMap<Vec<LinearTerm>, Vec<(u32, Option<Int>)>>,
    neq_active: FastHashMap<u32, FastHashMap<Int, Vec<(u32, bool)>>>,
}

enum GuardExitUndo {
    None,
    Ineq(Vec<LinearTerm>, Option<Int>),
    Neq(u32, Int),
}

enum GuardDfsTask {
    Enter(u32),
    Exit(GuardExitUndo),
}

impl GuardTimeline {
    pub(crate) fn build(tree: &GuardTree) -> Self {
        let mut tl = Self {
            enter_time: vec![0u32; tree.steps.len()],
            explicit_best: FastHashMap::default(),
            neq_active: FastHashMap::default(),
        };
        let mut cur_best: FastHashMap<Vec<LinearTerm>, Int> = FastHashMap::default();
        let mut cur_neq: FastHashSet<(u32, Int)> = FastHashSet::default();
        let (mut clock, mut stack) = (0u32, vec![GuardDfsTask::Enter(0)]);
        while let Some(task) = stack.pop() {
            clock += 1;
            match task {
                GuardDfsTask::Enter(u) => {
                    let ui = u as usize;
                    tl.enter_time[ui] = clock;
                    let undo = tl.enter_step(&tree.steps[ui], clock, &mut cur_best, &mut cur_neq);
                    stack.push(GuardDfsTask::Exit(undo));
                    stack.extend(
                        tree.children[ui]
                            .iter()
                            .rev()
                            .copied()
                            .map(GuardDfsTask::Enter),
                    );
                }
                GuardDfsTask::Exit(undo) => tl.exit_step(undo, clock, &mut cur_best, &mut cur_neq),
            }
        }
        tl
    }

    fn enter_step(
        &mut self,
        step: &GuardStep,
        clock: u32,
        cur_best: &mut FastHashMap<Vec<LinearTerm>, Int>,
        cur_neq: &mut FastHashSet<(u32, Int)>,
    ) -> GuardExitUndo {
        match step {
            GuardStep::Ineq(g) => {
                let prev = cur_best.get(&g.terms).cloned();
                if prev.as_ref().is_none_or(|b| g.bound < *b) {
                    cur_best.insert(g.terms.clone(), g.bound.clone());
                    self.explicit_best
                        .entry(g.terms.clone())
                        .or_default()
                        .push((clock, Some(g.bound.clone())));
                    GuardExitUndo::Ineq(g.terms.clone(), prev)
                } else {
                    GuardExitUndo::None
                }
            }
            GuardStep::Neq(v, target) => {
                if cur_neq.insert((*v, target.clone())) {
                    self.neq_active
                        .entry(*v)
                        .or_default()
                        .entry(target.clone())
                        .or_default()
                        .push((clock, true));
                    GuardExitUndo::Neq(*v, target.clone())
                } else {
                    GuardExitUndo::None
                }
            }
            GuardStep::Root => GuardExitUndo::None,
        }
    }

    fn exit_step(
        &mut self,
        undo: GuardExitUndo,
        clock: u32,
        cur_best: &mut FastHashMap<Vec<LinearTerm>, Int>,
        cur_neq: &mut FastHashSet<(u32, Int)>,
    ) {
        match undo {
            GuardExitUndo::Ineq(terms, prev) => {
                match &prev {
                    Some(b) => {
                        cur_best.insert(terms.clone(), b.clone());
                    }
                    None => {
                        cur_best.remove(&terms);
                    }
                }
                self.explicit_best
                    .entry(terms)
                    .or_default()
                    .push((clock, prev));
            }
            GuardExitUndo::Neq(v, target) => {
                cur_neq.remove(&(v, target.clone()));
                self.neq_active
                    .entry(v)
                    .or_default()
                    .entry(target)
                    .or_default()
                    .push((clock, false));
            }
            GuardExitUndo::None => {}
        }
    }

    pub(crate) fn explicit_entails(&self, ctx: u32, terms: &[LinearTerm], bound: &Int) -> bool {
        let Some(&t) = self.enter_time.get(ctx as usize) else {
            return false;
        };
        let Some(evs) = self.explicit_best.get(terms) else {
            return false;
        };
        evs.partition_point(|(ev_t, _)| *ev_t <= t)
            .checked_sub(1)
            .and_then(|i| evs[i].1.as_ref())
            .is_some_and(|b| b <= bound)
    }

    fn neq_contains(&self, ctx: u32, var: u32, target: &Int) -> bool {
        let Some(&t) = self.enter_time.get(ctx as usize) else {
            return false;
        };
        let Some(evs) = self.neq_active.get(&var).and_then(|m| m.get(target)) else {
            return false;
        };
        evs.partition_point(|(ev_t, _)| *ev_t <= t)
            .checked_sub(1)
            .is_some_and(|i| evs[i].1)
    }

    pub(crate) fn full_entails(
        &self,
        ctx: u32,
        terms: &[LinearTerm],
        bound: &Int,
        lo: &BTreeMap<u32, Int>,
        hi: &BTreeMap<u32, Int>,
    ) -> bool {
        if self.explicit_entails(ctx, terms, bound) {
            return true;
        }
        let [t] = terms else {
            return false;
        };
        if t.coeff == Int::from(-1) {
            let Some(lo0) = lo.get(&t.var) else {
                return false;
            };
            let imp = if self.neq_contains(ctx, t.var, lo0) {
                lo0.add(&Int::one()).neg()
            } else {
                lo0.neg()
            };
            imp <= *bound
        } else if t.coeff == Int::one() {
            let Some(hi0) = hi.get(&t.var) else {
                return false;
            };
            let imp = if self.neq_contains(ctx, t.var, hi0) {
                hi0.sub(&Int::one())
            } else {
                hi0.clone()
            };
            imp <= *bound
        } else {
            false
        }
    }
}
