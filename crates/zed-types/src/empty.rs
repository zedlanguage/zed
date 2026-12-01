//! Iterative semantic emptiness decision procedure (`EmptyEngine`) with
//! explicit worklist stack (zero native recursion, zero `async` trampolines,
//! zero global caches).

use zed_hash::FastHashMap;
use zed_num::Int;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::CarrierMask;
use crate::dnf::{
    Dnf, normalize_conj_diff_dnf, normalize_diff_dnf, normalize_dnf, normalize_payload_dnf,
};
use crate::dnf_atom::PayloadExpr;
use crate::dnf_compound::CompoundDnf;
use crate::empty_coll::{ArrayPartitionState, schedule_array_clause, step_array_partition};
use crate::empty_fast::{
    int_set_is_empty, int_sub_bound_dnf, quick_empty_check, quick_subtype_pair,
};
use crate::empty_fn::{FnDisjState, FnWorkState, schedule_fn_clause, step_fn_disj, step_fn_work};
use crate::empty_map::schedule_map_clause;
use crate::empty_record::schedule_record_clause;
use crate::empty_set::{schedule_range_clause, schedule_set_clause};
use crate::empty_tuple::{TupleWorkState, schedule_tuple_clause, step_tuple_work};
use crate::error::TypeRefusal;

/// Memoization key for completed emptiness and subtyping queries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum MemoKey {
    Empty(TypeId),
    Subtype(TypeId, TypeId),
}

/// Explicit iterative worklist goal evaluated by [`EmptyEngine`].
#[derive(Clone, Debug)]
pub(crate) enum EmptyGoal {
    /// Decide `is_empty(ty)`.
    EmptyType(TypeId),
    /// Decide `is_subtype(sub, sup)` (`is_empty(sub \ sup)`).
    Subtype(TypeId, TypeId),
    /// Decide `is_empty((⋂ pos) \ (⋃ neg))`.
    ConjDiff { pos: Vec<TypeId>, neg: Vec<TypeId> },
    /// Decide `ty <: int[0..=hi]` (when `hi = Some(max)`) or `ty <: int[0..<k]`
    /// for some finite `k` (when `hi = None`).
    IntSubBound { ty: TypeId, hi: Option<Int> },
    /// Decide `is_empty(dnf)`.
    Dnf(Box<Dnf>),
    /// Decide `is_empty(payload_expr)`.
    Payload(PayloadExpr),
    /// Evaluate `TupleWorkState` step.
    TupleWork(Box<TupleWorkState>),
    /// Evaluate `FnWorkState` step.
    FnWork(Box<FnWorkState>),
    /// Evaluate `FnDisjState` step (`O(N + M)` shared-negative arrow union check).
    FnDisj(Box<FnDisjState>),
    /// Evaluate filtered array length-partition cover across `neg_arrs` + `neg_fns`.
    ArrayPartition(Box<ArrayPartitionState>),
    /// Evaluate ALL goals in `pending` (short-circuiting on `false`).
    All {
        pending: Vec<Self>,
        memo: Option<MemoKey>,
    },
    /// Continuation for `All` expecting the latest child's boolean result.
    AllCont {
        pending: Vec<Self>,
        memo: Option<MemoKey>,
    },
    /// Evaluate ANY goal in `pending` (short-circuiting on `true`).
    Any {
        pending: Vec<Self>,
        memo: Option<MemoKey>,
    },
    /// Continuation for `Any` expecting the latest child's boolean result.
    AnyCont {
        pending: Vec<Self>,
        memo: Option<MemoKey>,
    },
    /// Evaluate `inner` and logically negate its boolean result.
    Negate(Box<Self>),
    /// Post-step flipping the top result on the value stack.
    FlipTop,
    /// Conservative unproven-cover fallback: returns `Ok(false)` at top-level
    /// positive polarity (`neg_depth == 0`) without memoizing `false`, and
    /// refuses with [`TypeRefusal`] under `Negate` (`neg_depth > 0`) so an
    /// unproven disjunction cover is never flipped into unsound emptiness.
    ConservativeFalse(&'static str),
    /// Record top result under `MemoKey` without consuming it.
    RecordMemo(MemoKey),
}

/// Reusable iterative semantic emptiness and subtyping engine over [`TypeArena`].
///
/// Holds explicit per-session memo tables (no `thread_local!`, no global state).
#[derive(Debug)]
pub struct EmptyEngine<'a> {
    arena: &'a TypeArena,
    empty_memo: FastHashMap<TypeId, bool>,
    sub_memo: FastHashMap<(TypeId, TypeId), bool>,
    neg_depth: usize,
    saw_conservative: bool,
}

impl<'a> EmptyEngine<'a> {
    /// Creates a fresh engine borrowing `arena`.
    #[must_use]
    pub fn new(arena: &'a TypeArena) -> Self {
        Self {
            arena,
            empty_memo: FastHashMap::default(),
            sub_memo: FastHashMap::default(),
            neg_depth: 0,
            saw_conservative: false,
        }
    }

    /// Returns the borrowed [`TypeArena`].
    #[must_use]
    pub const fn arena(&self) -> &'a TypeArena {
        self.arena
    }

    /// Decides whether `ty` denotes the empty set (`∅`).
    pub fn is_empty(&mut self, ty: TypeId) -> Result<bool, TypeRefusal> {
        self.run_goal(EmptyGoal::EmptyType(ty))
    }

    /// Decides whether `sub <: sup` (`sub \ sup == ∅`).
    pub fn is_subtype(&mut self, sub: TypeId, sup: TypeId) -> Result<bool, TypeRefusal> {
        self.run_goal(EmptyGoal::Subtype(sub, sup))
    }

    /// Decides whether `(⋂ pos) \ (⋃ neg)` is empty.
    pub fn is_conj_diff_empty(
        &mut self,
        pos: Vec<TypeId>,
        neg: Vec<TypeId>,
    ) -> Result<bool, TypeRefusal> {
        self.run_goal(EmptyGoal::ConjDiff { pos, neg })
    }

    /// Decides whether a pre-normalized [`Dnf`] denotes the empty set (`∅`).
    pub fn is_dnf_empty(&mut self, dnf: Dnf) -> Result<bool, TypeRefusal> {
        self.run_goal(EmptyGoal::Dnf(Box::new(dnf)))
    }

    pub(crate) fn run_goal(&mut self, root: EmptyGoal) -> Result<bool, TypeRefusal> {
        self.arena.check_capacity()?;
        self.neg_depth = 0;
        self.saw_conservative = false;
        let mut stack = vec![root];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(goal) = stack.pop() {
            self.step_goal(goal, &mut stack, &mut vals)?;
        }
        Ok(vals.pop().unwrap_or(false))
    }

    fn step_goal(
        &mut self,
        goal: EmptyGoal,
        stack: &mut Vec<EmptyGoal>,
        vals: &mut Vec<bool>,
    ) -> Result<(), TypeRefusal> {
        match goal {
            EmptyGoal::EmptyType(ty) => self.step_empty_type(ty, stack, vals),
            EmptyGoal::Subtype(sub, sup) => self.step_subtype(sub, sup, stack, vals),
            EmptyGoal::ConjDiff { pos, neg } => {
                let dnf = normalize_conj_diff_dnf(self.arena, &pos, &neg)?;
                stack.push(EmptyGoal::Dnf(Box::new(dnf)));
                Ok(())
            }
            EmptyGoal::IntSubBound { ty, hi } => {
                if let Some(dnf) = int_sub_bound_dnf(self.arena, ty, hi.as_ref())? {
                    stack.push(EmptyGoal::Dnf(Box::new(dnf)));
                } else {
                    vals.push(false);
                }
                Ok(())
            }
            EmptyGoal::Dnf(dnf) => self.step_dnf(*dnf, stack, vals),
            EmptyGoal::Payload(expr) => {
                let dnf = normalize_payload_dnf(self.arena, &expr)?;
                stack.push(EmptyGoal::Dnf(Box::new(dnf)));
                Ok(())
            }
            EmptyGoal::TupleWork(state) => step_tuple_work(self.arena, *state, stack, vals),
            EmptyGoal::FnWork(state) => step_fn_work(self.arena, *state, stack, vals),
            EmptyGoal::FnDisj(state) => step_fn_disj(self.arena, *state, stack, vals),
            EmptyGoal::ArrayPartition(state) => step_array_partition(*state, stack, vals),
            EmptyGoal::All { pending, memo } => {
                self.step_combinator(true, pending, memo, stack, vals)
            }
            EmptyGoal::AllCont { pending, memo } => {
                self.step_combinator_cont(true, pending, memo, stack, vals)
            }
            EmptyGoal::Any { pending, memo } => {
                self.step_combinator(false, pending, memo, stack, vals)
            }
            EmptyGoal::AnyCont { pending, memo } => {
                self.step_combinator_cont(false, pending, memo, stack, vals)
            }
            EmptyGoal::Negate(inner) => {
                self.neg_depth += 1;
                stack.push(EmptyGoal::FlipTop);
                stack.push(*inner);
                Ok(())
            }
            EmptyGoal::FlipTop => {
                self.neg_depth = self.neg_depth.saturating_sub(1);
                let v = vals.pop().unwrap_or(false);
                vals.push(!v);
                Ok(())
            }
            EmptyGoal::ConservativeFalse(reason) => {
                if self.neg_depth > 0 {
                    return Err(TypeRefusal::compound_dnf_cross_product(format!(
                        "{reason} cannot be negated without complete disjunction splitting"
                    )));
                }
                self.saw_conservative = true;
                vals.push(false);
                Ok(())
            }
            EmptyGoal::RecordMemo(key) => {
                if let Some(&v) = vals.last() {
                    self.record_memo(key, v);
                }
                Ok(())
            }
        }
    }

    fn step_combinator(
        &mut self,
        is_all: bool,
        mut pending: Vec<EmptyGoal>,
        memo: Option<MemoKey>,
        stack: &mut Vec<EmptyGoal>,
        vals: &mut Vec<bool>,
    ) -> Result<(), TypeRefusal> {
        let Some(first) = pending.pop() else {
            self.record_opt(memo, is_all);
            vals.push(is_all);
            return Ok(());
        };
        stack.push(if is_all {
            EmptyGoal::AllCont { pending, memo }
        } else {
            EmptyGoal::AnyCont { pending, memo }
        });
        stack.push(first);
        Ok(())
    }

    fn step_combinator_cont(
        &mut self,
        is_all: bool,
        pending: Vec<EmptyGoal>,
        memo: Option<MemoKey>,
        stack: &mut Vec<EmptyGoal>,
        vals: &mut Vec<bool>,
    ) -> Result<(), TypeRefusal> {
        let res = vals.pop().unwrap_or(false);
        if res != is_all {
            self.record_opt(memo, res);
            vals.push(res);
            return Ok(());
        }
        self.step_combinator(is_all, pending, memo, stack, vals)
    }

    fn step_empty_type(
        &mut self,
        ty: TypeId,
        stack: &mut Vec<EmptyGoal>,
        vals: &mut Vec<bool>,
    ) -> Result<(), TypeRefusal> {
        if ty == self.arena.never {
            vals.push(true);
            return Ok(());
        }
        if ty == self.arena.any {
            vals.push(false);
            return Ok(());
        }
        if let Some(&cached) = self.empty_memo.get(&ty) {
            vals.push(cached);
            return Ok(());
        }
        if let Some(quick) = quick_empty_check(self.arena, ty) {
            self.empty_memo.insert(ty, quick);
            vals.push(quick);
            return Ok(());
        }
        let dnf = normalize_dnf(self.arena, ty)?;
        stack.push(EmptyGoal::RecordMemo(MemoKey::Empty(ty)));
        stack.push(EmptyGoal::Dnf(Box::new(dnf)));
        Ok(())
    }

    fn step_subtype(
        &mut self,
        sub: TypeId,
        sup: TypeId,
        stack: &mut Vec<EmptyGoal>,
        vals: &mut Vec<bool>,
    ) -> Result<(), TypeRefusal> {
        if sub == sup || sub == self.arena.never || sup == self.arena.any {
            vals.push(true);
            return Ok(());
        }
        if let Some(&cached) = self.sub_memo.get(&(sub, sup)) {
            vals.push(cached);
            return Ok(());
        }
        if self.arena.get(sub).is_none() || self.arena.get(sup).is_none() {
            vals.push(false);
            return Ok(());
        }
        // Fast path: disjoint carriers -> `sub <: sup` iff `sub` is empty.
        let sub_c = self.arena.carriers(sub);
        let sup_c = self.arena.carriers(sup);
        if !sub_c.intersects(sup_c) {
            stack.push(EmptyGoal::RecordMemo(MemoKey::Subtype(sub, sup)));
            stack.push(EmptyGoal::EmptyType(sub));
            return Ok(());
        }
        // Fast path: full carrier coverage `sub_c ⊆ full_carriers(sup)`.
        if sub_c.diff(self.arena.full_carriers(sup)) == CarrierMask::EMPTY {
            self.sub_memo.insert((sub, sup), true);
            vals.push(true);
            return Ok(());
        }
        // Fast path: `sub <: B_1 & ... & B_m` iff `∀ j, sub <: B_j`.
        if let Some(TypeNode::Inter(members)) = self.arena.get(sup) {
            let mut pending: Vec<EmptyGoal> = members
                .iter()
                .rev()
                .map(|&m| EmptyGoal::Subtype(sub, m))
                .collect();
            if pending.is_empty() {
                vals.push(true);
            } else {
                stack.push(EmptyGoal::All {
                    pending: std::mem::take(&mut pending),
                    memo: Some(MemoKey::Subtype(sub, sup)),
                });
            }
            return Ok(());
        }
        // Fast path: same-carrier scalar pairs (`Int`, `Float`, `Bool`, `Atom`).
        if let Some(quick) = quick_subtype_pair(self.arena, sub, sup) {
            self.sub_memo.insert((sub, sup), quick);
            vals.push(quick);
            return Ok(());
        }
        let dnf = normalize_diff_dnf(self.arena, sub, sup)?;
        stack.push(EmptyGoal::RecordMemo(MemoKey::Subtype(sub, sup)));
        stack.push(EmptyGoal::Dnf(Box::new(dnf)));
        Ok(())
    }

    fn step_dnf(
        &mut self,
        dnf: Dnf,
        stack: &mut Vec<EmptyGoal>,
        vals: &mut Vec<bool>,
    ) -> Result<(), TypeRefusal> {
        // Immediate scalar emptiness checks (O(1) / O(n log n)).
        if dnf.unit
            || dnf.bool_bits != 0
            || dnf.rat
            || !dnf.f16.is_empty()
            || !dnf.bf16.is_empty()
            || !dnf.f32.is_empty()
            || !dnf.f64.is_empty()
            || dnf.str_ty
            || dnf.bytes_ty
        {
            vals.push(false);
            return Ok(());
        }
        if !int_set_is_empty(&dnf.int)? {
            vals.push(false);
            return Ok(());
        }
        if dnf.atoms.cofinite || !dnf.atoms.bare.is_empty() {
            vals.push(false);
            return Ok(());
        }
        let mut checks: Vec<EmptyGoal> = Vec::new();
        for (_, payload_expr) in dnf.atoms.sorted_payloads() {
            checks.push(EmptyGoal::Payload(payload_expr));
        }
        if !collect_compound_checks(self.arena, &dnf.tuples, CompoundKind::Tuple, &mut checks)?
            || !collect_compound_checks(self.arena, &dnf.fns, CompoundKind::Fn, &mut checks)?
            || !collect_compound_checks(self.arena, &dnf.arrays, CompoundKind::Array, &mut checks)?
            || !collect_compound_checks(self.arena, &dnf.sets, CompoundKind::Set, &mut checks)?
            || !collect_compound_checks(self.arena, &dnf.maps, CompoundKind::Map, &mut checks)?
            || !collect_compound_checks(
                self.arena,
                &dnf.structs,
                CompoundKind::Struct,
                &mut checks,
            )?
            || !collect_compound_checks(self.arena, &dnf.ranges, CompoundKind::Range, &mut checks)?
        {
            vals.push(false);
            return Ok(());
        }
        if checks.is_empty() {
            vals.push(true);
            return Ok(());
        }
        checks.reverse();
        stack.push(EmptyGoal::All {
            pending: checks,
            memo: None,
        });
        Ok(())
    }

    fn record_opt(&mut self, memo: Option<MemoKey>, val: bool) {
        if let Some(key) = memo {
            self.record_memo(key, val);
        }
    }

    fn record_memo(&mut self, key: MemoKey, val: bool) {
        if !val && self.saw_conservative {
            return;
        }
        match key {
            MemoKey::Empty(ty) => {
                self.empty_memo.insert(ty, val);
            }
            MemoKey::Subtype(sub, sup) => {
                self.sub_memo.insert((sub, sup), val);
            }
        }
    }
}

/// One-shot emptiness check `is_empty(ty)`.
pub fn is_empty(arena: &TypeArena, ty: TypeId) -> Result<bool, TypeRefusal> {
    EmptyEngine::new(arena).is_empty(ty)
}

#[derive(Clone, Copy)]
enum CompoundKind {
    Tuple,
    Fn,
    Array,
    Set,
    Map,
    Struct,
    Range,
}

fn collect_compound_checks(
    arena: &TypeArena,
    cdnf: &CompoundDnf,
    kind: CompoundKind,
    out: &mut Vec<EmptyGoal>,
) -> Result<bool, TypeRefusal> {
    let run = |pc: &[TypeId], pd: &[TypeId], ng: &[TypeId], out: &mut Vec<EmptyGoal>| match kind {
        CompoundKind::Tuple => Ok(schedule_tuple_clause(arena, pc, pd, ng, out)),
        CompoundKind::Fn => Ok(schedule_fn_clause(arena, pc, pd, ng, out)),
        CompoundKind::Array => schedule_array_clause(arena, pc, pd, ng, out),
        CompoundKind::Set => Ok(schedule_set_clause(arena, pc, pd, ng, out)),
        CompoundKind::Map => Ok(schedule_map_clause(arena, pc, pd, ng, out)),
        CompoundKind::Struct => Ok(schedule_record_clause(arena, pc, pd, ng, out)),
        CompoundKind::Range => Ok(schedule_range_clause(arena, pc, pd, ng, out)),
    };
    match cdnf {
        CompoundDnf::Empty => Ok(true),
        CompoundDnf::UniverseMinus(neg) => {
            if matches!(kind, CompoundKind::Tuple | CompoundKind::Fn) {
                Ok(false)
            } else {
                run(&[], &[], neg, out)
            }
        }
        CompoundDnf::Clauses(clauses) => {
            for c in clauses {
                if !run(&c.pos_conj, &c.pos_disj, &c.neg, out)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}
