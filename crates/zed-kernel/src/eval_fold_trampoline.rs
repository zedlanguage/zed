//! Flat-trampoline evaluation for closure-based `Term::Fold` (both flat
//! `depth == 1` and multi-level `depth > 1`, sequential and canonical balanced
//! binary tree policies, zero native Rust recursion).

use std::collections::BTreeMap;

use zed_num::CanonF64;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession, FrameResult, StepTarget};
use crate::eval_frames::Frame;
use crate::family_fold::FoldNestedFrame;
use crate::fix_tx::{fix_pending_atom, value_contains_fix_pending};
use crate::keypath::KeyStep;
use crate::port::PureRegionKind;
use crate::reduce::CompensatedSum;
use crate::reduce_exact::ExactSum;
use crate::term::{FoldPolicy, Prim, TermId};
use crate::value::{FamilyId, Value};

pub(crate) enum FoldTreePhase {
    Push(u32),
    Finish,
}

pub(crate) enum FoldFlatMode {
    Seq {
        iter: std::vec::IntoIter<Value>,
    },
    Tree {
        blocks: Vec<(u32, Value)>,
        iter: std::vec::IntoIter<Value>,
        phase: FoldTreePhase,
    },
}

pub(crate) struct FoldFlatState {
    pub(crate) mode: FoldFlatMode,
    pub(crate) func: Value,
    pub(crate) fold_tid: Option<TermId>,
    pub(crate) fid: FamilyId,
    pub(crate) folded_keys: Vec<Value>,
}

pub(crate) struct FoldNestedState {
    pub(crate) stack: Vec<FoldNestedFrame>,
    pub(crate) pushed_steps: usize,
    pub(crate) fold_tid: Option<TermId>,
    pub(crate) func: Value,
    pub(crate) consumes_atoms: bool,
    pub(crate) identity: Option<Value>,
    pub(crate) target_depth: u32,
    pub(crate) policy: FoldPolicy,
}

impl EvalSession<'_, '_> {
    /// Starts a closure-based `Term::Fold` directly on the flat evaluator
    /// trampoline (`depth == 1` or `depth > 1`).
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards unpacked Term::Fold closure metadata to flat trampoline"
    )]
    pub(crate) fn start_fold_closure(
        &mut self,
        fold_tid: Option<TermId>,
        source: Value,
        func: Value,
        consumes_atoms: bool,
        identity: Option<Value>,
        depth: u32,
        policy: FoldPolicy,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        if depth == 0 {
            return Err(KernelError::InvalidDepth {
                expected: depth,
                actual: 0,
            }
            .into());
        }
        let Some(fid) = self.families.ensure_family_id(source) else {
            return Err(KernelError::TypeMismatch { prim: Prim::Add }.into());
        };
        if depth == 1 {
            return self.start_fold_flat_closure(
                fold_tid,
                fid,
                func,
                consumes_atoms,
                identity,
                policy,
                frames,
            );
        }
        let outer = self.materialize_family_id(fid)?;
        let st = FoldNestedState {
            stack: vec![FoldNestedFrame {
                entries: self.ordered_map_entries(outer).into_iter(),
                depth: 1,
                out: BTreeMap::new(),
                cur_key: None,
            }],
            pushed_steps: 0,
            fold_tid,
            func,
            consumes_atoms,
            identity,
            target_depth: depth,
            policy,
        };
        self.drive_fold_nested_trampoline(st, frames)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "unpacks flat closure-fold state without cloning captures or frames"
    )]
    fn start_fold_flat_closure(
        &mut self,
        fold_tid: Option<TermId>,
        fid: FamilyId,
        func: Value,
        consumes_atoms: bool,
        identity: Option<Value>,
        policy: FoldPolicy,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        let (values, folded_keys) = self.collect_fold_entries(fid)?;
        if self.in_fix_discovery()
            && (values.iter().any(value_contains_fix_pending)
                || identity.as_ref().is_some_and(value_contains_fix_pending))
        {
            return Ok(FrameResult::Next(StepTarget::Apply(fix_pending_atom())));
        }
        if let Some(atom_res) =
            self.validate_closure_fold(&func, consumes_atoms, &values, identity.as_ref(), policy)?
        {
            return Ok(self.finish_fold_immediate(fold_tid, fid, &folded_keys, atom_res));
        }
        let all_f64 = !values.is_empty() && values.iter().all(|v| matches!(v, Value::F64(_)));
        if matches!(policy, FoldPolicy::Compensated | FoldPolicy::Exact) {
            let res = self.eval_special_f64_closure_fold(values, identity, all_f64, policy)?;
            return Ok(self.finish_fold_immediate(fold_tid, fid, &folded_keys, res));
        }
        let mut iter = values.into_iter();
        let Some(first) = iter.next() else {
            let res = identity.unwrap_or_else(|| Value::atom(self.atoms.empty));
            return Ok(self.finish_fold_immediate(fold_tid, fid, &folded_keys, res));
        };
        let Some(second) = iter.next() else {
            return Ok(self.finish_fold_immediate(fold_tid, fid, &folded_keys, first));
        };
        self.push_pure_ctx(PureRegionKind::Fold, Vec::new(), false);
        frames.push(Frame::PopPureCtx);
        let use_tree = matches!(policy, FoldPolicy::CanonicalTree)
            || (matches!(policy, FoldPolicy::Default) && all_f64);
        let mode = if use_tree {
            FoldFlatMode::Tree {
                blocks: Vec::new(),
                iter,
                phase: FoldTreePhase::Push(1),
            }
        } else {
            FoldFlatMode::Seq { iter }
        };
        frames.push(Frame::FoldFlat(Box::new(FoldFlatState {
            mode,
            func: func.clone(),
            fold_tid,
            fid,
            folded_keys,
        })));
        self.invoke_closure_frame(func, vec![first, second], frames)
            .map_err(EvalBreak::Err)
    }

    fn eval_special_f64_closure_fold(
        &self,
        values: Vec<Value>,
        identity: Option<Value>,
        all_f64: bool,
        policy: FoldPolicy,
    ) -> Result<Value, EvalBreak> {
        if identity
            .as_ref()
            .is_some_and(|v| !matches!(v, Value::F64(_)))
            || (!values.is_empty() && !all_f64)
        {
            return Err(KernelError::TypeMismatch { prim: Prim::Add }.into());
        }
        if values.is_empty() {
            return Ok(identity.unwrap_or_else(|| Value::F64(CanonF64::new(-0.0))));
        }
        if matches!(policy, FoldPolicy::Exact) {
            let mut exact = ExactSum::new();
            for v in values {
                if let Value::F64(f) = v {
                    exact.push(f.get());
                }
            }
            return Ok(Value::F64(exact.finish()));
        }
        let mut comp = CompensatedSum::new();
        for v in values {
            if let Value::F64(f) = v {
                comp.push(f.get());
            }
        }
        let fallback = CanonF64::new(-0.0);
        Ok(Value::F64(comp.finish().unwrap_or(fallback)))
    }

    fn finish_fold_immediate(
        &mut self,
        fold_tid: Option<TermId>,
        fid: FamilyId,
        folded_keys: &[Value],
        result: Value,
    ) -> FrameResult {
        if self.provenance.is_some() && !self.in_fix_discovery() {
            self.record_fold_provenance(fold_tid, fid, folded_keys, &result);
        }
        FrameResult::Next(StepTarget::Apply(result))
    }

    pub(crate) fn step_fold_flat(
        &mut self,
        mut st: FoldFlatState,
        val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        match &mut st.mode {
            FoldFlatMode::Seq { iter } => {
                if let Some(next) = iter.next() {
                    let func = st.func.clone();
                    frames.push(Frame::FoldFlat(Box::new(st)));
                    return self
                        .invoke_closure_frame(func, vec![val, next], frames)
                        .map_err(EvalBreak::Err);
                }
                Ok(self.finish_fold_immediate(st.fold_tid, st.fid, &st.folded_keys, val))
            }
            FoldFlatMode::Tree { .. } => self.step_fold_tree(st, val, frames),
        }
    }

    fn step_fold_tree(
        &mut self,
        mut st: FoldFlatState,
        mut cur: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        let FoldFlatMode::Tree {
            ref mut blocks,
            ref mut iter,
            ref mut phase,
        } = st.mode
        else {
            return Ok(self.finish_fold_immediate(st.fold_tid, st.fid, &st.folded_keys, cur));
        };
        match *phase {
            FoldTreePhase::Push(mut height) => loop {
                if let Some((_, left)) = blocks.pop_if(|(top_h, _)| *top_h == height) {
                    *phase = FoldTreePhase::Push(height.saturating_add(1));
                    let func = st.func.clone();
                    frames.push(Frame::FoldFlat(Box::new(st)));
                    return self
                        .invoke_closure_frame(func, vec![left, cur], frames)
                        .map_err(EvalBreak::Err);
                }
                if let Some(next) = iter.next() {
                    blocks.push((height, cur));
                    cur = next;
                    height = 0;
                    continue;
                }
                *phase = FoldTreePhase::Finish;
                if let Some((_, left)) = blocks.pop() {
                    let func = st.func.clone();
                    frames.push(Frame::FoldFlat(Box::new(st)));
                    return self
                        .invoke_closure_frame(func, vec![left, cur], frames)
                        .map_err(EvalBreak::Err);
                }
                return Ok(self.finish_fold_immediate(st.fold_tid, st.fid, &st.folded_keys, cur));
            },
            FoldTreePhase::Finish => {
                if let Some((_, left)) = blocks.pop() {
                    let func = st.func.clone();
                    frames.push(Frame::FoldFlat(Box::new(st)));
                    return self
                        .invoke_closure_frame(func, vec![left, cur], frames)
                        .map_err(EvalBreak::Err);
                }
                Ok(self.finish_fold_immediate(st.fold_tid, st.fid, &st.folded_keys, cur))
            }
        }
    }

    pub(crate) fn step_fold_nested(
        &mut self,
        mut st: FoldNestedState,
        folded: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        if st.pushed_steps > 0 {
            self.pop_provenance_step();
            st.pushed_steps -= 1;
        }
        if let Some(top) = st.stack.last_mut()
            && let Some(k) = top.cur_key.take()
        {
            top.out.insert(k, folded);
        }
        self.drive_fold_nested_trampoline(st, frames)
    }

    fn drive_fold_nested_trampoline(
        &mut self,
        mut st: FoldNestedState,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        loop {
            let next_pair = st.stack.last_mut().and_then(|f| f.entries.next());
            let Some((k, v)) = next_pair else {
                let Some(done) = st.stack.pop() else {
                    return Ok(FrameResult::Next(StepTarget::Apply(Value::Family(
                        BTreeMap::new(),
                    ))));
                };
                if let Some(parent) = st.stack.last_mut() {
                    if st.pushed_steps > 0 {
                        self.pop_provenance_step();
                        st.pushed_steps -= 1;
                    }
                    if let Some(pk) = parent.cur_key.take() {
                        parent.out.insert(pk, Value::Family(done.out));
                    }
                    continue;
                }
                return Ok(FrameResult::Next(StepTarget::Apply(Value::Family(
                    done.out,
                ))));
            };
            let current_depth = st.stack.last().map_or(1, |f| f.depth);
            if current_depth + 1 == st.target_depth {
                return self.start_fold_nested_leaf(st, k, v, current_depth, frames);
            }
            let child_map = match self.extract_nested_child_map(v, st.target_depth, current_depth) {
                Ok(m) => m,
                Err(err) => {
                    self.unwind_nested_prov(st.pushed_steps);
                    return Err(err);
                }
            };
            if self.provenance.is_some() {
                self.push_provenance_step(KeyStep::Key(k.clone()));
                st.pushed_steps += 1;
            }
            let ordered = self.ordered_map_entries(child_map);
            if let Some(top) = st.stack.last_mut() {
                top.cur_key = Some(k);
            }
            st.stack.push(FoldNestedFrame {
                entries: ordered.into_iter(),
                depth: current_depth + 1,
                out: BTreeMap::new(),
                cur_key: None,
            });
        }
    }

    fn start_fold_nested_leaf(
        &mut self,
        mut st: FoldNestedState,
        k: Value,
        v: Value,
        current_depth: u32,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        let Some(child_id) = self.families.ensure_family_id(v) else {
            self.unwind_nested_prov(st.pushed_steps);
            return Err(KernelError::InvalidDepth {
                expected: st.target_depth,
                actual: current_depth,
            }
            .into());
        };
        if self.provenance.is_some() {
            self.push_provenance_step(KeyStep::Key(k.clone()));
            st.pushed_steps += 1;
        }
        if let Some(top) = st.stack.last_mut() {
            top.cur_key = Some(k);
        }
        let (fold_tid, func, consumes_atoms, identity, policy) = (
            st.fold_tid,
            st.func.clone(),
            st.consumes_atoms,
            st.identity.clone(),
            st.policy,
        );
        frames.push(Frame::FoldNested(Box::new(st)));
        self.start_fold_flat_closure(
            fold_tid,
            child_id,
            func,
            consumes_atoms,
            identity,
            policy,
            frames,
        )
    }

    pub(crate) fn unwind_nested_prov(&mut self, pushed_steps: usize) {
        for _ in 0..pushed_steps {
            self.pop_provenance_step();
        }
    }
}
