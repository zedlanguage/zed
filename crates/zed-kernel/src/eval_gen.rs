//! Family-generator frame dispatch (`Fam`, `Reindex`, `Discard`, and `Fold`).

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::analysis::has_eager_port_push_with_captures;
use crate::error::KernelError;
use crate::eval::{
    EvalBreak, EvalSession, FoldOpEval, FrameResult, StepTarget, break_to_frame_result,
};
use crate::eval_frames::Frame;
use crate::family::LazyFamilyNode;
use crate::term::{DiscardMode, FoldOp, FoldPolicy, Prim, ReindexWitness, Term, TermId};
use crate::value::Value;

impl EvalSession<'_, '_> {
    pub(crate) fn step_eval_generator(
        &mut self,
        tid: TermId,
        term: &Term,
        frames: &mut Vec<Frame>,
    ) -> Result<StepTarget, KernelError> {
        match term {
            Term::Fam {
                domain,
                key_var,
                body,
            } => {
                frames.push(Frame::FamDomain {
                    key_var: *key_var,
                    body: *body,
                });
                Ok(StepTarget::Eval(*domain))
            }
            Term::Reindex {
                source,
                key_var,
                val_var,
                new_key,
                new_val,
                witness,
            } => {
                frames.push(Frame::ReindexSource {
                    key_var: *key_var,
                    val_var: *val_var,
                    new_key: *new_key,
                    new_val: *new_val,
                    witness: *witness,
                });
                Ok(StepTarget::Eval(*source))
            }
            Term::Discard {
                source,
                key_var,
                val_var,
                pred,
                mode,
            } => {
                frames.push(Frame::DiscardSource {
                    key_var: *key_var,
                    val_var: *val_var,
                    pred: *pred,
                    mode: *mode,
                });
                Ok(StepTarget::Eval(*source))
            }
            Term::Fold {
                source,
                op,
                identity,
                depth,
                policy,
            } => {
                frames.push(Frame::FoldSource {
                    fold_tid: tid,
                    op: *op,
                    identity: *identity,
                    depth: *depth,
                    policy: *policy,
                });
                Ok(StepTarget::Eval(*source))
            }
            _ => self.step_eval_fix_gen_port(term, frames),
        }
    }

    pub(crate) fn step_apply_generator_frame(
        &mut self,
        frame: Frame,
        val: Value,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, KernelError> {
        match frame {
            Frame::FamDomain { key_var, body } => {
                break_to_frame_result(self.apply_fam_domain(val, key_var, body))
            }
            Frame::ReindexSource {
                key_var,
                val_var,
                new_key,
                new_val,
                witness,
            } => break_to_frame_result(
                self.apply_reindex_source(val, key_var, val_var, new_key, new_val, witness),
            ),
            Frame::DiscardSource {
                key_var,
                val_var,
                pred,
                mode,
            } => {
                break_to_frame_result(self.apply_discard_source(val, key_var, val_var, pred, mode))
            }
            Frame::FoldSource {
                fold_tid,
                op,
                identity,
                depth,
                policy,
            } => break_to_frame_result(
                self.apply_fold_source(fold_tid, val, op, identity, depth, policy, frames),
            ),
            Frame::FoldOpVal {
                fold_tid,
                source,
                consumes_atoms,
                identity,
                depth,
                policy,
            } => {
                let op_kind = FoldOpEval::Closure {
                    func: val,
                    consumes_atoms,
                };
                break_to_frame_result(
                    self.apply_fold_with_op(
                        fold_tid, source, op_kind, identity, depth, policy, frames,
                    ),
                )
            }
            Frame::FoldIdentity {
                fold_tid,
                source,
                op_kind,
                depth,
                policy,
            } => break_to_frame_result(self.run_fold_eval(
                Some(fold_tid),
                source,
                op_kind,
                Some(val),
                depth,
                policy,
                frames,
            )),
            other => self.step_apply_fix_gen_frame(other, val, frames),
        }
    }

    fn apply_fam_domain(
        &mut self,
        val: Value,
        key_var: SymId,
        body: TermId,
    ) -> Result<FrameResult, EvalBreak> {
        if val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(val)));
        }
        let Some(dom_id) = self.families.ensure_family_id(val) else {
            return Err(KernelError::TypeMismatch { prim: Prim::At }.into());
        };
        let captures = self.capture_free_vars(body, &[key_var]);
        let eager = !self.families.is_unbounded(dom_id)
            && has_eager_port_push_with_captures(self.arena, body, self.ports, &captures);
        let fam_id = self.families.alloc(LazyFamilyNode::Fam {
            domain: dom_id,
            key_var,
            body,
            captures,
            cache: FastHashMap::default(),
        });
        if !self.pure_stack.is_empty() {
            let kp = self.current_keypath();
            self.families.record_origin_keypath(fam_id, kp);
        }
        if eager {
            let forced = self.materialize_family_id(fam_id)?;
            return Ok(FrameResult::Next(StepTarget::Apply(Value::Family(forced))));
        }
        Ok(FrameResult::Next(StepTarget::Apply(Value::Lazy(fam_id))))
    }

    fn apply_reindex_source(
        &mut self,
        val: Value,
        key_var: SymId,
        val_var: Option<SymId>,
        new_key: TermId,
        new_val: Option<TermId>,
        witness: ReindexWitness,
    ) -> Result<FrameResult, EvalBreak> {
        if val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(val)));
        }
        let Some(src_id) = self.families.ensure_family_id(val) else {
            return Err(KernelError::TypeMismatch { prim: Prim::At }.into());
        };
        let is_id_key = witness == ReindexWitness::Identity
            || matches!(self.arena.get(new_key), Some(Term::Var(sym)) if *sym == key_var);
        let mut bound = vec![key_var];
        if let Some(vv) = val_var {
            bound.push(vv);
        }
        let (node, eager) = if is_id_key {
            let Some(nv) = new_val else {
                return Ok(FrameResult::Next(StepTarget::Apply(Value::Lazy(src_id))));
            };
            let captures = self.capture_free_vars(nv, &bound);
            let eager = !self.families.is_unbounded(src_id)
                && has_eager_port_push_with_captures(self.arena, nv, self.ports, &captures);
            (
                LazyFamilyNode::Map {
                    source: src_id,
                    key_var,
                    val_var,
                    new_val: nv,
                    captures,
                    cache: FastHashMap::default(),
                },
                eager,
            )
        } else {
            let mut captures = self.capture_free_vars(new_key, &bound);
            if let Some(nv) = new_val {
                captures.extend(self.capture_free_vars(nv, &bound));
            }
            let eager = !self.families.is_unbounded(src_id)
                && (has_eager_port_push_with_captures(self.arena, new_key, self.ports, &captures)
                    || new_val.is_some_and(|nv| {
                        has_eager_port_push_with_captures(self.arena, nv, self.ports, &captures)
                    }));
            (
                LazyFamilyNode::Reindex {
                    source: src_id,
                    key_var,
                    val_var,
                    new_key,
                    new_val,
                    witness,
                    captures,
                    materialized: None,
                },
                eager,
            )
        };
        let fam_id = self.families.alloc(node);
        if !self.pure_stack.is_empty() {
            let kp = self.current_keypath();
            self.families.record_origin_keypath(fam_id, kp);
        }
        if eager {
            let forced = self.materialize_family_id(fam_id)?;
            return Ok(FrameResult::Next(StepTarget::Apply(Value::Family(forced))));
        }
        Ok(FrameResult::Next(StepTarget::Apply(Value::Lazy(fam_id))))
    }

    fn apply_discard_source(
        &mut self,
        val: Value,
        key_var: SymId,
        val_var: SymId,
        pred: TermId,
        mode: DiscardMode,
    ) -> Result<FrameResult, EvalBreak> {
        if val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(val)));
        }
        let Some(src_id) = self.families.ensure_family_id(val) else {
            return Err(KernelError::TypeMismatch { prim: Prim::At }.into());
        };
        let captures = self.capture_free_vars(pred, &[key_var, val_var]);
        let eager = !self.families.is_unbounded(src_id)
            && has_eager_port_push_with_captures(self.arena, pred, self.ports, &captures);
        let fam_id = self.families.alloc(LazyFamilyNode::Discard {
            source: src_id,
            key_var,
            val_var,
            pred,
            mode,
            captures,
            decided: FastHashMap::default(),
        });
        if !self.pure_stack.is_empty() {
            let kp = self.current_keypath();
            self.families.record_origin_keypath(fam_id, kp);
        }
        if eager {
            let forced = self.materialize_family_id(fam_id)?;
            return Ok(FrameResult::Next(StepTarget::Apply(Value::Family(forced))));
        }
        Ok(FrameResult::Next(StepTarget::Apply(Value::Lazy(fam_id))))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "unpacks Term::Fold metadata alongside fold_tid for per-node provenance"
    )]
    fn apply_fold_source(
        &mut self,
        fold_tid: TermId,
        val: Value,
        op: FoldOp,
        identity: Option<TermId>,
        depth: u32,
        policy: FoldPolicy,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        if val.is_atom() {
            return Ok(FrameResult::Next(StepTarget::Apply(val)));
        }
        match op {
            FoldOp::Prim(prim) => self.apply_fold_with_op(
                fold_tid,
                val,
                FoldOpEval::Prim(prim),
                identity,
                depth,
                policy,
                frames,
            ),
            FoldOp::Func {
                func,
                consumes_atoms,
            } => {
                frames.push(Frame::FoldOpVal {
                    fold_tid,
                    source: val,
                    consumes_atoms,
                    identity,
                    depth,
                    policy,
                });
                Ok(FrameResult::Next(StepTarget::Eval(func)))
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "unpacks Term::Fold metadata alongside fold_tid for per-node provenance"
    )]
    fn apply_fold_with_op(
        &mut self,
        fold_tid: TermId,
        source: Value,
        op_kind: FoldOpEval,
        identity: Option<TermId>,
        depth: u32,
        policy: FoldPolicy,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        if let Some(id_term) = identity {
            frames.push(Frame::FoldIdentity {
                fold_tid,
                source,
                op_kind,
                depth,
                policy,
            });
            Ok(FrameResult::Next(StepTarget::Eval(id_term)))
        } else {
            self.run_fold_eval(Some(fold_tid), source, op_kind, None, depth, policy, frames)
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "routes Term::Fold prim vs closure execution to flat trampoline"
    )]
    fn run_fold_eval(
        &mut self,
        fold_tid: Option<TermId>,
        source: Value,
        op_kind: FoldOpEval,
        identity: Option<Value>,
        depth: u32,
        policy: FoldPolicy,
        frames: &mut Vec<Frame>,
    ) -> Result<FrameResult, EvalBreak> {
        match op_kind {
            FoldOpEval::Prim(prim) => self
                .eval_fold_prim(fold_tid, source, prim, identity, depth, policy)
                .map(|res| FrameResult::Next(StepTarget::Apply(res))),
            FoldOpEval::Closure {
                func,
                consumes_atoms,
            } => self.start_fold_closure(
                fold_tid,
                source,
                func,
                consumes_atoms,
                identity,
                depth,
                policy,
                frames,
            ),
        }
    }
}
