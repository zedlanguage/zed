//! Strictly iterative linear foreign-handle flow verifier checking acquisition,
//! single consumption, branch agreement, `consumes(unless:)`, and fallible C
//! finalizer failure-atom handling (`design/05-06 §§3, 4.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use super::handles::FfiHandleContract;
use super::model::FfiViolation;

/// Abstract linear handle lifecycle operation verified by [`verify_handle_flow`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HandleFlowOp {
    /// Acquires a fresh linear handle instance under `contracts[contract_idx]`.
    Acquire {
        /// Unique handle variable ID.
        handle_id: u32,
        /// Index into `contracts`.
        contract_idx: usize,
        /// Acquisition span.
        span: Span,
    },
    /// Borrows/uses an active handle without consuming it.
    Use {
        /// Handle variable ID.
        handle_id: u32,
        /// Use site span.
        span: Span,
    },
    /// Invokes a consuming finalizer on `handle_id`.
    Consume {
        /// Handle variable ID.
        handle_id: u32,
        /// Finalizer function symbol called.
        finalizer: SymId,
        /// Failure atoms handled or declared by the caller at this call site.
        handled_atoms: Vec<SymId>,
        /// Call site span.
        span: Span,
    },
    /// Invokes a conditional `consumes(unless: err)` finalizer with a retained fallback path.
    ConsumeUnless {
        /// Handle variable ID.
        handle_id: u32,
        /// Finalizer function symbol called.
        finalizer: SymId,
        /// Failure atoms handled by caller.
        handled_atoms: Vec<SymId>,
        /// Operations executed when the `unless` atom triggers and caller retains ownership.
        on_retained: Vec<HandleFlowOp>,
        /// Call site span.
        span: Span,
    },
    /// Two-way control-flow branch requiring identical final consumption state.
    Branch {
        /// Operations along the `then` path.
        then_ops: Vec<HandleFlowOp>,
        /// Operations along the `else` path.
        else_ops: Vec<HandleFlowOp>,
        /// Branch span.
        span: Span,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct LiveHandle {
    contract_idx: usize,
    acq_span: Span,
    consumed: bool,
}

enum FlowFrame<'a> {
    Seq {
        ops: &'a [HandleFlowOp],
        idx: usize,
    },
    JoinBranch {
        saved_before: FastHashMap<u32, LiveHandle>,
        else_ops: &'a [HandleFlowOp],
        span: Span,
    },
    CheckBranchAgree {
        then_state: FastHashMap<u32, LiveHandle>,
        span: Span,
    },
    CheckRetainedExit {
        saved_after_ok: FastHashMap<u32, LiveHandle>,
        handle_id: u32,
        span: Span,
    },
}

struct FlowChecker<'a> {
    contracts: &'a [FfiHandleContract],
    interner: &'a Interner,
    state: FastHashMap<u32, LiveHandle>,
    violations: Vec<FfiViolation>,
}

/// Strictly iterative linear handle-flow verifier checking acquisition, single
/// consumption, branch agreement, `consumes(unless:)`, and fallible C finalizer
/// failure-atom handling (`design/05-06 §§3, 4.1`).
#[must_use]
pub fn verify_handle_flow(
    contracts: &[FfiHandleContract],
    root_ops: &[HandleFlowOp],
    interner: &Interner,
) -> Vec<FfiViolation> {
    let mut chk = FlowChecker {
        contracts,
        interner,
        state: FastHashMap::default(),
        violations: Vec::new(),
    };
    let mut frames: Vec<FlowFrame<'_>> = vec![FlowFrame::Seq {
        ops: root_ops,
        idx: 0,
    }];

    while let Some(frame) = frames.pop() {
        match frame {
            FlowFrame::Seq { ops, idx } => {
                if idx < ops.len() {
                    frames.push(FlowFrame::Seq { ops, idx: idx + 1 });
                    chk.step_op(&ops[idx], &mut frames);
                }
            }
            FlowFrame::JoinBranch {
                saved_before,
                else_ops,
                span,
            } => {
                let then_state = std::mem::replace(&mut chk.state, saved_before);
                frames.push(FlowFrame::CheckBranchAgree { then_state, span });
                frames.push(FlowFrame::Seq {
                    ops: else_ops,
                    idx: 0,
                });
            }
            FlowFrame::CheckBranchAgree { then_state, span } => {
                chk.join_branch_states(then_state, span);
            }
            FlowFrame::CheckRetainedExit {
                saved_after_ok,
                handle_id,
                span,
            } => chk.finish_retained_exit(saved_after_ok, handle_id, span),
        }
    }

    let mut leaked: Vec<(u32, LiveHandle)> = chk
        .state
        .iter()
        .filter(|(_, h)| !h.consumed)
        .map(|(&id, &h)| (id, h))
        .collect();
    leaked.sort_unstable_by_key(|(id, _)| *id);
    for (_, h) in leaked {
        chk.push_err(
            h.contract_idx,
            h.acq_span,
            "linear `mustConsume` foreign handle leaked without calling an authorized finalizer",
        );
    }
    chk.violations
}

impl<'a> FlowChecker<'a> {
    fn step_op(&mut self, op: &'a HandleFlowOp, frames: &mut Vec<FlowFrame<'a>>) {
        match op {
            HandleFlowOp::Acquire {
                handle_id,
                contract_idx,
                span,
            } => self.apply_acquire(*handle_id, *contract_idx, *span),
            HandleFlowOp::Use { handle_id, span } => match self.state.get(handle_id) {
                Some(h) if h.consumed => {
                    self.push_err(
                        h.contract_idx,
                        *span,
                        "use-after-consume on linear foreign handle",
                    );
                }
                Some(_) => {}
                None => self.push_unknown_handle_err(
                    *span,
                    format!("use of unknown or unacquired linear foreign handle `#{handle_id}`"),
                ),
            },
            HandleFlowOp::Consume {
                handle_id,
                finalizer,
                handled_atoms,
                span,
            } => self.apply_consume(*handle_id, *finalizer, handled_atoms, false, *span),
            HandleFlowOp::ConsumeUnless {
                handle_id,
                finalizer,
                handled_atoms,
                on_retained,
                span,
            } => {
                let before = self.state.clone();
                self.apply_consume(*handle_id, *finalizer, handled_atoms, true, *span);
                let after_ok = std::mem::replace(&mut self.state, before);
                frames.push(FlowFrame::CheckRetainedExit {
                    saved_after_ok: after_ok,
                    handle_id: *handle_id,
                    span: *span,
                });
                frames.push(FlowFrame::Seq {
                    ops: on_retained,
                    idx: 0,
                });
            }
            HandleFlowOp::Branch {
                then_ops,
                else_ops,
                span,
            } => {
                let saved_before = self.state.clone();
                frames.push(FlowFrame::JoinBranch {
                    saved_before,
                    else_ops,
                    span: *span,
                });
                frames.push(FlowFrame::Seq {
                    ops: then_ops,
                    idx: 0,
                });
            }
        }
    }

    fn apply_acquire(&mut self, handle_id: u32, contract_idx: usize, span: Span) {
        if contract_idx >= self.contracts.len() {
            self.push_unknown_handle_err(
                span,
                format!(
                    "out-of-bounds handle contract index `{contract_idx}` for linear foreign handle `#{handle_id}`"
                ),
            );
            return;
        }
        if let Some(prev) = self.state.get(&handle_id)
            && !prev.consumed
        {
            self.push_err(
                prev.contract_idx,
                prev.acq_span,
                "linear foreign handle overwritten by re-acquisition without consumption",
            );
        }
        self.state.insert(
            handle_id,
            LiveHandle {
                contract_idx,
                acq_span: span,
                consumed: false,
            },
        );
    }

    fn finish_retained_exit(
        &mut self,
        saved_after_ok: FastHashMap<u32, LiveHandle>,
        handle_id: u32,
        span: Span,
    ) {
        if let Some(retained) = self.state.get(&handle_id)
            && !retained.consumed
        {
            self.push_err(
                retained.contract_idx,
                span,
                "handle retained on `consumes(unless: ...)` error path was never consumed",
            );
        }
        let mut extra_leaks: Vec<(u32, LiveHandle)> = self
            .state
            .iter()
            .filter(|(id, h)| **id != handle_id && !h.consumed && !saved_after_ok.contains_key(*id))
            .map(|(&id, &h)| (id, h))
            .collect();
        extra_leaks.sort_unstable_by_key(|(id, _)| *id);
        for (_, h) in extra_leaks {
            self.push_err(
                h.contract_idx,
                h.acq_span,
                "handle acquired inside `consumes(unless: ...)` fallback leaked unconsumed",
            );
        }
        let mut outer_diverge: Vec<(u32, usize)> = saved_after_ok
            .iter()
            .filter(|(id, ok_h)| {
                **id != handle_id
                    && self.state.get(*id).is_some_and(|ret_h| {
                        ret_h.consumed != ok_h.consumed || ret_h.contract_idx != ok_h.contract_idx
                    })
            })
            .map(|(&id, ok_h)| (id, ok_h.contract_idx))
            .collect();
        outer_diverge.sort_unstable_by_key(|(id, _)| *id);
        for (_, cidx) in outer_diverge {
            self.push_err(
                cidx,
                span,
                "outer linear foreign handle consumption state diverges across `consumes(unless: ...)` fallback path",
            );
        }
        self.state = saved_after_ok;
    }

    fn join_branch_states(&mut self, then_state: FastHashMap<u32, LiveHandle>, span: Span) {
        let mut mismatches: Vec<(u32, usize, &'static str)> = Vec::new();
        let mut drop_one_sided: Vec<u32> = Vec::new();
        for (&hid, then_h) in &then_state {
            match self.state.get(&hid) {
                Some(else_h) if then_h.contract_idx != else_h.contract_idx => {
                    mismatches.push((
                        hid,
                        then_h.contract_idx,
                        "branches disagree on linear foreign handle contract type",
                    ));
                }
                Some(else_h) if then_h.consumed != else_h.consumed => {
                    mismatches.push((
                        hid,
                        then_h.contract_idx,
                        "branches disagree on consuming linear foreign handle",
                    ));
                }
                None if !then_h.consumed => {
                    mismatches.push((
                        hid,
                        then_h.contract_idx,
                        "branches disagree: linear foreign handle acquired on only one path",
                    ));
                }
                _ => {}
            }
        }
        for (&hid, else_h) in &self.state {
            if !then_state.contains_key(&hid) && !else_h.consumed {
                mismatches.push((
                    hid,
                    else_h.contract_idx,
                    "branches disagree: linear foreign handle acquired on only one path",
                ));
                drop_one_sided.push(hid);
            }
        }
        mismatches.sort_unstable_by_key(|(hid, _, _)| *hid);
        for (_, cidx, msg) in mismatches {
            self.push_err(cidx, span, msg);
        }
        for hid in drop_one_sided {
            self.state.remove(&hid);
        }
    }

    fn apply_consume(
        &mut self,
        handle_id: u32,
        finalizer: SymId,
        handled_atoms: &[SymId],
        is_consume_unless: bool,
        span: Span,
    ) {
        let Some(&h) = self.state.get(&handle_id) else {
            self.push_unknown_handle_err(
                span,
                format!(
                    "attempt to consume unknown or unacquired linear foreign handle `#{handle_id}`"
                ),
            );
            return;
        };
        if h.consumed {
            self.push_err(
                h.contract_idx,
                span,
                "double-consume on linear foreign handle",
            );
            return;
        }
        let contract = &self.contracts[h.contract_idx];
        let fname = self.interner.resolve(finalizer).unwrap_or("finalizer");
        if let Some(mc) = &contract.must_consume
            && !mc.consumers.contains(&finalizer)
        {
            let msg = if mc.on_abort == Some(finalizer) {
                format!("`onAbort` handler `{fname}` cannot satisfy normal `mustConsume`")
            } else {
                format!("`{fname}` is not an authorized `mustConsume` finalizer")
            };
            self.push_err(h.contract_idx, span, &msg);
            return;
        }
        if let Some(fin) = contract.finalizers.iter().find(|f| f.name == finalizer) {
            self.check_finalizer_contract(
                h.contract_idx,
                fname,
                fin,
                handled_atoms,
                is_consume_unless,
                span,
            );
        }
        if let Some(slot) = self.state.get_mut(&handle_id) {
            slot.consumed = true;
        }
    }

    fn check_finalizer_contract(
        &mut self,
        contract_idx: usize,
        fname: &str,
        fin: &super::handles::FfiFinalizerSpec,
        handled_atoms: &[SymId],
        is_consume_unless: bool,
        span: Span,
    ) {
        if let Some(unless_atom) = fin.consumes_unless {
            let u_name = self.interner.resolve(unless_atom).unwrap_or("error");
            if !is_consume_unless {
                self.push_err(
                    contract_idx,
                    span,
                    &format!(
                        "conditional finalizer `{fname}` declares `consumes(unless: #{u_name})` and requires `ConsumeUnless` fallback handling"
                    ),
                );
            } else if !handled_atoms.contains(&unless_atom)
                && !fin.failure_atoms.contains(&unless_atom)
            {
                self.push_err(
                    contract_idx,
                    span,
                    &format!(
                        "conditional finalizer `{fname}` `consumes(unless: #{u_name})` atom must be handled"
                    ),
                );
            }
        }
        let missing: Vec<&str> = fin
            .failure_atoms
            .iter()
            .filter(|a| !handled_atoms.contains(a))
            .map(|&a| self.interner.resolve(a).unwrap_or("error"))
            .collect();
        if !missing.is_empty() {
            let joined = missing
                .iter()
                .map(|m| format!("#{m}"))
                .collect::<Vec<_>>()
                .join(" | ");
            self.push_err(
                contract_idx,
                span,
                &format!("fallible C finalizer `{fname}` failure atom(s) {joined} must be handled"),
            );
        }
    }

    fn push_unknown_handle_err(&mut self, span: Span, detail: String) {
        self.violations.push(FfiViolation::MustConsumeHandle {
            span,
            decl_span: None,
            detail,
            remediation: None,
            repair_consumers: Vec::new(),
        });
    }

    fn push_err(&mut self, contract_idx: usize, span: Span, msg: &str) {
        let contract = &self.contracts[contract_idx];
        let (remediation, repair_consumers) = match &contract.must_consume {
            Some(mc) => (
                Some(mc.else_msg.clone()),
                mc.consumers
                    .iter()
                    .map(|&s| self.interner.resolve(s).unwrap_or("close").to_owned())
                    .collect(),
            ),
            None => (None, Vec::new()),
        };
        self.violations.push(FfiViolation::MustConsumeHandle {
            span,
            decl_span: Some(contract.decl_span),
            detail: msg.to_owned(),
            remediation,
            repair_consumers,
        });
    }
}
