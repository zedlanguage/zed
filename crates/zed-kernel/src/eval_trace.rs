//! Opt-in zero-overhead runtime value and loop-stage tracing for [`EvalSession`].
//!
//! Disabled (`None`) by default so normal kernel execution pays zero allocation
//! and zero per-step tracking cost.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::eval::EvalSession;
use crate::eval_frames::Frame;
use crate::family::LazyFamilyNode;
use crate::fix_tx::value_contains_fix_pending;
use crate::value::{FamilyId, Value};
use crate::value_ord::value_has_lazy;

/// Default maximum early stage snapshots retained per traced kernel variable.
pub const DEFAULT_MAX_TRACE_STAGES: usize = 64;

const TRACE_MATERIALIZE_FUEL: u64 = 50_000;

/// Single step/iteration snapshot of a traced kernel binding or loop variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageValue {
    /// Zero-based sequential evaluation/iteration index (`0, 1, 2, ...`).
    pub step: usize,
    /// Evaluated runtime value at `step`.
    pub value: Value,
}

/// Accumulated evaluation history for one kernel [`SymId`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VarValueTrace {
    /// Early stage snapshots capped at `max_stages`.
    pub stages: Vec<StageValue>,
    /// Total number of times this variable was bound/stepped during evaluation.
    pub total_stages: usize,
    /// Final value observed (preserved even when `total_stages > max_stages`).
    pub last_value: Option<Value>,
}

impl VarValueTrace {
    /// Records one observed `value` snapshot, retaining up to `max_stages` early
    /// stages while always incrementing `total_stages` and updating `last_value`.
    pub fn record(&mut self, value: Value, max_stages: usize) {
        let step = self.total_stages;
        self.total_stages = self.total_stages.saturating_add(1);
        if self.stages.len() < max_stages {
            self.stages.push(StageValue {
                step,
                value: value.clone(),
            });
        }
        self.last_value = Some(value);
    }

    /// Returns early stage snapshots plus the final stage `(total_stages - 1)`
    /// appended when `total_stages > stages.len()`.
    #[must_use]
    pub fn stages_with_final(&self) -> Vec<StageValue> {
        let mut out = self.stages.clone();
        if self.total_stages > out.len()
            && let Some(last) = &self.last_value
        {
            out.push(StageValue {
                step: self.total_stages - 1,
                value: last.clone(),
            });
        }
        out
    }
}

/// Opt-in runtime value and loop-stage trace recorded by [`EvalSession`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalValueTrace {
    max_stages: usize,
    vars: BTreeMap<SymId, VarValueTrace>,
}

impl EvalValueTrace {
    /// Creates an empty value trace retaining up to `max_stages.max(1)` early
    /// stages per variable.
    #[must_use]
    pub fn new(max_stages: usize) -> Self {
        Self {
            max_stages: max_stages.max(1),
            vars: BTreeMap::new(),
        }
    }

    /// Maximum early stage snapshots retained per variable.
    #[must_use]
    pub const fn max_stages(&self) -> usize {
        self.max_stages
    }

    /// Returns all traced variable histories indexed by [`SymId`].
    #[must_use]
    pub const fn vars(&self) -> &BTreeMap<SymId, VarValueTrace> {
        &self.vars
    }

    /// Looks up the recorded value trace for `sym`, if observed.
    #[must_use]
    pub fn get(&self, sym: SymId) -> Option<&VarValueTrace> {
        self.vars.get(&sym)
    }

    /// Records a single binding evaluation for `sym`, ignoring speculative
    /// definedness-`fix` pending sentinel values.
    pub fn record_bind(&mut self, sym: SymId, value: &Value) {
        if value_contains_fix_pending(value) {
            return;
        }
        let cap = self.max_stages;
        self.vars.entry(sym).or_default().record(value.clone(), cap);
    }
}

impl Default for EvalValueTrace {
    fn default() -> Self {
        Self::new(DEFAULT_MAX_TRACE_STAGES)
    }
}

impl EvalSession<'_, '_> {
    /// Enables opt-in runtime value and loop-stage tracing capped at
    /// `max_stages.max(1)` early steps per variable.
    #[must_use]
    pub fn with_value_trace(mut self, max_stages: usize) -> Self {
        self.value_trace = Some(Box::new(EvalValueTrace::new(max_stages)));
        self
    }

    /// Extracts the recorded [`EvalValueTrace`] (if enabled), materializing any
    /// finite lazy family handles inside recorded values under a bounded budget.
    pub fn take_value_trace(&mut self) -> Option<EvalValueTrace> {
        let mut trace = *self.value_trace.take()?;
        let saved_fuel = self.fuel_left;
        self.fuel_left = Some(TRACE_MATERIALIZE_FUEL);
        for var_trace in trace.vars.values_mut() {
            for stage in &mut var_trace.stages {
                if value_has_lazy(&stage.value)
                    && let Ok(mat) = self.materialize_finite_lazy_deep(stage.value.clone())
                {
                    stage.value = mat;
                }
            }
            if let Some(last) = &mut var_trace.last_value
                && value_has_lazy(last)
                && let Ok(mat) = self.materialize_finite_lazy_deep(last.clone())
            {
                *last = mat;
            }
        }
        self.fuel_left = saved_fuel;
        Some(trace)
    }

    pub(crate) fn trace_var_bind(&mut self, sym: SymId, val: &Value) {
        if let Some(trace) = self.value_trace.as_mut() {
            trace.record_bind(sym, val);
        }
    }

    pub(crate) fn trace_restored_binds(&mut self, added_frames: &[Frame]) {
        let Some(trace) = self.value_trace.as_mut() else {
            return;
        };
        for frame in added_frames {
            if let Frame::RestoreBind { name, .. } = frame
                && let Some(val) = self.env.get(name)
            {
                trace.record_bind(*name, val);
            }
        }
    }

    pub(crate) fn trace_definedness_commit(&mut self, fix_id: FamilyId, key: &Value, val: &Value) {
        if self.value_trace.is_none() {
            return;
        }
        let vars = match self.families.get(fix_id) {
            Some(LazyFamilyNode::DefinednessFix {
                self_var, key_var, ..
            }) => Some((*self_var, *key_var)),
            _ => None,
        };
        if let Some((self_var, key_var)) = vars
            && let Some(trace) = self.value_trace.as_mut()
        {
            trace.record_bind(key_var, key);
            trace.record_bind(self_var, val);
        }
    }
}
