//! Deterministic structured [`ValueCursor`] over [`zed_kernel::Value`] with
//! private-field redaction so internal `local` struct fields cannot leak.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_intern::Interner;
use zed_kernel::Value;

/// Path step inside a structured [`ValueCursor`] traversal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValuePathStep {
    /// Named record/struct field selection.
    Field(String),
    /// Zero-based positional tuple/sequence element selection.
    Index(usize),
    /// Unwrapping a tagged atom payload (`#tag(payload)`).
    Payload(String),
}

/// Deterministic structured value traversal cursor with optional private-field
/// redaction so internal `local` struct fields cannot leak during inspection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueCursor {
    stack: Vec<Value>,
    steps: Vec<ValuePathStep>,
    redacted_fields: BTreeSet<String>,
}

impl ValueCursor {
    /// Creates a [`ValueCursor`] focused at `root` with no redacted fields.
    #[must_use]
    pub fn new(root: Value) -> Self {
        Self {
            stack: vec![root],
            steps: Vec::new(),
            redacted_fields: BTreeSet::new(),
        }
    }

    /// Creates a [`ValueCursor`] redacting all field names in `redacted_fields`.
    #[must_use]
    pub fn with_redacted_fields(root: Value, redacted_fields: BTreeSet<String>) -> Self {
        Self {
            stack: vec![root],
            steps: Vec::new(),
            redacted_fields,
        }
    }

    /// Resolves the currently focused [`Value`] in `O(1)` time.
    #[must_use]
    pub fn current(&self, _interner: &Interner) -> Option<&Value> {
        self.stack.last()
    }

    /// Returns the navigation path from root to the current value.
    #[must_use]
    pub fn path(&self) -> &[ValuePathStep] {
        &self.steps
    }

    /// Returns sorted visible field names of the current record, excluding redacted fields.
    #[must_use]
    pub fn visible_fields(&self, interner: &Interner) -> Vec<String> {
        let mut out: Vec<String> = match self.stack.last() {
            Some(Value::Record(fields)) => fields
                .keys()
                .map(|&k| interner.resolve_or_empty(k).to_owned())
                .filter(|k| !self.redacted_fields.contains(k.as_str()))
                .collect(),
            _ => Vec::new(),
        };
        out.sort();
        out
    }

    /// Enters public record field `name`, refusing redacted private fields (`None`).
    #[must_use]
    pub fn enter_field(&self, interner: &Interner, name: &str) -> Option<Self> {
        if self.redacted_fields.contains(name) {
            return None;
        }
        let sym = interner.get(name)?;
        let Some(Value::Record(fields)) = self.stack.last() else {
            return None;
        };
        let next = fields.get(&sym)?.clone();
        Some(self.push_step(next, ValuePathStep::Field(name.to_owned())))
    }

    /// Enters tuple/array element at `idx`.
    #[must_use]
    pub fn enter_index(&self, _interner: &Interner, idx: usize) -> Option<Self> {
        let Some(Value::Tuple(items)) = self.stack.last() else {
            return None;
        };
        let next = items.get(idx)?.clone();
        Some(self.push_step(next, ValuePathStep::Index(idx)))
    }

    /// Enters the first payload value of a tagged atom (`#tag(val)`).
    #[must_use]
    pub fn enter_payload(&self, interner: &Interner, tag: &str) -> Option<Self> {
        let Some(Value::Atom { name, payload }) = self.stack.last() else {
            return None;
        };
        if interner.resolve(*name) != Some(tag) {
            return None;
        }
        let next = payload.first()?.clone();
        Some(self.push_step(next, ValuePathStep::Payload(tag.to_owned())))
    }

    /// Moves up to the parent value (`None` at root).
    #[must_use]
    pub fn parent(&self) -> Option<Self> {
        if self.steps.is_empty() {
            return None;
        }
        let mut stack = self.stack.clone();
        let mut steps = self.steps.clone();
        stack.pop();
        steps.pop();
        Some(Self {
            stack,
            steps,
            redacted_fields: self.redacted_fields.clone(),
        })
    }

    fn push_step(&self, next: Value, step: ValuePathStep) -> Self {
        let mut stack = self.stack.clone();
        let mut steps = self.steps.clone();
        stack.push(next);
        steps.push(step);
        Self {
            stack,
            steps,
            redacted_fields: self.redacted_fields.clone(),
        }
    }
}
