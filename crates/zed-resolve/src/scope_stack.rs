//! Backwards-compatible lexical scope stack keyed by [`SymId`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::model::{BindingId, ResolveError};

/// Backwards-compatible lexical scope stack keyed by [`SymId`].
#[derive(Clone, Debug, Default)]
pub struct ScopeStack {
    frames: Vec<FastHashMap<SymId, BindingId>>,
    next_id: u32,
}

impl ScopeStack {
    /// Creates a stack with one root scope frame.
    #[must_use]
    pub fn new() -> Self {
        Self {
            frames: vec![FastHashMap::default()],
            next_id: 0,
        }
    }

    /// Enters a nested lexical scope.
    pub fn push_scope(&mut self) {
        self.frames.push(FastHashMap::default());
    }

    /// Exits the innermost lexical scope (preserving the root scope).
    pub fn pop_scope(&mut self) {
        if self.frames.len() > 1 {
            self.frames.pop();
        }
    }

    /// Binds `name` in the current innermost scope.
    pub fn define(&mut self, name: SymId) -> Result<BindingId, ResolveError> {
        let Some(top) = self.frames.last_mut() else {
            return Err(ResolveError::UnboundName(name));
        };
        if top.contains_key(&name) {
            return Err(ResolveError::DuplicateBinding(name));
        }
        let id = BindingId(self.next_id);
        self.next_id = self.next_id.saturating_add(1);
        top.insert(name, id);
        Ok(id)
    }

    /// Resolves `name` from innermost to outermost scope.
    #[must_use]
    pub fn lookup(&self, name: SymId) -> Option<BindingId> {
        for frame in self.frames.iter().rev() {
            if let Some(&id) = frame.get(&name) {
                return Some(id);
            }
        }
        None
    }
}
