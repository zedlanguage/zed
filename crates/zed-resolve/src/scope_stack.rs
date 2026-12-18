//! Backwards-compatible `O(1)`-lookup lexical scope stack keyed by [`SymId`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::model::{BindingId, ResolveError};

/// Backwards-compatible lexical scope stack keyed by [`SymId`].
///
/// Uses per-symbol binding stacks plus a scope undo trail so `push_scope`,
/// `define`, `lookup`, and `pop_scope` are amortized `O(1)` regardless of
/// lexical nesting depth.
#[derive(Clone, Debug)]
pub struct ScopeStack {
    bindings: FastHashMap<SymId, Vec<(usize, BindingId)>>,
    trail: Vec<SymId>,
    scope_marks: Vec<usize>,
    next_id: u32,
}

impl Default for ScopeStack {
    fn default() -> Self {
        Self::new()
    }
}

impl ScopeStack {
    /// Creates a stack with one root scope frame.
    #[must_use]
    pub fn new() -> Self {
        Self {
            bindings: FastHashMap::default(),
            trail: Vec::new(),
            scope_marks: vec![0],
            next_id: 0,
        }
    }

    /// Enters a nested lexical scope.
    #[inline]
    pub fn push_scope(&mut self) {
        self.scope_marks.push(self.trail.len());
    }

    /// Exits the innermost lexical scope (preserving the root scope).
    pub fn pop_scope(&mut self) {
        if self.scope_marks.len() > 1
            && let Some(mark) = self.scope_marks.pop()
        {
            while self.trail.len() > mark {
                if let Some(sym) = self.trail.pop()
                    && let Some(stack) = self.bindings.get_mut(&sym)
                {
                    let _ = stack.pop();
                }
            }
        }
    }

    /// Binds `name` in the current innermost scope.
    pub fn define(&mut self, name: SymId) -> Result<BindingId, ResolveError> {
        let depth = self.scope_marks.len();
        let stack = self.bindings.entry(name).or_default();
        if stack.last().is_some_and(|&(d, _)| d == depth) {
            return Err(ResolveError::DuplicateBinding(name));
        }
        let id = BindingId(self.next_id);
        self.next_id = self.next_id.saturating_add(1);
        stack.push((depth, id));
        self.trail.push(name);
        Ok(id)
    }

    /// Resolves `name` from innermost to outermost scope in `O(1)` time.
    #[inline]
    #[must_use]
    pub fn lookup(&self, name: SymId) -> Option<BindingId> {
        self.bindings
            .get(&name)
            .and_then(|stack| stack.last().map(|&(_, id)| id))
    }
}
