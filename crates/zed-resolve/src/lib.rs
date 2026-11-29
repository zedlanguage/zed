//! Lexical name resolution and acyclic unit import-graph verification.
//!
//! Uses `SymId`-keyed scope stacks and iterative DFS cycle detection so module
//! resolution stays deterministic and `O(V + E)` with zero recursion blowup.

use std::collections::BTreeMap;

use thiserror::Error;
use zed_hash::FastHashMap;
use zed_intern::SymId;

/// Unique identifier for a resolved binding in a unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BindingId(pub u32);

/// Errors detected during name or module-import resolution.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ResolveError {
    /// Two declarations in the same scope share the same name.
    #[error("duplicate binding `{0:?}` in scope")]
    DuplicateBinding(SymId),
    /// Referenced a name that is not bound in any enclosing scope.
    #[error("unbound identifier `{0:?}`")]
    UnboundName(SymId),
    /// Detected a cycle in the module import graph.
    #[error("cyclic unit imports detected involving `{0:?}`")]
    ImportCycle(SymId),
}

/// Lexical scope stack backed by `SymId` lookup tables.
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

/// Verifies that a unit import graph is strictly acyclic in `O(V + E)` using iterative DFS.
pub fn verify_acyclic_imports(edges: &BTreeMap<SymId, Vec<SymId>>) -> Result<(), ResolveError> {
    // 0 = unvisited, 1 = visiting (on stack), 2 = finished
    let mut state: FastHashMap<SymId, u8> = FastHashMap::default();
    let mut stack: Vec<(SymId, usize)> = Vec::new();

    for &start in edges.keys() {
        if state.get(&start).copied().unwrap_or(0) != 0 {
            continue;
        }
        state.insert(start, 1);
        stack.push((start, 0));

        while let Some((node, idx)) = stack.last_mut() {
            let current = *node;
            let neighbors = edges.get(&current).map_or(&[][..], Vec::as_slice);
            if *idx < neighbors.len() {
                let next = neighbors[*idx];
                *idx += 1;
                match state.get(&next).copied().unwrap_or(0) {
                    1 => return Err(ResolveError::ImportCycle(next)),
                    0 => {
                        state.insert(next, 1);
                        stack.push((next, 0));
                    }
                    _ => {}
                }
            } else {
                state.insert(current, 2);
                stack.pop();
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;

    use super::*;

    #[test]
    fn scope_stack_handles_shadowing_and_duplicates() {
        let mut interner = Interner::new();
        let x = interner.intern("x");
        let mut scopes = ScopeStack::new();
        let outer = scopes.define(x).unwrap();
        assert_eq!(scopes.define(x), Err(ResolveError::DuplicateBinding(x)));
        scopes.push_scope();
        let inner = scopes.define(x).unwrap();
        assert_ne!(outer, inner);
        assert_eq!(scopes.lookup(x), Some(inner));
        scopes.pop_scope();
        assert_eq!(scopes.lookup(x), Some(outer));
    }

    #[test]
    fn import_graph_rejects_cycles_and_accepts_dags() {
        let mut interner = Interner::new();
        let a = interner.intern("a");
        let b = interner.intern("b");
        let c = interner.intern("c");

        let dag = BTreeMap::from([(a, vec![b, c]), (b, vec![c]), (c, vec![])]);
        assert_eq!(verify_acyclic_imports(&dag), Ok(()));

        let cyclic = BTreeMap::from([(a, vec![b]), (b, vec![c]), (c, vec![a])]);
        assert!(matches!(
            verify_acyclic_imports(&cyclic),
            Err(ResolveError::ImportCycle(_))
        ));
    }
}
