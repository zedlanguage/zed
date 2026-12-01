//! Reversible lexical scope-sweep wrapper around [`SpellingIndex`].

use crate::interner::{StringInterner, SymId};
use crate::spelling::{SpellingIndex, Suggestion};

/// Reversible lexical scope-sweep wrapper around [`SpellingIndex`].
///
/// Tracks only symbols currently visible in active lexical scopes so typo
/// queries run in `O(log k + m * L)` per site without ever scanning invisible
/// symbols from sibling or exited scopes. Exiting a scope unbinds all symbols
/// introduced since the matching [`Self::enter_scope`] and reuses freed AVL
/// node slots.
#[derive(Clone, Debug, Default)]
pub struct SpellingScope {
    index: SpellingIndex,
    marks: Vec<usize>,
    bound: Vec<SymId>,
}

impl SpellingScope {
    /// Creates an empty lexical spelling scope.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates an empty scope pre-allocated for `symbols` and `approx_total_chars`.
    #[must_use]
    pub fn with_capacity(symbols: usize, approx_total_chars: usize) -> Self {
        Self {
            index: SpellingIndex::with_capacity(symbols, approx_total_chars),
            marks: Vec::new(),
            bound: Vec::with_capacity(symbols),
        }
    }

    /// Opens a nested lexical scope frame.
    pub fn enter_scope(&mut self) {
        self.marks.push(self.bound.len());
    }

    /// Makes `sym` visible in the current scope if not already visible in an
    /// enclosing scope. Returns `true` if newly added.
    pub fn bind(&mut self, interner: &StringInterner, sym: SymId) -> bool {
        if self.index.insert(interner, sym) {
            self.bound.push(sym);
            true
        } else {
            false
        }
    }

    /// Closes the innermost scope frame and unbinds every symbol added within it.
    /// Returns `false` if no scope frame is currently open.
    pub fn exit_scope(&mut self, interner: &StringInterner) -> bool {
        let Some(mark) = self.marks.pop() else {
            return false;
        };
        while self.bound.len() > mark {
            if let Some(sym) = self.bound.pop() {
                let _ = self.index.remove(interner, sym);
            }
        }
        true
    }

    /// Returns the number of currently open nested scope frames.
    #[must_use]
    pub fn scope_depth(&self) -> usize {
        self.marks.len()
    }

    /// Returns the number of distinct visible symbols currently indexed.
    #[must_use]
    pub fn len(&self) -> usize {
        self.index.len()
    }

    /// Returns `true` when no visible symbols are indexed.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    /// Returns `true` if `sym` is currently visible in this scope.
    #[must_use]
    pub fn contains(&self, sym: SymId) -> bool {
        self.index.contains(sym)
    }

    /// Clears all bindings and scope frames while retaining allocated storage.
    pub fn clear(&mut self) {
        self.index.clear();
        self.marks.clear();
        self.bound.clear();
    }

    /// Returns a shared reference to the underlying visible-only [`SpellingIndex`].
    #[must_use]
    pub fn as_index(&self) -> &SpellingIndex {
        &self.index
    }

    /// Returns up to `max_results` deterministic visible suggestions for `query`.
    #[must_use]
    pub fn suggest(
        &self,
        interner: &StringInterner,
        query: &str,
        max_results: usize,
    ) -> Vec<Suggestion> {
        self.index.suggest(interner, query, max_results)
    }

    /// Returns up to `max_results` deterministic non-exact visible suggestions.
    #[must_use]
    pub fn suggest_typos(
        &self,
        interner: &StringInterner,
        query: &str,
        max_results: usize,
    ) -> Vec<Suggestion> {
        self.index.suggest_typos(interner, query, max_results)
    }

    /// Returns the single highest-ranked visible suggestion for `query`, if any.
    #[must_use]
    pub fn nearest(&self, interner: &StringInterner, query: &str) -> Option<Suggestion> {
        self.index.nearest(interner, query)
    }
}
