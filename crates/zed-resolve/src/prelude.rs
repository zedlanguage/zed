//! Prelude configuration, canonical [`OverloadInterner`], and backwards-compatible
//! [`ScopeStack`].

use zed_ds::Arena;
use zed_hash::FastHashMap;
use zed_intern::{StringInterner, SymId};

use crate::model::{BindingId, DefId, OverloadSet, OverloadSetId, ResolveError};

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

/// Canonical deduplicating arena of [`OverloadSet`] values.
///
/// Keys strictly on `(name, complete_sorted_candidates)` so distinct overload
/// sets sharing a first arm and arity can never collide.
#[derive(Clone, Debug, Default)]
pub struct OverloadInterner {
    sets: Arena<OverloadSetId, OverloadSet>,
    /// Lookup-only deduplication index; never iterated in order-sensitive code.
    dedup: FastHashMap<(SymId, Vec<DefId>), OverloadSetId>,
}

impl OverloadInterner {
    /// Creates an empty overload interner.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Interns `(name, candidates)` after canonically sorting and deduplicating `candidates`.
    pub fn intern(&mut self, name: SymId, mut candidates: Vec<DefId>) -> OverloadSetId {
        candidates.sort_unstable();
        candidates.dedup();
        let key = (name, candidates);
        if let Some(&existing) = self.dedup.get(&key) {
            return existing;
        }
        let set = OverloadSet {
            name: key.0,
            candidates: key.1.clone(),
        };
        let id = self.sets.push(set);
        self.dedup.insert(key, id);
        id
    }

    /// Borrows an [`OverloadSet`] by handle.
    #[must_use]
    pub fn get(&self, id: OverloadSetId) -> Option<&OverloadSet> {
        self.sets.get(id)
    }

    /// Consumes the interner and returns the underlying flat arena.
    #[must_use]
    pub fn into_arena(self) -> Arena<OverloadSetId, OverloadSet> {
        self.sets
    }
}

/// Standard built-in primitive types registered in the default Zed prelude.
pub const STANDARD_PRELUDE_TYPES: &[&str] = &[
    "int",
    "rat",
    "f16",
    "bf16",
    "f32",
    "f64",
    "bool",
    "Utf8String",
    "Bytes",
    "Unit",
    "Never",
    "Any",
    "u8",
    "u16",
    "u32",
    "u64",
    "i8",
    "i16",
    "i32",
    "i64",
    "Float",
    "Num",
];

/// Standard overloadable prelude functions registered in the default Zed prelude.
pub const STANDARD_PRELUDE_FUNCS: &[&str] = &[
    "abs", "min", "max", "len", "map", "where", "foldl", "foldr", "round", "floor", "ceil",
    "trunc", "show", "print", "int", "f64", "f32",
];

/// Configuration specifying which prelude types and functions seed a [`crate::LexicalEnv`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PreludeConfig {
    /// Interned prelude type names.
    pub types: Vec<SymId>,
    /// Interned overloadable prelude function names.
    pub funcs: Vec<SymId>,
}

impl PreludeConfig {
    /// Creates an empty prelude with no pre-populated definitions.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// Creates the standard Zed prelude by interning built-in type and function names.
    #[must_use]
    pub fn standard(interner: &mut StringInterner) -> Self {
        let types = STANDARD_PRELUDE_TYPES
            .iter()
            .map(|&name| interner.intern(name))
            .collect();
        let funcs = STANDARD_PRELUDE_FUNCS
            .iter()
            .map(|&name| interner.intern(name))
            .collect();
        Self { types, funcs }
    }

    /// Adds a custom prelude type symbol.
    pub fn add_type(&mut self, name: SymId) {
        self.types.push(name);
    }

    /// Adds a custom overloadable prelude function symbol.
    pub fn add_func(&mut self, name: SymId) {
        self.funcs.push(name);
    }
}
