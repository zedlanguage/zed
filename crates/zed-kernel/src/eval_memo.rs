//! Per-function `@memoized` evaluation cache for `zed-kernel` (`R5-02b/fact-cache`,
//! `design/05-05 §4.1`), guaranteeing 4-way differential parity with native
//! Cranelift JIT and stripped AOT ELF binaries.

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;

use crate::eval::EvalSession;
use crate::family::FamilyArena;
use crate::fix_tx::value_contains_fix_pending;
use crate::keypath_hash::try_value_digest;
use crate::term::TermId;
use crate::value::Value;

/// Per-function `@memoized` registration table mapping each memoized function's
/// closure body [`TermId`] to a unique dense function identifier.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuncMemoTable {
    /// Maps a `@memoized` function's closure body [`TermId`] to its stable function ID.
    pub fn_bodies: FastHashMap<TermId, u32>,
}

impl FuncMemoTable {
    /// Creates an empty per-function memoization table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns `true` when no functions are registered for `@memoized` caching.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.fn_bodies.is_empty()
    }
}

/// Active per-session `@memoized` cache stored boxed on [`EvalSession`].
#[derive(Clone, Debug)]
pub(crate) struct FuncMemoState {
    table: FuncMemoTable,
    cache: FastHashMap<(u32, Digest), Value>,
    hits: u64,
    misses: u64,
}

impl FuncMemoState {
    pub(crate) fn new(table: FuncMemoTable) -> Self {
        Self {
            table,
            cache: FastHashMap::default(),
            hits: 0,
            misses: 0,
        }
    }
}

/// Outcome of probing the kernel `@memoized` table on closure invocation.
pub(crate) enum MemoLookup {
    /// Callee body is not registered as `@memoized`.
    NotMemoized,
    /// Cache hit: skip body evaluation and return the cached value directly.
    Hit(Value),
    /// Cache miss: evaluate body and store result under `(fn_id, key_digest)`.
    Miss { fn_id: u32, key_digest: Digest },
    /// Arguments were unhashable (e.g. closure or unbounded lazy family); run uncached.
    Skip,
}

fn resolve_for_memo_hash(val: &Value, families: &FamilyArena) -> Option<Value> {
    if value_contains_closure(val) {
        return None;
    }
    match val {
        Value::Lazy(fid) => {
            if let Some(root) = families.pvec_root(*fid) {
                let elems = families.pvecs.to_vec(root);
                let mut resolved = Vec::with_capacity(elems.len());
                for elem in &elems {
                    resolved.push(resolve_for_memo_hash(elem, families)?);
                }
                return Some(Value::Tuple(resolved));
            }
            if let Some(root) = families.pbytes_root(*fid) {
                return Some(Value::Bytes(families.pbytes.to_vec(root)));
            }
            None
        }
        other => Some(other.clone()),
    }
}

fn value_contains_closure(root: &Value) -> bool {
    let mut stack = vec![root];
    while let Some(v) = stack.pop() {
        match v {
            Value::Closure(_) => return true,
            Value::Tuple(xs) | Value::KeyPath(xs) | Value::Atom { payload: xs, .. } => {
                stack.extend(xs.iter());
            }
            Value::Record(fs) => stack.extend(fs.values()),
            Value::Family(m) => {
                for (k, val) in m {
                    stack.push(k);
                    stack.push(val);
                }
            }
            _ => {}
        }
    }
    false
}

fn hash_memo_args(
    fn_id: u32,
    args: &[Value],
    families: &FamilyArena,
    interner: Option<&Interner>,
) -> Option<Digest> {
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(0x5B);
    h.write_u32(fn_id);
    h.write_u64(args.len() as u64);
    for arg in args {
        let resolved = resolve_for_memo_hash(arg, families)?;
        let digest = try_value_digest(&resolved, interner).ok()?;
        h.write_digest(digest);
    }
    Some(h.finish())
}

impl EvalSession<'_, '_> {
    /// Attaches per-function `@memoized` caching to this evaluation session.
    #[must_use]
    pub fn with_func_memo(mut self, table: FuncMemoTable) -> Self {
        if !table.is_empty() {
            self.func_memo = Some(Box::new(FuncMemoState::new(table)));
        }
        self
    }

    /// Returns `(hits, misses)` recorded by `@memoized` calls in this session.
    #[must_use]
    pub fn memo_stats(&self) -> (u64, u64) {
        self.func_memo
            .as_ref()
            .map_or((0, 0), |s| (s.hits, s.misses))
    }

    pub(crate) fn lookup_memo_call(&mut self, body: TermId, args: &[Value]) -> MemoLookup {
        let fn_id = {
            let Some(state) = self.func_memo.as_ref() else {
                return MemoLookup::NotMemoized;
            };
            let Some(&id) = state.table.fn_bodies.get(&body) else {
                return MemoLookup::NotMemoized;
            };
            id
        };
        let Some(key_digest) = hash_memo_args(fn_id, args, &self.families, self.interner) else {
            return MemoLookup::Skip;
        };
        let Some(state) = self.func_memo.as_mut() else {
            return MemoLookup::NotMemoized;
        };
        if let Some(cached) = state.cache.get(&(fn_id, key_digest)).cloned() {
            state.hits += 1;
            return MemoLookup::Hit(cached);
        }
        state.misses += 1;
        MemoLookup::Miss { fn_id, key_digest }
    }

    pub(crate) fn store_memo_result(&mut self, fn_id: u32, key_digest: Digest, val: &Value) {
        if value_contains_fix_pending(val) || value_contains_closure(val) {
            return;
        }
        if let Some(state) = self.func_memo.as_mut() {
            state.cache.insert((fn_id, key_digest), val.clone());
        }
    }
}

#[cfg(test)]
#[path = "eval_memo_tests.rs"]
mod tests;
