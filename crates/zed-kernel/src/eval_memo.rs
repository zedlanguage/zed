//! Per-function `@memoized` evaluation cache for `zed-kernel` (`R5-02b/fact-cache`,
//! `design/05-05 §4.1`), guaranteeing 4-way differential parity with native
//! Cranelift JIT and stripped AOT ELF binaries.

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};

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

enum MemoResolveStep {
    Enter(Value),
    FinishTuple(usize),
    FinishKeyPath(usize),
    FinishAtom(SymId, usize),
    FinishRecord(Vec<SymId>),
    FinishFamily(usize),
}

fn resolve_for_memo_hash(root: &Value, families: &FamilyArena) -> Option<Value> {
    if is_memo_scalar(root) {
        return Some(root.clone());
    }
    if value_contains_closure(root) {
        return None;
    }
    let mut work = vec![MemoResolveStep::Enter(root.clone())];
    let mut out: Vec<Value> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            MemoResolveStep::Enter(v) => push_memo_value(v, families, &mut work, &mut out)?,
            MemoResolveStep::FinishTuple(n) => {
                let start = out.len().checked_sub(n)?;
                let elems = out.split_off(start);
                out.push(Value::Tuple(elems));
            }
            MemoResolveStep::FinishKeyPath(n) => {
                let start = out.len().checked_sub(n)?;
                let elems = out.split_off(start);
                out.push(Value::KeyPath(elems));
            }
            MemoResolveStep::FinishAtom(name, n) => {
                let start = out.len().checked_sub(n)?;
                let payload = out.split_off(start);
                out.push(Value::Atom { name, payload });
            }
            MemoResolveStep::FinishRecord(keys) => {
                let start = out.len().checked_sub(keys.len())?;
                let vals = out.split_off(start);
                let mut map = BTreeMap::new();
                for (k, v) in keys.into_iter().zip(vals) {
                    map.insert(k, v);
                }
                out.push(Value::Record(map));
            }
            MemoResolveStep::FinishFamily(n) => {
                let start = out.len().checked_sub(n.checked_mul(2)?)?;
                let mut pairs = out.split_off(start).into_iter();
                let mut map = BTreeMap::new();
                while let (Some(k), Some(v)) = (pairs.next(), pairs.next()) {
                    map.insert(k, v);
                }
                out.push(Value::Family(map));
            }
        }
    }
    out.pop()
}

fn is_memo_scalar(v: &Value) -> bool {
    matches!(
        v,
        Value::Unit
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Rat(_)
            | Value::F64(_)
            | Value::Str(_)
            | Value::Bytes(_)
            | Value::Range(_)
            | Value::IntervalSet(_)
            | Value::UnboundKey
    )
}

fn push_memo_value(
    mut val: Value,
    families: &FamilyArena,
    work: &mut Vec<MemoResolveStep>,
    out: &mut Vec<Value>,
) -> Option<()> {
    match val {
        Value::Closure(_) => return None,
        Value::Lazy(fid) => {
            if let Some(root) = families.pvec_root(fid) {
                let elems = families.pvecs.to_vec(root);
                work.push(MemoResolveStep::FinishTuple(elems.len()));
                for elem in elems.into_iter().rev() {
                    work.push(MemoResolveStep::Enter(elem));
                }
                return Some(());
            }
            if let Some(root) = families.pbytes_root(fid) {
                out.push(Value::Bytes(families.pbytes.to_vec(root)));
                return Some(());
            }
            return None;
        }
        Value::Tuple(ref mut xs) => {
            let elems = std::mem::take(xs);
            work.push(MemoResolveStep::FinishTuple(elems.len()));
            for elem in elems.into_iter().rev() {
                work.push(MemoResolveStep::Enter(elem));
            }
        }
        Value::KeyPath(ref mut xs) => {
            let elems = std::mem::take(xs);
            work.push(MemoResolveStep::FinishKeyPath(elems.len()));
            for elem in elems.into_iter().rev() {
                work.push(MemoResolveStep::Enter(elem));
            }
        }
        Value::Atom {
            name,
            ref mut payload,
        } => {
            let elems = std::mem::take(payload);
            work.push(MemoResolveStep::FinishAtom(name, elems.len()));
            for elem in elems.into_iter().rev() {
                work.push(MemoResolveStep::Enter(elem));
            }
        }
        Value::Record(ref mut fs) => {
            let map = std::mem::take(fs);
            let mut keys = Vec::with_capacity(map.len());
            let mut vals = Vec::with_capacity(map.len());
            for (k, v) in map {
                keys.push(k);
                vals.push(v);
            }
            work.push(MemoResolveStep::FinishRecord(keys));
            for v in vals.into_iter().rev() {
                work.push(MemoResolveStep::Enter(v));
            }
        }
        Value::Family(ref mut m) => {
            let map = std::mem::take(m);
            work.push(MemoResolveStep::FinishFamily(map.len()));
            let entries: Vec<(Value, Value)> = map.into_iter().collect();
            for (k, v) in entries.into_iter().rev() {
                work.push(MemoResolveStep::Enter(v));
                work.push(MemoResolveStep::Enter(k));
            }
        }
        other => out.push(other),
    }
    Some(())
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

#[cfg(test)]
fn hash_memo_args(
    fn_id: u32,
    args: &[Value],
    families: &FamilyArena,
    interner: Option<&Interner>,
) -> Option<Digest> {
    hash_memo_call_key(fn_id, &BTreeMap::new(), args, families, interner)
}

fn write_sym_for_memo(h: &mut Hasher, sym: SymId, interner: Option<&Interner>) {
    if let Some(i) = interner {
        h.write_str(i.resolve_or_empty(sym));
    } else {
        h.write_u32(sym.0);
    }
}

fn push_sorted_captures<'a>(
    stack: &mut Vec<(SymId, &'a Value)>,
    caps: &'a BTreeMap<SymId, Value>,
    interner: Option<&Interner>,
) {
    let mut entries: Vec<(Option<&str>, SymId, &'a Value)> = caps
        .iter()
        .map(|(&k, v)| (interner.map(|i| i.resolve_or_empty(k)), k, v))
        .collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
    for (_, sym, val) in entries.into_iter().rev() {
        stack.push((sym, val));
    }
}

fn hash_captures_for_memo(
    h: &mut Hasher,
    root_captures: &BTreeMap<SymId, Value>,
    families: &FamilyArena,
    interner: Option<&Interner>,
) -> Option<()> {
    let mut stack: Vec<(SymId, &Value)> = Vec::new();
    h.write_tag(0x5C);
    h.write_u64(root_captures.len() as u64);
    push_sorted_captures(&mut stack, root_captures, interner);
    while let Some((sym, val)) = stack.pop() {
        write_sym_for_memo(h, sym, interner);
        if let Value::Closure(clo) = val {
            h.write_tag(0x5D);
            h.write_u32(clo.body.0);
            h.write_u64(clo.params.len() as u64);
            for &param in &clo.params {
                write_sym_for_memo(h, param, interner);
            }
            h.write_u64(clo.captures.len() as u64);
            push_sorted_captures(&mut stack, &clo.captures, interner);
        } else {
            h.write_tag(0x5E);
            let resolved = resolve_for_memo_hash(val, families)?;
            let digest = try_value_digest(&resolved, interner).ok()?;
            h.write_digest(digest);
        }
    }
    Some(())
}

fn hash_memo_call_key(
    fn_id: u32,
    captures: &BTreeMap<SymId, Value>,
    args: &[Value],
    families: &FamilyArena,
    interner: Option<&Interner>,
) -> Option<Digest> {
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(0x5B);
    h.write_u32(fn_id);
    if !captures.is_empty() {
        hash_captures_for_memo(&mut h, captures, families, interner)?;
    }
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

    #[cfg(test)]
    pub(crate) fn lookup_memo_call(&mut self, body: TermId, args: &[Value]) -> MemoLookup {
        self.lookup_memo_call_with_captures(body, &BTreeMap::new(), args)
    }

    pub(crate) fn lookup_memo_call_with_captures(
        &mut self,
        body: TermId,
        captures: &BTreeMap<SymId, Value>,
        args: &[Value],
    ) -> MemoLookup {
        let Self {
            func_memo,
            families,
            interner,
            ..
        } = self;
        let Some(state) = func_memo.as_mut() else {
            return MemoLookup::NotMemoized;
        };
        let Some(&fn_id) = state.table.fn_bodies.get(&body) else {
            return MemoLookup::NotMemoized;
        };
        let Some(key_digest) = hash_memo_call_key(fn_id, captures, args, families, *interner)
        else {
            return MemoLookup::Skip;
        };
        if let Some(cached) = state.cache.get(&(fn_id, key_digest)).cloned() {
            state.hits += 1;
            return MemoLookup::Hit(cached);
        }
        state.misses += 1;
        MemoLookup::Miss { fn_id, key_digest }
    }

    pub(crate) fn store_memo_result(&mut self, fn_id: u32, key_digest: Digest, val: &Value) {
        if self.any_fuel_scope_tripped()
            || self.in_fix_discovery()
            || self.tx_journal_depth > 0
            || value_contains_fix_pending(val)
            || value_contains_closure(val)
        {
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
