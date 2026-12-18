//! Per-function `@memoized` evaluation cache for `zed-kernel` (`R5-02b/fact-cache`,
//! `design/05-05 §4.1`), guaranteeing 4-way differential parity with native
//! Cranelift JIT and stripped AOT ELF binaries.

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};

use crate::eval::EvalSession;
use crate::family::{FamilyArena, LazyFamilyNode};
use crate::fix_tx::value_contains_fix_pending;
use crate::keypath_hash::try_value_digest;
use crate::term::TermId;
use crate::value::Value;

/// Distinct BLAKE3 tag for materialized `PVec` (`Array`/`Seq`) memo keys,
/// preventing hash collisions with `Value::Tuple` (`tag = 8`).
const MEMO_TAG_PVEC: u8 = 0x5F;
/// Distinct BLAKE3 tag for persistent `Set` (`is_pset`) memo keys,
/// preventing hash collisions with `Map` (`tag = 12`).
const MEMO_TAG_PSET: u8 = 0x5A;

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

enum MemoHashStep {
    Enter(Value),
    FinishSeq { tag: u8, count: usize },
    FinishAtom { name: SymId, count: usize },
    FinishRecord { keys: Vec<SymId> },
    FinishFamily { tag: u8, count: usize },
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

fn hash_memo_value(
    root: &Value,
    families: &FamilyArena,
    interner: Option<&Interner>,
) -> Option<Digest> {
    if is_memo_scalar(root) {
        return try_value_digest(root, interner).ok();
    }
    let mut work = vec![MemoHashStep::Enter(root.clone())];
    let mut results: Vec<Digest> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            MemoHashStep::Enter(v) => {
                enter_memo_hash(v, families, interner, &mut work, &mut results)?;
            }
            finish => {
                let d = finish_memo_hash(finish, interner, &mut results)?;
                results.push(d);
            }
        }
    }
    results.pop()
}

fn enter_memo_hash(
    mut val: Value,
    families: &FamilyArena,
    interner: Option<&Interner>,
    work: &mut Vec<MemoHashStep>,
    results: &mut Vec<Digest>,
) -> Option<()> {
    match val {
        Value::Closure(_) => return None,
        Value::Lazy(fid) => {
            if let Some(root) = families.pvec_root(fid) {
                push_seq_hash(MEMO_TAG_PVEC, families.pvecs.to_vec(root), work);
                return Some(());
            }
            if let Some(root) = families.pbytes_root(fid) {
                let bytes = Value::Bytes(families.pbytes.to_vec(root));
                results.push(try_value_digest(&bytes, interner).ok()?);
                return Some(());
            }
            let tag = if families.is_pset(fid) {
                MEMO_TAG_PSET
            } else {
                12
            };
            match families.get(fid)? {
                LazyFamilyNode::PMap { root } => {
                    push_family_pairs(tag, families.pmaps.to_entries(*root), work);
                    return Some(());
                }
                LazyFamilyNode::Concrete { entries, .. } => {
                    push_family_pairs(tag, entries.clone().into_iter().collect(), work);
                    return Some(());
                }
                LazyFamilyNode::Range(r) => {
                    let rng = Value::Range(r.clone());
                    results.push(try_value_digest(&rng, interner).ok()?);
                    return Some(());
                }
                _ => return None,
            }
        }
        Value::Tuple(ref mut xs) => push_seq_hash(8, std::mem::take(xs), work),
        Value::KeyPath(ref mut xs) => push_seq_hash(10, std::mem::take(xs), work),
        Value::Atom {
            name,
            ref mut payload,
        } => {
            let elems = std::mem::take(payload);
            work.push(MemoHashStep::FinishAtom {
                name,
                count: elems.len(),
            });
            for elem in elems.into_iter().rev() {
                work.push(MemoHashStep::Enter(elem));
            }
        }
        Value::Record(ref mut fs) => {
            let map = std::mem::take(fs);
            let mut entries: Vec<(Option<&str>, SymId, Value)> = map
                .into_iter()
                .map(|(k, v)| (interner.map(|i| i.resolve_or_empty(k)), k, v))
                .collect();
            entries.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
            let keys: Vec<SymId> = entries.iter().map(|(_, k, _)| *k).collect();
            work.push(MemoHashStep::FinishRecord { keys });
            for (_, _, v) in entries.into_iter().rev() {
                work.push(MemoHashStep::Enter(v));
            }
        }
        Value::Family(ref mut m) => {
            push_family_pairs(12, std::mem::take(m).into_iter().collect(), work);
        }
        leaf => results.push(try_value_digest(&leaf, interner).ok()?),
    }
    Some(())
}

fn push_family_pairs(tag: u8, pairs: Vec<(Value, Value)>, work: &mut Vec<MemoHashStep>) {
    work.push(MemoHashStep::FinishFamily {
        tag,
        count: pairs.len(),
    });
    for (k, v) in pairs.into_iter().rev() {
        work.push(MemoHashStep::Enter(v));
        work.push(MemoHashStep::Enter(k));
    }
}

fn push_seq_hash(tag: u8, elems: Vec<Value>, work: &mut Vec<MemoHashStep>) {
    work.push(MemoHashStep::FinishSeq {
        tag,
        count: elems.len(),
    });
    for elem in elems.into_iter().rev() {
        work.push(MemoHashStep::Enter(elem));
    }
}

fn finish_memo_hash(
    step: MemoHashStep,
    interner: Option<&Interner>,
    results: &mut Vec<Digest>,
) -> Option<Digest> {
    let mut h = Hasher::new(Domain::Value);
    match step {
        MemoHashStep::FinishSeq { tag, count } => {
            let start = results.len().checked_sub(count)?;
            h.write_tag(tag);
            h.write_u64(count as u64);
            for d in results.drain(start..) {
                h.write_digest(d);
            }
        }
        MemoHashStep::FinishAtom { name, count } => {
            let start = results.len().checked_sub(count)?;
            h.write_tag(7);
            write_sym_for_memo(&mut h, name, interner);
            h.write_u64(count as u64);
            for d in results.drain(start..) {
                h.write_digest(d);
            }
        }
        MemoHashStep::FinishRecord { keys } => {
            let start = results.len().checked_sub(keys.len())?;
            h.write_tag(9);
            h.write_u64(keys.len() as u64);
            for (k, d) in keys.into_iter().zip(results.drain(start..)) {
                write_sym_for_memo(&mut h, k, interner);
                h.write_digest(d);
            }
        }
        MemoHashStep::FinishFamily { tag, count } => {
            let start = results.len().checked_sub(count.checked_mul(2)?)?;
            let mut pairs: Vec<(Digest, Digest)> = Vec::with_capacity(count);
            let mut it = results.drain(start..);
            while let (Some(kd), Some(vd)) = (it.next(), it.next()) {
                pairs.push((kd, vd));
            }
            drop(it);
            pairs.sort_unstable();
            h.write_tag(tag);
            h.write_u64(pairs.len() as u64);
            for (kd, vd) in pairs {
                h.write_digest(kd);
                h.write_digest(vd);
            }
        }
        MemoHashStep::Enter(_) => return None,
    }
    Some(h.finish())
}

#[cfg(test)]
fn value_contains_closure(root: &Value) -> bool {
    value_contains_closure_in_arena(root, &FamilyArena::new())
}

fn value_contains_closure_in_arena(root: &Value, families: &FamilyArena) -> bool {
    let mut stack: Vec<Value> = vec![root.clone()];
    while let Some(v) = stack.pop() {
        match &v {
            Value::Closure(_) => return true,
            Value::Tuple(xs) | Value::KeyPath(xs) | Value::Atom { payload: xs, .. } => {
                stack.extend(xs.iter().cloned());
            }
            Value::Record(fs) => stack.extend(fs.values().cloned()),
            Value::Family(m) => stack.extend(m.keys().cloned().chain(m.values().cloned())),
            Value::Lazy(fid) => {
                if let Some(r) = families.pvec_root(*fid) {
                    stack.extend(families.pvecs.to_vec(r));
                } else if let Some(LazyFamilyNode::PMap { root: r }) = families.get(*fid) {
                    for (k, val) in families.pmaps.to_entries(*r) {
                        stack.push(k);
                        stack.push(val);
                    }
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
            let digest = hash_memo_value(val, families, interner)?;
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
        let digest = hash_memo_value(arg, families, interner)?;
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
            || value_contains_closure_in_arena(val, &self.families)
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
