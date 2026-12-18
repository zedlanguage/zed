//! Safe per-context generational DBSP handle table and linear Z-set operators
//! backing [`crate::abi_dbsp`] (`R5-02a/zset`, `R5-02a/delay-op`, `R5-03/ddg-rt-wave`).

#![forbid(unsafe_code)]

use crate::abi_dbsp_state::{NestedReachHandle, SlidingWindowState, WaveScopeState};
use crate::abi_dbsp_word::DbspVal;
use crate::dbsp::{
    DbspError, DbspPlanHandle, LatePolicy, TumblingWindow, ZDelay, ZDifferentiator, ZIntegrator,
};
use crate::heap::{ObjTag, RtError, RtHeap};
use crate::word::Word;
use crate::zset::{ZBatch, ZEntry, ZSetError};

/// Predicate discriminant for [`eval_zset_filter`].
pub const FILTER_ALWAYS_TRUE: u32 = 0;
/// Retain entries where `val > param`.
pub const FILTER_VAL_GT: u32 = 1;
/// Retain entries where `val < param`.
pub const FILTER_VAL_LT: u32 = 2;
/// Retain entries where `key >= param`.
pub const FILTER_KEY_GE: u32 = 3;
/// Retain entries where `key < param`.
pub const FILTER_KEY_LT: u32 = 4;
/// Retain entries where `val.rem_euclid(param) == 0` (`param > 0`).
pub const FILTER_VAL_MOD_ZERO: u32 = 5;
/// Retain entries where `weight > 0`.
pub const FILTER_POS_WEIGHT: u32 = 6;

/// Map discriminant for [`eval_zset_map`].
pub const MAP_IDENTITY: u32 = 0;
/// Map `(k, v) -> (k, v + param)` with checked `i64` arithmetic.
pub const MAP_ADD_VAL: u32 = 1;
/// Map `(k, v) -> (k, v * param)` with checked `i64` arithmetic.
pub const MAP_MUL_VAL: u32 = 2;
/// Map `(k, v) -> (k + param, v)` with checked `i64` arithmetic.
pub const MAP_ADD_KEY: u32 = 3;
/// Map `(k, v) -> (k * param, v)` with checked `i64` arithmetic.
pub const MAP_MUL_KEY: u32 = 4;
/// Map `(k, v) -> (k.rem_euclid(param), v)` (`param > 0`, many-to-one).
pub const MAP_KEY_MOD: u32 = 5;

/// Evaluates a linear Z-set filter (`L^Δ = L`) with checked modulo safety.
pub fn eval_zset_filter(
    batch: &ZBatch<i64, i64>,
    pred_tag: u32,
    param: i64,
) -> Result<ZBatch<i64, i64>, DbspError> {
    if pred_tag == FILTER_VAL_MOD_ZERO && param <= 0 {
        return Err(DbspError::InvalidWaveOrder {
            reason: "zset filter modulo predicate requires positive modulus",
        });
    }
    if pred_tag > FILTER_POS_WEIGHT {
        return Err(DbspError::InvalidWaveOrder {
            reason: "unknown zset filter predicate tag",
        });
    }
    if batch.is_empty() {
        return Ok(ZBatch::empty());
    }
    if pred_tag == FILTER_ALWAYS_TRUE {
        return Ok(batch.clone());
    }
    let mut out = Vec::with_capacity(batch.len());
    for e in batch.entries() {
        let keep = match pred_tag {
            FILTER_ALWAYS_TRUE => true,
            FILTER_VAL_GT => e.val > param,
            FILTER_VAL_LT => e.val < param,
            FILTER_KEY_GE => e.key >= param,
            FILTER_KEY_LT => e.key < param,
            FILTER_VAL_MOD_ZERO => e.val.rem_euclid(param) == 0,
            _ => e.weight > 0,
        };
        if keep {
            out.push(e.clone());
        }
    }
    Ok(ZBatch::from_canonical_vec(out))
}

/// Evaluates a linear Z-set map (`L^Δ = L`) with checked `i64` arithmetic and
/// canonical weight consolidation.
pub fn eval_zset_map(
    batch: &ZBatch<i64, i64>,
    map_tag: u32,
    param: i64,
) -> Result<ZBatch<i64, i64>, DbspError> {
    if map_tag == MAP_KEY_MOD && param <= 0 {
        return Err(DbspError::InvalidWaveOrder {
            reason: "zset map KeyMod requires positive modulus",
        });
    }
    if map_tag > MAP_KEY_MOD {
        return Err(DbspError::InvalidWaveOrder {
            reason: "unknown zset map operator tag",
        });
    }
    if batch.is_empty() {
        return Ok(ZBatch::empty());
    }
    if map_tag == MAP_IDENTITY {
        return Ok(batch.clone());
    }
    let ovf = || ZSetError::WeightOverflow;
    let mut mapped = Vec::with_capacity(batch.len());
    for e in batch.entries() {
        let (k, v) = match map_tag {
            MAP_ADD_VAL => (e.key, e.val.checked_add(param).ok_or_else(ovf)?),
            MAP_MUL_VAL => (e.key, e.val.checked_mul(param).ok_or_else(ovf)?),
            MAP_ADD_KEY => (e.key.checked_add(param).ok_or_else(ovf)?, e.val),
            MAP_MUL_KEY => (e.key.checked_mul(param).ok_or_else(ovf)?, e.val),
            _ => (e.key.rem_euclid(param), e.val),
        };
        mapped.push(ZEntry::new(k, v, e.weight));
    }
    let order_preserving = matches!(map_tag, MAP_ADD_VAL | MAP_ADD_KEY)
        || (matches!(map_tag, MAP_MUL_VAL | MAP_MUL_KEY) && param > 0);
    if order_preserving {
        Ok(ZBatch::from_canonical_vec(mapped))
    } else {
        Ok(ZBatch::from_unsorted(mapped)?)
    }
}

/// Typed stateful DBSP object stored inside a generational [`DbspRegistry`] slot.
pub enum DbspSlot {
    /// Canonical sorted signed-weight Z-set batch (`ZBatch<i64, i64>`).
    ZSet(ZBatch<i64, i64>),
    /// Bounded `z^{-k}` delay operator ring (`k >= 1`).
    Delay(ZDelay<i64, i64>),
    /// Persistent PAM-backed stream integrator (`I`).
    Integrator(ZIntegrator<i64, i64>),
    /// Single-wave stream differentiator (`D`).
    Differentiator(ZDifferentiator<i64, i64>),
    /// Event-time tumbling window with watermark closure.
    TumblingWindow(TumblingWindow<i64, i64>),
    /// Event-time bounded sliding window with watermark closure.
    SlidingWindow(SlidingWindowState),
    /// Scoped hierarchical `WaveStamp` handle.
    WaveScope(WaveScopeState),
    /// Statically witnessed 2D DBSP nested fixpoint reachability runner.
    NestedFix(NestedReachHandle),
    /// Long-lived multi-output transactional DBSP plan handle.
    Plan(Box<DbspPlanHandle>),
}

struct RegistryEntry {
    generation: u32,
    slot: Option<DbspSlot>,
}

/// Per-`RtContext` generational handle table for stateful DBSP C-ABI handles.
///
/// Handle encoding: `((generation as u64) << 32) | ((index as u64) + 1)` so `0` is
/// unconditionally the invalid/error sentinel handle.
#[derive(Default)]
pub struct DbspRegistry {
    entries: Vec<RegistryEntry>,
    free_list: Vec<u32>,
    live: u64,
}

impl DbspRegistry {
    /// Creates an empty DBSP handle registry with zero initial allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
            free_list: Vec::new(),
            live: 0,
        }
    }

    /// Returns the count of currently live DBSP handles in this context.
    #[inline]
    #[must_use]
    pub const fn live_handles(&self) -> u64 {
        self.live
    }

    /// Allocates a new generational handle storing `slot` (`0` on capacity overflow).
    pub fn insert(&mut self, slot: DbspSlot) -> u64 {
        if let Some(idx) = self.free_list.pop() {
            let entry = &mut self.entries[idx as usize];
            entry.slot = Some(slot);
            self.live += 1;
            return encode_handle(idx, entry.generation);
        }
        let Ok(idx) = u32::try_from(self.entries.len()) else {
            return 0;
        };
        if idx == u32::MAX {
            return 0;
        }
        self.entries.push(RegistryEntry {
            generation: 1,
            slot: Some(slot),
        });
        self.live += 1;
        encode_handle(idx, 1)
    }

    /// Frees `handle`, advancing its slot generation to poison stale uses.
    pub fn free(&mut self, handle: u64) -> bool {
        let Some((idx, gen_tag)) = decode_handle(handle) else {
            return false;
        };
        let Some(entry) = self.entries.get_mut(idx as usize) else {
            return false;
        };
        if entry.generation != gen_tag || entry.slot.is_none() {
            return false;
        }
        entry.slot = None;
        entry.generation = entry.generation.wrapping_add(1).max(1);
        self.free_list.push(idx);
        self.live -= 1;
        true
    }

    /// Borrows the live [`DbspSlot`] addressed by `handle`.
    #[inline]
    #[must_use]
    pub fn get(&self, handle: u64) -> Option<&DbspSlot> {
        let (idx, gen_tag) = decode_handle(handle)?;
        let entry = self.entries.get(idx as usize)?;
        if entry.generation == gen_tag {
            entry.slot.as_ref()
        } else {
            None
        }
    }

    /// Mutably borrows the live [`DbspSlot`] addressed by `handle`.
    #[inline]
    #[must_use]
    pub fn get_mut(&mut self, handle: u64) -> Option<&mut DbspSlot> {
        let (idx, gen_tag) = decode_handle(handle)?;
        let entry = self.entries.get_mut(idx as usize)?;
        if entry.generation == gen_tag {
            entry.slot.as_mut()
        } else {
            None
        }
    }

    /// Borrows two distinct slots simultaneously (`None` if either is invalid or equal).
    pub fn get_pair_mut(&mut self, a: u64, b: u64) -> Option<(&mut DbspSlot, &mut DbspSlot)> {
        let (ia, ga) = decode_handle(a)?;
        let (ib, gb) = decode_handle(b)?;
        if ia == ib {
            return None;
        }
        let len = self.entries.len();
        let (ua, ub) = (ia as usize, ib as usize);
        if ua >= len || ub >= len {
            return None;
        }
        if ua < ub {
            let (lo, hi) = self.entries.split_at_mut(ub);
            let (ea, eb) = (&mut lo[ua], &mut hi[0]);
            if ea.generation == ga && eb.generation == gb {
                return ea.slot.as_mut().zip(eb.slot.as_mut());
            }
        } else {
            let (lo, hi) = self.entries.split_at_mut(ua);
            let (eb, ea) = (&mut lo[ub], &mut hi[0]);
            if ea.generation == ga && eb.generation == gb {
                return ea.slot.as_mut().zip(eb.slot.as_mut());
            }
        }
        None
    }

    /// Borrows an immutable `ZSet` batch by handle.
    #[inline]
    #[must_use]
    pub fn zset(&self, handle: u64) -> Option<&ZBatch<i64, i64>> {
        match self.get(handle)? {
            DbspSlot::ZSet(b) => Some(b),
            _ => None,
        }
    }

    /// Mutably borrows a `ZSet` batch by handle.
    #[inline]
    #[must_use]
    pub fn zset_mut(&mut self, handle: u64) -> Option<&mut ZBatch<i64, i64>> {
        match self.get_mut(handle)? {
            DbspSlot::ZSet(b) => Some(b),
            _ => None,
        }
    }
}

/// Decodes a `u8` late-policy discriminant (`0=Drop, 1=Retract, 2=SideOutput, 3=Reject`).
#[inline]
#[must_use]
pub const fn decode_late_policy(raw: u8) -> Option<LatePolicy> {
    match raw {
        0 => Some(LatePolicy::Drop),
        1 => Some(LatePolicy::Retract),
        2 => Some(LatePolicy::SideOutput),
        3 => Some(LatePolicy::Reject),
        _ => None,
    }
}

#[inline]
const fn encode_handle(idx: u32, generation: u32) -> u64 {
    ((generation as u64) << 32) | ((idx as u64) + 1)
}

#[inline]
const fn decode_handle(handle: u64) -> Option<(u32, u32)> {
    let low = (handle & 0xFFFF_FFFF) as u32;
    let gen_tag = (handle >> 32) as u32;
    if low == 0 || gen_tag == 0 {
        None
    } else {
        Some((low - 1, gen_tag))
    }
}

/// Decodes a borrowed [`Word`] into a [`DbspVal`] (`depth <= 5`, zero mutation).
pub(crate) fn read_dbsp_word(heap: &RtHeap, word: Word, depth: u8) -> Option<DbspVal> {
    if depth > 5 {
        return None;
    }
    if word.is_unit() {
        return Some(DbspVal::Unit);
    }
    if let Some(b) = word.as_bool() {
        return Some(DbspVal::Bool(b));
    }
    if let Some(n) = word.as_int() {
        return Some(DbspVal::Int(n));
    }
    match heap.header_inner(word).ok()?.tag {
        ObjTag::Tuple => {
            let items = heap.tuple_items_inner(word).ok()?;
            let mut out = Vec::with_capacity(items.len());
            for &w in items {
                out.push(read_dbsp_word(heap, w, depth + 1)?);
            }
            Some(DbspVal::Tuple(out))
        }
        ObjTag::FlatI64 => Some(DbspVal::List(
            heap.flat_i64_slice_inner(word)
                .ok()?
                .iter()
                .map(|&n| DbspVal::Int(n))
                .collect(),
        )),
        ObjTag::Array => read_word_list(heap, heap.array_items_inner(word).ok()?, depth),
        ObjTag::PVecRoot => read_word_list(heap, &heap.pvec_to_vec_inner(word).ok()?, depth),
        ObjTag::PamSeq => read_word_list(heap, &heap.pam_seq_to_vec_inner(word).ok()?, depth),
        _ => None,
    }
}

fn read_word_list(heap: &RtHeap, words: &[Word], depth: u8) -> Option<DbspVal> {
    let mut out = Vec::with_capacity(words.len());
    for &w in words {
        out.push(read_dbsp_word(heap, w, depth + 1)?);
    }
    Some(DbspVal::List(out))
}

struct WriteDbspFrame<'a> {
    items: &'a [DbspVal],
    next: usize,
    as_tuple: bool,
    built: Vec<Word>,
}

fn release_write_stack(heap: &mut RtHeap, stack: Vec<WriteDbspFrame<'_>>) {
    for frame in stack {
        for w in frame.built {
            let _ = heap.dec_rc_inner(w);
        }
    }
}

/// Encodes a [`DbspVal`] into a freshly allocated owned [`Word`] on `heap`
/// strictly iteratively (`O(1)` native stack depth), guaranteeing leak-free
/// Perceus release of intermediates on OOM at any nesting depth.
pub(crate) fn write_dbsp_word(heap: &mut RtHeap, val: &DbspVal) -> Result<Word, RtError> {
    let mut stack = Vec::new();
    match val {
        DbspVal::Unit => return Ok(Word::unit()),
        DbspVal::Bool(b) => return Ok(Word::bool(*b)),
        DbspVal::Int(n) => return Ok(Word::int(*n)),
        DbspVal::Tuple(items) => stack.push(WriteDbspFrame {
            items,
            next: 0,
            as_tuple: true,
            built: Vec::with_capacity(items.len()),
        }),
        DbspVal::List(items) => stack.push(WriteDbspFrame {
            items,
            next: 0,
            as_tuple: false,
            built: Vec::with_capacity(items.len()),
        }),
    }
    while let Some(mut frame) = stack.pop() {
        if frame.next < frame.items.len() {
            let item = &frame.items[frame.next];
            frame.next += 1;
            let child = match item {
                DbspVal::Unit => {
                    frame.built.push(Word::unit());
                    None
                }
                DbspVal::Bool(b) => {
                    frame.built.push(Word::bool(*b));
                    None
                }
                DbspVal::Int(n) => {
                    frame.built.push(Word::int(*n));
                    None
                }
                DbspVal::Tuple(sub) => Some((sub.as_slice(), true)),
                DbspVal::List(sub) => Some((sub.as_slice(), false)),
            };
            stack.push(frame);
            if let Some((sub, as_tuple)) = child {
                stack.push(WriteDbspFrame {
                    items: sub,
                    next: 0,
                    as_tuple,
                    built: Vec::with_capacity(sub.len()),
                });
            }
            continue;
        }
        let res = if frame.as_tuple {
            heap.alloc_tuple_inner(&frame.built)
        } else {
            heap.alloc_pvec_inner(&frame.built)
        };
        for w in frame.built {
            let _ = heap.dec_rc_inner(w);
        }
        let built_word = match res {
            Ok(w) => w,
            Err(err) => {
                release_write_stack(heap, stack);
                return Err(err);
            }
        };
        if let Some(parent) = stack.last_mut() {
            parent.built.push(built_word);
        } else {
            return Ok(built_word);
        }
    }
    Ok(Word::unit())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn write_dbsp_word_iterative_handles_deep_nesting_and_oom_zero_leaks() {
        let mut deep = DbspVal::Int(7);
        for i in 0..1_201 {
            deep = if i % 2 == 0 {
                DbspVal::Tuple(vec![deep, DbspVal::Bool(i % 4 == 0)])
            } else {
                DbspVal::List(vec![deep, DbspVal::Unit])
            };
        }
        let mut heap = RtHeap::new();
        let w = write_dbsp_word(&mut heap, &deep).expect("encode deep");
        assert!(w.is_heap_ptr());
        heap.dec_rc_inner(w).expect("dec deep");
        let list_root =
            write_dbsp_word(&mut heap, &DbspVal::List(vec![DbspVal::Int(3)])).expect("list");
        heap.dec_rc_inner(list_root).expect("dec list");
        assert_eq!(heap.live_objects(), 0);

        let with_sibling = DbspVal::Tuple(vec![DbspVal::Tuple(vec![DbspVal::Int(1)]), deep]);
        let mut tight = RtHeap::with_memory_limit(1024);
        assert!(matches!(
            write_dbsp_word(&mut tight, &with_sibling),
            Err(RtError::OutOfMemory { .. })
        ));
        assert_eq!(tight.live_objects(), 0);
    }
}
