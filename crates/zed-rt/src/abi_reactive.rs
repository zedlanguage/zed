//! C-ABI (`extern "C"`) runtime entrypoints for reactive staging (`R9-01c`):
//! - Bounds-checked `O(1)` static LUT indexing (`EmitStaticLut`),
//! - Bounded BLAKE3 wave memoization with Adapton early cutoff, `#secret` refusal,
//!   isolated `#untrusted` eviction, and exact Perceus RC balance (`MemoCheckpoint`),
//! - Re-exports cross-port `RetainedPort` C-ABI from [`crate::abi_reactive_port`].

use std::cmp::Ordering;
use std::collections::{HashMap, VecDeque};
use std::hash::{BuildHasher, Hasher};
use std::marker::PhantomData;

use crate::abi::{ctx_mut, slice_from_raw};
use crate::memo::{FactAddr, FactDomain, FactHasher};
use crate::owned::WordRef;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

pub use crate::abi_reactive_port::{
    RtRetainedPortPool, zed_rt_retained_port_free, zed_rt_retained_port_live_handles,
    zed_rt_retained_port_new, zed_rt_retained_port_release, zed_rt_retained_port_retain,
    zed_rt_retained_port_submit_imm, zed_rt_retained_port_wave,
};

const ABI_REACTIVE_DOMAIN: FactDomain<'static> = FactDomain::Custom("zed.rt.abi_reactive.v1");
const ENTRY_OVERHEAD_BYTES: u64 = 80;

/// Flag bit indicating an `#untrusted`-tainted reactive memo checkpoint entry.
pub const REACTIVE_FLAG_UNTRUSTED: u32 = 1 << 0;
/// Flag bit indicating a `@cryptosafe` / `#secret` node (memoization forbidden fail-closed).
pub const REACTIVE_FLAG_SECRET: u32 = 1 << 1;

/// Zero-overhead identity hasher for `(node_id, FactAddr)` keys (already BLAKE3-uniform).
#[derive(Default)]
struct FactKeyHasher(u64);

impl Hasher for FactKeyHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        if let Some(chunk) = bytes.get(..8) {
            let mut raw = [0u8; 8];
            raw.copy_from_slice(chunk);
            self.0 ^= u64::from_le_bytes(raw);
        }
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ u64::from(i);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

#[derive(Default)]
struct FactKeyBuildHasher;

impl BuildHasher for FactKeyBuildHasher {
    type Hasher = FactKeyHasher;

    #[inline]
    fn build_hasher(&self) -> Self::Hasher {
        FactKeyHasher::default()
    }
}

type MemoEntryMap = HashMap<(u32, FactAddr), AbiMemoEntry, FactKeyBuildHasher>;

struct AbiMemoEntry {
    value: Word,
    bytes: u64,
    is_untrusted: bool,
    stamp: u64,
}

/// Explicit per-session bounded reactive memo store exposed across C-ABI (zero global state).
pub struct RtReactiveMemo {
    budget_bytes: u64,
    max_untrusted_entries: usize,
    bytes_used: u64,
    untrusted_entries: usize,
    next_stamp: u64,
    entries: MemoEntryMap,
    trusted_fifo: VecDeque<(u32, FactAddr, u64)>,
    untrusted_fifo: VecDeque<(u32, FactAddr, u64)>,
}

impl RtReactiveMemo {
    fn new(budget_bytes: u64, max_untrusted_entries: usize) -> Self {
        Self {
            budget_bytes,
            max_untrusted_entries,
            bytes_used: 0,
            untrusted_entries: 0,
            next_stamp: 0,
            entries: HashMap::with_hasher(FactKeyBuildHasher),
            trusted_fifo: VecDeque::new(),
            untrusted_fifo: VecDeque::new(),
        }
    }

    fn key_for(ctx: &RtContext, node_id: u32, key_word: Word) -> Option<FactAddr> {
        let mut h = FactHasher::new(ABI_REACTIVE_DOMAIN);
        h.write_u32(node_id);
        let wref = WordRef {
            word: key_word,
            heap_id: if key_word.is_heap_ptr() {
                ctx.heap.heap_id()
            } else {
                0
            },
            _heap: PhantomData,
        };
        h.write_word(&ctx.heap, wref).ok()?;
        Some(h.finish())
    }

    fn evict_one_from(
        ctx: &mut RtContext,
        entries: &mut MemoEntryMap,
        queue: &mut VecDeque<(u32, FactAddr, u64)>,
        bytes_used: &mut u64,
        untrusted_entries: &mut usize,
    ) -> bool {
        while let Some((nid, addr, stamp)) = queue.pop_front() {
            let live_match = entries.get(&(nid, addr)).is_some_and(|e| e.stamp == stamp);
            if !live_match {
                continue;
            }
            if let Some(old) = entries.remove(&(nid, addr)) {
                let _ = ctx.heap.dec_rc_inner(old.value);
                *bytes_used = bytes_used.saturating_sub(old.bytes);
                if old.is_untrusted {
                    *untrusted_entries = untrusted_entries.saturating_sub(1);
                }
                return true;
            }
        }
        false
    }

    fn make_room(&mut self, ctx: &mut RtContext, need: u64, is_untrusted: bool) -> bool {
        if need > self.budget_bytes || (is_untrusted && self.max_untrusted_entries == 0) {
            return false;
        }
        while is_untrusted && self.untrusted_entries >= self.max_untrusted_entries {
            if !Self::evict_one_from(
                ctx,
                &mut self.entries,
                &mut self.untrusted_fifo,
                &mut self.bytes_used,
                &mut self.untrusted_entries,
            ) {
                return false;
            }
        }
        while self.bytes_used.saturating_add(need) > self.budget_bytes {
            let evicted = Self::evict_one_from(
                ctx,
                &mut self.entries,
                &mut self.untrusted_fifo,
                &mut self.bytes_used,
                &mut self.untrusted_entries,
            ) || (!is_untrusted
                && Self::evict_one_from(
                    ctx,
                    &mut self.entries,
                    &mut self.trusted_fifo,
                    &mut self.bytes_used,
                    &mut self.untrusted_entries,
                ));
            if !evicted {
                return false;
            }
        }
        true
    }

    fn release_all(&mut self, ctx: &mut RtContext) -> u64 {
        let mut count = 0u64;
        for (_, entry) in std::mem::take(&mut self.entries) {
            let _ = ctx.heap.dec_rc_inner(entry.value);
            count += 1;
        }
        self.trusted_fifo.clear();
        self.untrusted_fifo.clear();
        self.bytes_used = 0;
        self.untrusted_entries = 0;
        count
    }
}

/// Bounds-checked `O(1)` static LUT indexing for Rule-2 `EmitStaticLut`.
///
/// `table_bytes` points to `table_len * 8` little-endian `i64` bytes (no alignment requirement).
///
/// # Safety
/// When `table_len > 0`, `table_bytes` must point to `table_len * 8` readable bytes.
#[expect(unsafe_code, reason = "C-ABI static LUT table byte slice indexing")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_reactive_lut_index(
    table_bytes: *const u8,
    table_len: usize,
    idx: i64,
    out_of_bounds_atom: u32,
) -> Word {
    let Some(byte_len) = table_len.checked_mul(8) else {
        return Word::atom(out_of_bounds_atom);
    };
    // SAFETY: Caller passes a valid `.rodata` byte slice of length `table_len * 8`.
    let Some(bytes) = (unsafe { slice_from_raw(table_bytes, byte_len) }) else {
        return Word::atom(out_of_bounds_atom);
    };
    let Some(off) = usize::try_from(idx).ok().and_then(|p| p.checked_mul(8)) else {
        return Word::atom(out_of_bounds_atom);
    };
    let Some(chunk) = bytes.get(off..off + 8) else {
        return Word::atom(out_of_bounds_atom);
    };
    let mut raw = [0u8; 8];
    raw.copy_from_slice(chunk);
    Word::int(i64::from_le_bytes(raw))
}

/// Allocates a bounded per-session [`RtReactiveMemo`] table.
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI reactive memo constructor"
)]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_reactive_memo_new(
    memo_budget_bytes: u64,
    max_untrusted_entries: usize,
) -> *mut RtReactiveMemo {
    Box::into_raw(Box::new(RtReactiveMemo::new(
        memo_budget_bytes,
        max_untrusted_entries,
    )))
}

/// Releases every cached [`Word`] via `ctx.heap` and frees `memo` (no-op if null).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `memo` must be null or a live pointer from
/// [`zed_rt_reactive_memo_new`] freed at most once.
#[expect(
    unsafe_code,
    reason = "C-ABI reactive memo teardown releasing owned RC words"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_reactive_memo_free(
    ctx: *mut RtContext,
    memo: *mut RtReactiveMemo,
) -> u64 {
    if memo.is_null() {
        return 0;
    }
    // SAFETY: `memo` was returned by `zed_rt_reactive_memo_new` and is freed once.
    let mut boxed = unsafe { Box::from_raw(memo) };
    // SAFETY: Caller guarantees `ctx` is null or exclusively borrowed.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        return boxed.release_all(c);
    }
    0
}

/// Looks up `(node_id, key_word)` in `memo`, retaining the cached value on hit.
///
/// # Safety
/// `ctx` and `memo` must be exclusively borrowed live pointers; `out_hit` must be null or
/// writable; `key_word` must be a live word belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI reactive memo lookup entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_reactive_memo_lookup(
    ctx: *mut RtContext,
    memo: *mut RtReactiveMemo,
    node_id: u32,
    key_word: Word,
    out_hit: *mut u8,
) -> Word {
    // SAFETY: `out_hit` is checked for null before writing.
    let write_hit = |v: u8| {
        if !out_hit.is_null() {
            // SAFETY: caller verified `out_hit` is a valid non-null aligned out-pointer.
            unsafe { *out_hit = v };
        }
    };
    write_hit(0);
    // SAFETY: Caller guarantees exclusive borrows of `ctx` and `memo`.
    let (Some(c), Some(m)) = (unsafe { ctx_mut(ctx) }, unsafe { memo.as_mut() }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Some(addr) = RtReactiveMemo::key_for(c, node_id, key_word) else {
        return Word::unit();
    };
    let Some(entry) = m.entries.get(&(node_id, addr)) else {
        return Word::unit();
    };
    if c.heap.inc_rc_inner(entry.value).is_err() {
        return Word::atom(builtin_atom::ALLOC_FAILED);
    }
    write_hit(1);
    entry.value
}

/// Stores `(node_id, key_word) -> val_word` in `memo` with bounded eviction & early cutoff.
///
/// Returns `1` on early-cutoff match (`new == old`), `0` on fresh/changed store, or `2` on
/// fail-closed refusal (null pointer, `@cryptosafe`/`#secret`, or budget/untrusted rejection).
///
/// # Safety
/// `ctx` and `memo` must be exclusively borrowed live pointers; `key_word` and `val_word`
/// must be live words belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI reactive memo store entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_reactive_memo_store(
    ctx: *mut RtContext,
    memo: *mut RtReactiveMemo,
    node_id: u32,
    key_word: Word,
    val_word: Word,
    flags: u32,
) -> u8 {
    if (flags & REACTIVE_FLAG_SECRET) != 0 {
        return 2;
    }
    // SAFETY: Caller guarantees exclusive borrows of `ctx` and `memo`.
    let (Some(c), Some(m)) = (unsafe { ctx_mut(ctx) }, unsafe { memo.as_mut() }) else {
        return 2;
    };
    let Some(addr) = RtReactiveMemo::key_for(c, node_id, key_word) else {
        return 2;
    };
    if let Some(existing) = m.entries.get_mut(&(node_id, addr)) {
        if c.heap.cmp_words_inner(existing.value, val_word) == Ok(Ordering::Equal) {
            return 1;
        }
        if c.heap.inc_rc_inner(val_word).is_err() {
            return 2;
        }
        let old = std::mem::replace(&mut existing.value, val_word);
        let _ = c.heap.dec_rc_inner(old);
        return 0;
    }
    let is_untrusted = (flags & REACTIVE_FLAG_UNTRUSTED) != 0;
    if !m.make_room(c, ENTRY_OVERHEAD_BYTES, is_untrusted) || c.heap.inc_rc_inner(val_word).is_err()
    {
        return 2;
    }
    m.next_stamp = m.next_stamp.saturating_add(1);
    let stamp = m.next_stamp;
    m.entries.insert(
        (node_id, addr),
        AbiMemoEntry {
            value: val_word,
            bytes: ENTRY_OVERHEAD_BYTES,
            is_untrusted,
            stamp,
        },
    );
    m.bytes_used = m.bytes_used.saturating_add(ENTRY_OVERHEAD_BYTES);
    if is_untrusted {
        m.untrusted_entries += 1;
        m.untrusted_fifo.push_back((node_id, addr, stamp));
    } else {
        m.trusted_fifo.push_back((node_id, addr, stamp));
    }
    0
}
